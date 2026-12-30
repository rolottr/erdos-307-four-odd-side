#!/usr/bin/env python3
"""Check-first verifier for the location of the prime 2 across ALL solutions of Erdős #307
(v0.4.0).

All pass/fail decisions are made in exact integer arithmetic.  With `dprod S = prod p` and
`csum S = dprod S * (sum 1/p)` one has `mass S > 1 <-> csum S > dprod S` and
`mass P * mass Q = 1 <-> csum P * csum Q = dprod P * dprod Q`; floats are printed only as
human-readable cross-checks.  `M_k = N_k / D_k` is the reciprocal mass of the first k odd primes.

  C0  prefix masses: M_8 < 1 < M_9 (M_9 = 1.0334..., M_11 = 1.0927...).
  C1  rigidity mirror (N1): for prime sets S, `dprod S * mass S = csum S`, `gcd(dprod S, csum S) = 1`,
      so `mass S` is never a positive integer (in particular `mass S != 1`); and for rationals
      `s * t = 1`, `s > 1 <-> t < 1`.
  C2  NEGATIVE CONTROL (mass inequality): a set of odd primes can have mass < 1/2 with
      six elements ({7, 11, 13, 17, 19, 23}), so `mass Q < 1` alone cannot limit a larger side
      containing 2 to two primes.
  C3  N3: for Q = {2}, `csum Q = 1`, while every nonempty prime set P has `dprod P >= 2`: no
      solution has the singleton {2} as a side.
  C5  N5 (sharpness of ten): no set of at most 8 odd primes has mass > 1 (Kovič threshold); the
      first nine and the first ten odd primes have mass > 1; so a 2-free set of mass > 1 has at
      least 9 primes, at least 10 if its cardinality is even.  The bound 10 for even cardinality
      is sharp for pure mass (first ten odd primes, mass 1.0657 > 1).
  C6  N6: with Q = {2} u {7, 11, 13, 17, 19, 23} the complementary mass 1 / mass Q = 1.0356 lies
      in (1, M_10]: pure mass cannot exclude an even 2-free smaller side of ten primes, so no
      bound above ten is claimed for even cardinality.
  C7  N7: exhaustively over odd primes 3 <= a < g <= 2000, `mass {2, a, g} > 1` iff (a, g) = (3, 5);
      then `csum {2,3,5} = 31` and no nonempty Q of primes <= 100 with `dprod Q = 31` solves the
      equation with P = {2, 3, 5}.
  C8  N8: for every odd prime a <= 2000, `mass {2, a} <= 5/6 < 1` and `mass {2} = 1/2`.
  C9  exhaustive Kovič threshold: no set of at most 8 odd primes <= 47 has mass > 1.
  C10 dichotomy mirror: exhaustively over 2-free sets P of odd primes <= 47, a set
      of mass > 1 has |P| >= 9, and >= 10 when |P| is even.
  C11 no solution with a side of <= 3 primes in the box (primes <= 47, |P| + |Q| <= 7), by a
      subset dynamic program and a dictionary on the reduced (csum, dprod): the stated finite
      domain is exhausted (finite evidence, not a proof).

Probes recorded under `fuzz_checks`:
  PREFIX_MASS_BOUND      random 2-free sets have mass <= M_|S| (mirror of recipSum_le_of_K).
  RIGIDITY_ORDER         for random disjoint prime pairs with `csum P = dprod Q`, `csum Q = dprod P`
                         forced by construction on one equation only, mass P * mass Q = 1 iff both
                         hold (mirror of solution_structure).
  COFACTOR_PRODUCT_TRAP  invalid inference: for n = 30, d = 1 every cofactor congruence
                         `prod_{j != i} p_j = d (mod p_i)` holds although `n` does not divide `d^k`.
  PUBLISHED_FLOOR        Bonfioli's historical 60-prime bound is a regression control.

Planted faults (`--self-test`; each must be caught with exit code 10 and a `VIOLATION:` record):

  EVEN_BOUND_ELEVEN  the smaller-side bound for even 2-free sides tightened from 10 to 11
  Q_ODD_PART_LE_ONE   a set of mass below one containing 2 limited to one odd prime
  Q_SINGLETON         the side {2} claimed admissible
  MEMBER_TWO_READ_AS_THREE  the three-prime analysis run with the even member read as 3
  PAIR_CAP_FOUR_FIFTHS the cap 5/6 on the mass of a two-prime set containing 2 tightened to 4/5
  PRODUCT_TRAP        the false cofactor-product step (M10) claimed valid
  BONFIOLI_SIX        the published union floor read as 6 and an 8-prime bound claimed as a record

Usage:
  python3 checks/verify_two_location.py                 (exit 0 + CONTROL_OK + RESULT: PASS)
  python3 checks/verify_two_location.py --self-test     (7 planted faults -> exit 10, then CONTROL_OK)
  python3 checks/verify_two_location.py --plant NAME    (exit 10 + VIOLATION when the plant is caught)
  python3 checks/verify_two_location.py --constants OUT.json   (write the manuscript constants)
"""
import argparse
import hashlib
import itertools
import json
import math
import os
import random
import sys
from fractions import Fraction

EXIT_OK = 0
EXIT_FAIL = 1
EXIT_VIOLATION = 10

SIEVE_LIMIT = 2000
BOX_PRIME_LIMIT = 47         # 15 primes: 2 and the 14 odd primes <= 47
PUBLISHED_UNION_FLOOR_LEAN = 60   # Bonfioli, erdos_307_sixty (machine-checked, merged upstream)
SMALLER_SIDE_ODD = 11        # odd 2-free smaller side (v0.3.0)
SMALLER_SIDE_EVEN = 10       # even 2-free smaller side (Kovic threshold + parity)
SEED = 20261225


class VerificationViolation(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise VerificationViolation(msg)


def sieve_primes(limit):
    s = bytearray([1]) * (limit + 1)
    s[0] = 0
    s[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if s[p]:
            s[p * p: limit + 1: p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i in range(2, limit + 1) if s[i]]


def dprod_of(lst):
    d = 1
    for p in lst:
        d *= p
    return d


def csum_of(lst):
    d = dprod_of(lst)
    return sum(d // p for p in lst)


def mass_of(lst):
    return sum(Fraction(1, p) for p in lst)


def subset_tables(primes):
    """For every subset mask of `primes`: `(dprod, csum, popcount)` by dynamic programming."""
    n = len(primes)
    size = 1 << n
    dprod = [1] * size
    csum = [0] * size
    pop = [0] * size
    for mask in range(1, size):
        low = mask & -mask
        i = low.bit_length() - 1
        rest = mask ^ low
        p = primes[i]
        dprod[mask] = p * dprod[rest]
        csum[mask] = p * csum[rest] + dprod[rest]
        pop[mask] = pop[rest] + 1
    return dprod, csum, pop


def prefix_masses(odd, kmax):
    """`masses[k] = (D_k, N_k)` for the first k odd primes, k = 0..kmax."""
    out = [(1, 0)]
    for p in odd[:kmax]:
        d, n = out[-1]
        out.append((d * p, n * p + d))
    return out


def f(dn):
    return dn[1] / dn[0]


def fmass(fr):
    return round(fr.numerator / fr.denominator, 9)


def reduced_pair(a, b):
    g = math.gcd(a, b)
    return a // g, b // g


# ---------------------------------------------------------------- real verification functions

def check_prefix_masses(masses):
    """C0: M_8 < 1 < M_9; check the exact fractions."""
    m8, m9, m10, m11 = masses[8], masses[9], masses[10], masses[11]
    need(m8[1] < m8[0], f"C0: M_8 >= 1 (M_8 = {f(m8):.7f})")
    need(m9[1] > m9[0], f"C0: M_9 <= 1 (M_9 = {f(m9):.7f})")
    need(Fraction(m9[1], m9[0]) == Fraction(3343015913, 3234846615), "C0: unexpected M_9")
    need(Fraction(m11[1], m11[0]) == Fraction(m10[1], m10[0]) + Fraction(1, 37),
         "C0: unexpected M_11")
    return {"M_8": f(m8), "M_9": f(m9), "M_10": f(m10), "M_11": f(m11),
            "M_8_exact": f"{m8[1]}/{m8[0]}"}


def check_rigidity(primes):
    """C1 (N1): dprod * mass = csum, gcd(dprod, csum) = 1, mass never a positive integer."""
    rnd = random.Random(SEED)
    checked = 0
    for _ in range(300):
        size = rnd.randint(1, 9)
        lst = rnd.sample(primes[:300], size)
        d = dprod_of(lst)
        c = csum_of(lst)
        need(d * mass_of(lst) == c, f"C1: dprod * mass != csum for {sorted(lst)}")
        need(math.gcd(d, c) == 1, f"C1: gcd(dprod, csum) != 1 for {sorted(lst)}")
        need(mass_of(lst).denominator == d, f"C1: mass not in lowest terms for {sorted(lst)}")
        need(d > 1 and mass_of(lst) != 1, f"C1: mass == 1 for a nonempty prime set {sorted(lst)}")
        checked += 1
    for a in range(1, 40):
        for b in range(1, 40):
            s = Fraction(a + 1, b + 7)
            t = 1 / s
            need((s > 1) == (t < 1), f"C1: ordering equivalence fails at s = {s}")
            need((s < 1) == (t > 1), f"C1: ordering equivalence (reverse) fails at s = {s}")
    return {"rigidity_sets": checked, "ordering_grid": 39 * 39}


def probe_rigidity_order(primes):
    """Mirror of solution_structure: `mass P * mass Q = 1` iff `csum P = dprod Q and csum Q = dprod P`."""
    rnd = random.Random(SEED + 2)
    tested = 0
    for _ in range(300):
        size = rnd.randint(1, 7)
        lst = rnd.sample(primes[:200], size)
        d, c = dprod_of(lst), csum_of(lst)
        # Q with dprod Q = csum P but (generically) csum Q != dprod P: product != 1
        if not any(c == q for q in primes):
            # csum P is not prime: factor it crudely into primes (<= 2000) when possible
            m = c
            fac = []
            for q in primes:
                while m % q == 0:
                    fac.append(q)
                    m //= q
                if q * q > m:
                    break
            if m == 1 and len(fac) == len(set(fac)):
                dq, cq = dprod_of(fac), csum_of(fac)
                one = (c * cq == d * dq)
                both = (c == dq and cq == d)
                need(one == both, f"RIGIDITY_ORDER: product == 1 ({one}) disagrees with the rigidity pair ({both})")
                need(not one or mass_of(lst) * mass_of(fac) == 1, "RIGIDITY_ORDER: float/rational cross-check failed")
                tested += 1
    need(tested >= 5, f"RIGIDITY_ORDER: only {tested} rigidity pairs exercised")
    return {"probe": "RIGIDITY_ORDER", "pairs": tested, "status": "pass"}


def check_odd_part_negative_control(odd, max_odd_primes):
    """C2: mass below one permits 2 and six odd primes."""
    witness = [7, 11, 13, 17, 19, 23]
    need(all(p in odd for p in witness), "C2: witness primes are not in the odd prime list")
    need(mass_of(witness) < Fraction(1, 2), "C2: the witness set no longer has mass < 1/2")
    need(mass_of([2] + witness) < 1, "C2: {2} u witness no longer has mass < 1")
    if max_odd_primes is not None:
        need(len(witness) <= max_odd_primes,
             f"C2: planted: a side of mass < 1 containing 2 holds {len(witness)} odd primes "
             f"(claimed at most {max_odd_primes}): mass = {fmass(mass_of([2] + witness))}")
    return {"probe": "ODD_PART_NOT_CONFINED", "witness": [2] + witness,
            "mass": fmass(mass_of([2] + witness)), "status": "pass",
            "note": "Mass below one alone cannot force a two-prime limit."}


def check_q_singleton(primes, singleton_ok):
    """C3 (N3): csum {2} = 1 and every nonempty prime set has dprod >= 2."""
    need(csum_of([2]) == 1, f"C3: csum {{2}} = {csum_of([2])} != 1")
    if singleton_ok:
        found = any(dprod_of(comb) == 1
                    for size in range(1, 4) for comb in itertools.combinations(primes[:12], size))
        need(found, "C3: planted: no nonempty prime set has product 1, so the side {2} is impossible")
    for size in range(1, 4):
        for comb in itertools.combinations(primes[:12], size):
            need(dprod_of(comb) >= 2, f"C3: dprod {comb} < 2")
    return {"csum_singleton_two": 1, "singleton_two_impossible": True}


def check_even_sharpness(masses, odd, even_min):
    """C5 (N5): Kovič threshold; a 2-free set of mass > 1 has >= 9 primes, >= 10 if even; 10 sharp."""
    d8, n8 = masses[8]
    need(n8 < d8, f"C5: M_8 >= 1 (M_8 = {f((d8, n8)):.7f})")
    d9, n9 = masses[9]
    need(n9 > d9, f"C5: M_9 <= 1 (M_9 = {f((d9, n9)):.7f})")
    d10, n10 = masses[10]
    need(n10 > d10, f"C5: M_10 <= 1 (M_10 = {f((d10, n10)):.7f})")
    witness = odd[:10]
    need(len(witness) == 10 and len(witness) % 2 == 0, "C5: witness cardinality is not even")
    need(csum_of(witness) > dprod_of(witness), "C5: the first ten odd primes no longer have mass > 1")
    if even_min is not None and even_min != SMALLER_SIDE_EVEN:
        need(len(witness) >= even_min,
             f"C5: planted: an even 2-free set of {len(witness)} primes has mass "
             f"{fmass(mass_of(witness))} > 1, so the bound {even_min} for even cardinality is false by mass alone")
    need(SMALLER_SIDE_ODD == 11 and SMALLER_SIDE_EVEN == 10, "C5: constants drifted")
    return {"M_8": f((d8, n8)), "M_9": f((d9, n9)), "M_10": f((d10, n10)),
            "even_witness_mass": fmass(mass_of(witness)), "even_bound": SMALLER_SIDE_EVEN,
            "odd_bound": SMALLER_SIDE_ODD}


def check_no_mass_above_ten(odd):
    """C6 (N6): complementary mass of {2} u {7,11,13,17,19,23} lies in (1, M_10]: no 11 by mass."""
    q = [2, 7, 11, 13, 17, 19, 23]
    m = mass_of(q)
    need(0 < m < 1, "C6: the larger-side witness does not have mass < 1")
    comp = 1 / m
    need(1 < comp, f"C6: complementary mass {fmass(comp)} is not > 1")
    first10 = mass_of(odd[:10])
    need(comp <= first10, f"C6: complementary mass {fmass(comp)} exceeds M_10 = {fmass(first10)}: "
                          f"mass alone would have excluded the ten-prime even smaller side")
    need(comp > mass_of(odd[:9]),
         f"C6: complementary mass {fmass(comp)} is not above M_9 = {fmass(mass_of(odd[:9]))}")
    return {"probe": "EVEN_TEN_NOT_EXCLUDED_BY_MASS", "larger_side": q, "mass_larger": fmass(m),
            "complementary_mass": fmass(comp), "M_10": fmass(first10), "status": "pass"}


def check_triple(odd, two_as):
    """C7 (N7): mass {2, a, g} > 1 iff (a, g) = (3, 5); then {2,3,5} yields no solution."""
    pool = odd
    good = []
    for a, g in itertools.combinations(pool, 2):
        # mass {two_as, a, g} > 1  <->  csum > dprod  <->  a*g + two_as*(a + g) > two_as*a*g
        if a * g + two_as * (a + g) > two_as * a * g:
            good.append((a, g))
    need(two_as == 2, "C7: planted: the even member read as %d: %d triples of mass > 1, first %s"
         % (two_as, len(good), good[:3]))
    need(good == [(3, 5)], f"C7: three-prime sets containing 2 with mass > 1: {good[:6]}")
    c = csum_of([2, 3, 5])
    need(c == 31, f"C7: csum {{2,3,5}} = {c} != 31")
    primes100 = [2] + [p for p in odd if p <= 100]
    solutions = 0
    for size in range(1, 4):
        for comb in itertools.combinations(primes100, size):
            if dprod_of(comb) == c and csum_of([2, 3, 5]) * csum_of(comb) == dprod_of([2, 3, 5]) * dprod_of(comb):
                solutions += 1
    need(solutions == 0, f"C7: P = {{2,3,5}} extends to a solution")
    return {"triples_scanned": len(pool) * (len(pool) - 1) // 2, "mass_gt_one": good, "csum_235": c}


def check_small_two_sides(odd, pair_cap):
    """C8 (N8): mass {2} = 1/2 and mass {2, a} <= 5/6 < 1 (the cap is a Fraction a/b)."""
    need(mass_of([2]) == Fraction(1, 2), "C8: mass {2} != 1/2")
    ca, cb = pair_cap.numerator, pair_cap.denominator
    for a in odd:
        # 1/2 + 1/a <= ca/cb  <->  cb * (a + 2) <= 2 * ca * a
        need(cb * (a + 2) <= 2 * ca * a, f"C8: planted: mass {{2, {a}}} exceeds {pair_cap}")
        need(a + 2 < 2 * a, f"C8: mass {{2, {a}}} >= 1")
    need(mass_of([2, 3]) == Fraction(5, 6), "C8: mass {2,3} != 5/6")
    return {"pairs": len(odd), "max": "5/6", "max_float": round(5 / 6, 9)}


def odd_subset_scan(odd, prime_cap, size_cap):
    """Scan all subsets of the odd primes <= prime_cap with size <= size_cap; return the least
    size (by parity) of a set of mass > 1, and fail if such a set has fewer than 9 primes."""
    small = [p for p in odd if p <= prime_cap]
    dprod, csum, pop = subset_tables(small)
    least = {0: None, 1: None}
    total = 0
    for mask in range(1, 1 << len(small)):
        k = pop[mask]
        if k > size_cap:
            continue
        total += 1
        if csum[mask] > dprod[mask]:
            if least[k % 2] is None or k < least[k % 2]:
                least[k % 2] = k
            if k < 9:
                raise VerificationViolation(
                    f"C9: a 2-free set of {k} odd primes has mass > 1: "
                    f"{[small[i] for i in range(len(small)) if mask >> i & 1]}")
    return least, total, len(small)


def check_kovic_threshold(odd):
    """C9: no set of <= 8 odd primes <= 47 has mass > 1."""
    least, total, n = odd_subset_scan(odd, BOX_PRIME_LIMIT, 8)
    return {"odd_primes_scanned": n, "sets_up_to_8": total, "heavy_sets_up_to_8": 0}


def check_dichotomy_mirror(odd):
    """C10: over 2-free sets of odd primes <= 47, mass > 1 needs |P| >= 9 (even: >= 10)."""
    least, total, n = odd_subset_scan(odd, BOX_PRIME_LIMIT, len(odd))
    need(least[1] == 9, f"C10: the least odd size with mass > 1 is {least[1]}, not 9")
    need(least[0] == 10, f"C10: the least even size with mass > 1 is {least[0]}, not 10")
    return {"sets_scanned": total, "least_odd_heavy": least[1], "least_even_heavy": least[0],
            "note": "9 and 10 are mass-sharp; 11 for odd cardinality is the v0.3.0 rigidity theorem"}


def check_box_no_small_side():
    """C11: exhaust the box (primes <= 47, |P| + |Q| <= 7): no solution with a side of <= 3 primes."""
    primes = [p for p in sieve_primes(BOX_PRIME_LIMIT)]
    n = len(primes)
    dprod, csum, pop = subset_tables(primes)
    by_key = {}
    for mask in range(1, 1 << n):
        if pop[mask] <= 7:
            by_key.setdefault(reduced_pair(csum[mask], dprod[mask]), []).append(mask)
    tested = 0
    found = []
    for pmask in range(1, 1 << n):
        pk = pop[pmask]
        if pk > 3:
            continue
        # mass Q = 1 / mass P = dprod P / csum P, reduced
        key = reduced_pair(dprod[pmask], csum[pmask])
        for qmask in by_key.get(key, ()):  # candidates with mass Q = 1 / mass P
            if qmask & pmask:
                continue
            if pk + pop[qmask] > 7:
                continue
            tested += 1
            if csum[pmask] * csum[qmask] == dprod[pmask] * dprod[qmask]:
                found.append((pmask, qmask))
    need(not found, f"C11: a solution with a side of <= 3 primes exists in the box: {found[:3]}")
    sides_tested = sum(1 for m in range(1, 1 << n) if pop[m] <= 3)
    return {"box_primes": n, "small_sides_tested": sides_tested, "candidate_pairs_checked": tested,
            "solutions_in_box": 0, "outcome": "exhausted stated domain"}


def probe_prefix_mass(masses, odd):
    """Mirror of recipSum_le_of_K: random 2-free sets have mass <= M_|S| (integer comparison)."""
    rnd = random.Random(SEED + 1)
    pool = odd
    worst = Fraction(0)
    for _ in range(300):
        size = rnd.randint(1, 16)
        lst = rnd.sample(pool, size)
        d, c = dprod_of(lst), csum_of(lst)
        dk, nk = masses[size]
        need(c * dk <= nk * d, f"PREFIX_MASS_BOUND: mass exceeds M_{size} for a {size}-prime set")
        worst = max(worst, mass_of(lst))
    return {"probe": "PREFIX_MASS_BOUND", "sets": 300, "max_mass_seen": fmass(worst), "status": "pass"}


def probe_cofactor_product_trap():
    """M10: the cofactor congruences hold for (30, 1) but 30 does not divide 1^3."""
    n, d = 30, 1
    ps = [2, 3, 5]
    k = len(ps)
    for p in ps:
        need((n // p) % p == d % p, f"M10 probe: congruence fails for (30, 1) at p = {p}")
    prod = 1
    for i in range(k):
        term = 1
        for j in range(k):
            if j != i:
                term *= ps[j]
        prod *= term
    need(prod % n == 0, "M10 probe: the product of all cofactors is not 0 mod n")
    need((d ** k) % n != 0, "M10 probe: 1^3 is a multiple of 30, so the trap example is not a trap")
    return {"probe": "COFACTOR_PRODUCT_TRAP", "n": n, "d": d, "congruences_hold": True,
            "product_mod_n": prod % n, "n_divides_d_pow_k": False, "status": "pass",
            "note": "mixed cofactors contain p_i and vanish mod p_i; n | d^k does not follow"}


def probe_published_floor(record_bound):
    """Use the historical bound 60 as a regression test, without assessing current records."""
    need(PUBLISHED_UNION_FLOOR_LEAN == 60,
         f"PUBLISHED_FLOOR: the published floor is {PUBLISHED_UNION_FLOOR_LEAN}, not 60")
    need(record_bound > PUBLISHED_UNION_FLOOR_LEAN,
         f"PUBLISHED_FLOOR: planted: a claimed union bound of {record_bound} does not exceed the "
         f"published machine-checked {PUBLISHED_UNION_FLOOR_LEAN} (Bonfioli's 'sixty', not six)")
    return {"probe": "PUBLISHED_FLOOR", "published_lean_floor": PUBLISHED_UNION_FLOOR_LEAN,
            "union_bound_claimed_by_this_release": None, "status": "pass"}


# ---------------------------------------------------------------- orchestration

def check_side_conditions(primes):
    """Witness the ordering and membership hypotheses without assuming a solution."""
    examples = [
        ((3, 5, 7), (11, 13), (False, False)),
        ((3, 5), (2, 11), (False, True)),
        ((2, 3, 5), (7, 11), (True, False)),
    ]
    for p, q, location in examples:
        need(len(set(p + q)) == len(p + q) and set(p + q) <= set(primes),
             "expected disjoint prime sets")
        need((2 in p, 2 in q) == location, "unexpected location of 2")
        need(dprod_of(p) < dprod_of(q), "product order failed")
        need(len(p) < 4 and mass_of(p) * mass_of(q) != 1,
             "expected a nonsolution with fewer than four primes on the smaller side")
    return {"ordered_prime_pairs_without_equation": len(examples)}


def run_all(even_min=None, max_odd_primes=None, singleton_ok=False, two_as=2,
            pair_cap=Fraction(5, 6), trap_holds=False, record_bound=61):
    primes = sieve_primes(SIEVE_LIMIT)
    odd = [p for p in primes if p % 2 == 1]
    masses = prefix_masses(odd, 16)
    summary = {}
    summary["C0"] = check_prefix_masses(masses)
    summary["C1"] = check_rigidity(primes)
    summary["C2"] = check_odd_part_negative_control(odd, max_odd_primes)
    summary["C3"] = check_q_singleton(primes, singleton_ok)
    summary["C5"] = check_even_sharpness(masses, odd, even_min)
    summary["C6"] = check_no_mass_above_ten(odd)
    summary["C7"] = check_triple(odd, two_as)
    summary["C8"] = check_small_two_sides(odd, pair_cap)
    summary["C9"] = check_kovic_threshold(odd)
    summary["C10"] = check_dichotomy_mirror(odd)
    summary["C11"] = check_box_no_small_side()
    summary["side_conditions"] = check_side_conditions(primes)
    if trap_holds:
        need((1 ** 3) % 30 == 0, "PRODUCT_TRAP: 1^3 is not a multiple of 30, so the cofactor-product step is invalid")
    summary["fuzz_checks"] = [probe_prefix_mass(masses, odd), probe_rigidity_order(primes),
                              probe_cofactor_product_trap(), probe_published_floor(record_bound)]
    return summary


PLANTS = {
    "EVEN_BOUND_ELEVEN": ("the smaller-side bound for even 2-free sides tightened from 10 to 11",
                          lambda: run_all(even_min=11)),
    "Q_ODD_PART_LE_ONE": ("a set of mass below one containing 2 limited to one odd prime",
                          lambda: run_all(max_odd_primes=1)),
    "Q_SINGLETON": ("the side {2} claimed admissible", lambda: run_all(singleton_ok=True)),
    "MEMBER_TWO_READ_AS_THREE": ("the three-prime analysis run with the even member read as 3 "
                                 "(no triple of odd primes has mass > 1, so the case split is void)",
                                 lambda: run_all(two_as=3)),
    "PAIR_CAP_FOUR_FIFTHS": ("the cap 5/6 on the mass of {2, a} tightened to 4/5",
                            lambda: run_all(pair_cap=Fraction(4, 5))),
    "PRODUCT_TRAP": ("the false cofactor-product step (M10) claimed valid",
                     lambda: run_all(trap_holds=True)),
    "BONFIOLI_SIX": ("the published union floor read as 6 and an 8-prime bound claimed as a record",
                     lambda: run_all(record_bound=8)),
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--plant", choices=sorted(PLANTS))
    ap.add_argument("--constants")
    ap.add_argument("--constants-script-name", default="checks/verify_two_location.py")
    args = ap.parse_args()
    if args.plant is not None:
        desc, fn = PLANTS[args.plant]
        try:
            fn()
        except VerificationViolation as exc:
            print(f"VIOLATION: {args.plant} planted ({desc}): {exc}")
            return EXIT_VIOLATION
        print(f"VIOLATION: none ({args.plant} planted fault was NOT detected)")
        return EXIT_FAIL
    if args.self_test:
        detected = 0
        for name in sorted(PLANTS):
            desc, fn = PLANTS[name]
            try:
                fn()
            except VerificationViolation as exc:
                print(f"VIOLATION: {name} planted ({desc}): {exc}")
                detected += 1
            else:
                print(f"ERROR: planted fault {name} unexpectedly passed!")
                return EXIT_FAIL
        summary = run_all()
        print(json.dumps(summary, indent=1, sort_keys=True))
        print("CONTROL_OK")
        return EXIT_OK
    try:
        summary = run_all()
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        return EXIT_VIOLATION
    print(json.dumps(summary, indent=1, sort_keys=True))
    if args.constants:
        odd = [p for p in sieve_primes(SIEVE_LIMIT) if p % 2 == 1]
        masses = prefix_masses(odd, 12)
        with open(os.path.abspath(__file__), "rb") as fh:
            sha = hashlib.sha256(fh.read()).hexdigest()
        consts = {
            "script_sha256": sha,
            "script": args.constants_script_name,
            "SMALLER_SIDE_EVEN": SMALLER_SIDE_EVEN,
            "SMALLER_SIDE_ODD": SMALLER_SIDE_ODD,
            "M_8_NUM": masses[8][1], "M_8_DEN": masses[8][0],
            "M_9_NUM": masses[9][1], "M_9_DEN": masses[9][0],
            "M_10_NUM": masses[10][1], "M_10_DEN": masses[10][0],
            "M_8": round(f(masses[8]), 9), "M_9": round(f(masses[9]), 9),
            "M_10": round(f(masses[10]), 9), "M_11": round(f(masses[11]), 9),
            "PAIR_CAP": "5/6", "TRIPLE_CSUM": 31,
            "PUBLISHED_UNION_FLOOR_LEAN": PUBLISHED_UNION_FLOOR_LEAN,
        }
        with open(args.constants, "w", encoding="utf-8") as fh:
            json.dump(consts, fh, indent=1, sort_keys=True)
            fh.write("\n")
    print("CONTROL_OK")
    print("RESULT: PASS")
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
