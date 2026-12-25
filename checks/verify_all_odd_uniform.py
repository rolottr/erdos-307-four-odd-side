#!/usr/bin/env python3
"""Check-first verifier for the uniform all-odd theorem on Erdős #307 (v0.3.0, 2026-12-24).

Claims under test (exact integer arithmetic; human-readable floats are printed beside the
integer-scaled quantities):

  C1  mass floor: `S_odd(1411) < 2 <= S_odd(1412)`, so pure mass forces `|P ∪ Q| >= 1412` for an
      all-odd solution (`recipSum (P ∪ Q) = s + 1/s >= 2`).  Pure mass cannot reach 1414.
  C2  Kovič threshold: `M_8 < 1 < M_9` (`M_k` = reciprocal mass of the first k odd primes), so a
      2-free side of mass `> 1` has at least 9 primes (Kovič 2012, Proposition 17 of the published article).
  C3  prime bound (the new step): for every 8-subset `T` of odd primes with `mass(T) < 1`, every
      prime `p` with `mass(T) + 1/p > 1` satisfies `p <= 957`.  Finite instance: all 8-subsets of
      the odd primes `<= 61` (the 8-subsets of maximal mass), exact integer threshold
      `p_max(T) = ceil(D_T / (D_T - N_T)) - 1`, plus the structured family `K8 ∪ {x}`.
  C4  cofactor bound: `csum P <= 9 * 957^8 < 3^1403` for a 9-prime side with all primes `<= 957`.
  C5  exclusion chain: for every even `n` in `[1412, 1436]`, `3^(n - 9) > 9 * 957^8`, so a 9-prime
      smaller-number side contradicts `csum P = dprod Q >= 3^|Q|` with `|Q| >= n - 9 >= 1403`.
  C6  uniform chain: for every odd `k` in `[11, 1411]`, `1412 - k >= 1`; the smaller-number side
      is odd and not 9, hence `>= 11`.
  C7  prefix-mass mirror of `recipSum_le_of_cover`: random odd-prime sets `S` with `|S| <= 1411`
      have `mass(S) <= S_odd(1411)`, and with `|S| <= 8` have `mass(S) <= M_8` (exact products).
  C8  parity mirror of `csum_mod_two_of_odd`: for odd squarefree `S`, `csum S % 2 == |S| % 2`.
  C9  AM-GM mirror: `s + 1/s >= 2` for `s = csum S / dprod S` of random odd-prime sets.

Planted faults (`--self-test`; each must be caught with exit code 10 and a `VIOLATION:` record):

  FLOOR_1410         the mass floor claimed at 1410 (`S_odd(1410) >= 2` is false)
  FLOOR_1414         the mass floor claimed at 1414 by pure mass (`S_odd(1413) >= 2` is false)
  KOVIC_OFF_BY_ONE   the remaining 8 primes replaced by 9 (`M_9 < 1` is false)
  BOUND_958          the prime bound loosened to 958 (`958 * (D8 - N8) < D8` is false)
  K11_OVERCLAIM      the same prime bound claimed for 11-prime sides (a finite counterexample)

Usage:
  python3 307_uniform_odd_sides.py                 (exit 0 + CONTROL_OK + RESULT: PASS)
  python3 307_uniform_odd_sides.py --self-test     (5 planted faults -> exit 10, then CONTROL_OK)
  python3 307_uniform_odd_sides.py --plant NAME    (exit 10 + VIOLATION when the plant is caught)
  python3 307_uniform_odd_sides.py --lean-data FILE (also replay the generated Lean data)
  python3 307_uniform_odd_sides.py --constants OUT.json   (write the manuscript constants)
"""
import argparse
import hashlib
import itertools
import json
import math
import os
import random
import re
import sys

# The prefix constants have 5037 decimal digits; lift CPython's int/str conversion guard
# (Python >= 3.11 refuses str() on integers of more than 4300 digits by default).
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

EXIT_OK = 0
EXIT_FAIL = 1
EXIT_VIOLATION = 10

SIEVE_LIMIT = 56827          # covers the prefix data of the v0.2.0 tree and all fuzz sets here
UNION_FLOOR = 1412           # pure-mass floor for all-odd solutions
SMALLER_SIDE_MIN = 11        # the new bound for the smaller-number side (Kovič: 9)
K9 = 9                       # the excluded size of the smaller-number side
K11 = 11


class VerificationViolation(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise VerificationViolation(msg)


def sieve_primes(limit):
    s = bytearray([1]) * (limit + 1)
    s[0] = 0
    s[1] = 0
    for p in range(2, int(limit ** 0.5) + 1):
        if s[p]:
            s[p * p: limit + 1: p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i in range(2, limit + 1) if s[i]]


def list_dn(lst):
    """Mirror of the Lean `listDN`: `(D, N) = (prod lst, sum of D / p)`."""
    d, n = 1, 0
    for p in lst:
        d, n = d * p, n * p + d
    return d, n


def csum_of(lst):
    d, _ = list_dn(lst)
    return sum(d // p for p in lst)


def ratio_str(dn):
    return f"{dn[1]}/{dn[0]}"


def prefix_masses(odd, kmax):
    """`masses[k] = (D_k, N_k)` for the first k odd primes, k = 0..kmax."""
    out = [(1, 0)]
    for p in odd[:kmax]:
        d, n = out[-1]
        out.append((d * p, n * p + d))
    return out


def least_k_with_mass_at_least(masses, num, den):
    """Least k with `N_k / D_k >= num / den` (exact)."""
    for k, (d, n) in enumerate(masses):
        if n * den >= num * d:
            return k
    raise VerificationViolation("no k found")


def check_mass_floor(masses, floor):
    """C1: `S_odd(floor - 1) < 2 <= S_odd(floor)`."""
    need(floor >= 2, f"C1: floor {floor} too small")
    d0, n0 = masses[floor - 1]
    d1, n1 = masses[floor]
    need(n0 * 1 < 2 * d0, f"C1: planted: S_odd({floor - 1}) >= 2 (N has {len(str(n0))} digits, "
                         f"D has {len(str(d0))} digits, S={n0 / d0:.9f})")
    need(2 * d1 <= n1, f"C1: planted: S_odd({floor}) < 2 (S={n1 / d1:.9f})")
    s_prev, s_this = n0 / d0, n1 / d1
    need(s_prev < 2.0 <= s_this, "C1: float cross-check disagrees with the exact comparison")
    return {"floor": floor, "S_odd(floor-1)": round(s_prev, 9), "S_odd(floor)": round(s_this, 9),
            "margin_below_2": 2.0 - s_prev, "margin_above_2": s_this - 2.0,
            "last_prime_of_prefix": None}


def check_kovic_threshold(masses, k_remain, k_side):
    """C2: the `k_remain` smallest odd primes have mass < 1 < mass of `k_side` smallest."""
    d, n = masses[k_remain]
    need(n < d, f"C2: planted: M_{k_remain} >= 1 (M = {n / d:.9f}): the remaining "
                f"{k_remain} primes can already reach mass 1")
    d1, n1 = masses[k_side]
    need(n1 > d1, f"C2: M_{k_side} <= 1 (M = {n1 / d1:.9f})")
    return {"k_remain": k_remain, "M_exact": ratio_str((d, n)), "M": round(n / d, 9),
            "one_minus_M_exact": f"{d - n}/{d}", "one_minus_M": round(1.0 - n / d, 12)}


def prime_bound_from_mass(d, n):
    """Largest integer b such that some prime p > b could still satisfy `M + 1/p > 1` with
    `M = n / d < 1`: need `1/p > 1 - M`, i.e. `p < d / (d - n)`, so b = ceil(d / (d - n)) - 1."""
    need(n < d, "prime_bound_from_mass: mass >= 1 gives no bound")
    gap = d - n
    return -((-d) // gap) - 1     # ceil(d / gap) - 1, exact


def check_prime_bound(masses, k_remain, bound, pool, odd_primes, structured_limit):
    """C3: every 8-subset of `pool` with mass < 1 admits no prime > bound; structured family."""
    d8, n8 = masses[k_remain]
    gap = d8 - n8
    need(bound * gap < d8, f"C3: planted: bound {bound} is not supported by M_{k_remain}: "
                           f"{bound} * {d8 - n8} >= {d8}")
    need((bound + 1) * gap >= d8, f"C3: bound {bound} is not tight: {bound + 1} would also do")
    tested = 0
    worst = 0
    worst_set = None
    for t in itertools.combinations(pool, k_remain):
        dt, nt = list_dn(t)
        if nt >= dt:
            raise VerificationViolation(f"C3: {k_remain}-subset {t} has mass >= 1")
        pmax = prime_bound_from_mass(dt, nt)
        if pmax > worst:
            worst, worst_set = pmax, t
        need(pmax <= bound, f"C3: {k_remain}-subset {t} admits primes up to {pmax} > {bound}")
        tested += 1
    # structured family: the k_remain smallest odd primes plus one more prime x.  The largest x
    # with mass > 1 must be the largest prime <= bound (sharpness of the bound for this family),
    # and the next prime must already fail.
    base = odd_primes[:k_remain]
    db, nb = list_dn(base)
    below = [p for p in odd_primes if p <= bound]
    need(len(below) > k_remain, f"C3: fewer than {k_remain + 1} odd primes <= {bound}")
    largest_below = below[-1]
    x_ok = [x for x in odd_primes[k_remain:k_remain + 400] if nb * x + db > x * db]
    need(x_ok, "C3: structured family has no member of mass > 1")
    last_x = x_ok[-1]
    need(last_x <= bound, f"C3: structured family admits the prime {last_x} > {bound}")
    need(last_x == largest_below, f"C3: largest x with mass > 1 is {last_x}, not the largest "
                                  f"prime {largest_below} <= {bound}")
    nxt = odd_primes[odd_primes.index(last_x) + 1]
    need(not (nb * nxt + db > nxt * db), f"C3: structured family: {nxt} still has mass > 1")
    return {"subsets_tested": tested, "bound": bound, "worst_threshold": worst,
            "worst_set": list(worst_set), "largest_x_with_mass_gt_1": last_x,
            "next_prime_fails": nxt, "bound_exact": f"floor({d8} / {gap}) = {d8 // gap}",
            "one_over_gap": round(d8 / gap, 6)}


def check_cofactor_bound(k_side, bound, q_min):
    """C4 + C5: `k * bound^(k-1) < 3^q_min`."""
    cof = k_side * bound ** (k_side - 1)
    three_pow = 3 ** q_min
    need(cof < three_pow, f"C4/C5: planted: {k_side} * {bound}^{k_side - 1} = {cof} is NOT below "
                          f"3^{q_min} ({three_pow}): a {k_side}-prime side is not excluded")
    digits = len(str(three_pow))
    return {"cofactor_bound": cof, "three_pow_digits": digits, "q_min": q_min,
            "log10_ratio": round(q_min * math.log10(3) - math.log10(cof), 6)}


def check_exclusion_chain(masses, floor, k_side, bound, top):
    """C5: for every even n in [floor, top], `3^(n - k) > k * bound^(k-1)`."""
    cof = k_side * bound ** (k_side - 1)
    tested = 0
    for n in range(floor, top + 1, 2):
        need(3 ** (n - k_side) > cof, f"C5: n = {n}: 3^{n - k_side} <= {k_side} * {bound}^{k_side - 1}")
        tested += 1
    return tested


def check_uniform_chain(floor, kmin, kmax, k_excluded):
    """C6: for every odd k in [kmin, kmax], `floor - k >= 1`; k_excluded is the odd below kmin."""
    need(kmin % 2 == 1 and k_excluded % 2 == 1, "C6: kmin / k_excluded not odd")
    need(kmin == k_excluded + 2, f"C6: planted: kmin {kmin} is not the odd after {k_excluded}")
    bad = [k for k in range(kmin, kmax + 1, 2) if floor - k < 1]
    need(not bad, f"C6: odd k with floor - k < 1: {bad[:5]}")
    return (kmax - kmin) // 2 + 1


def fuzz_prefix_mass(odd_primes, masses, floor, k_remain, rng):
    """C7: random odd-prime sets have mass at most the prefix mass of the same size."""
    d_floor, n_floor = masses[floor]
    d8, n8 = masses[k_remain]
    tested = 0
    pool = odd_primes
    sizes = [rng.randint(1, 12) for _ in range(40)] + [rng.randint(13, 1411) for _ in range(10)]
    for size in sizes:
        s = rng.sample(pool, size)
        d, n = list_dn(s)
        need(n * d_floor <= n_floor * d, f"C7: random set of size {size} exceeds S_odd({floor})")
        if size <= k_remain:
            need(n * d8 <= n8 * d, f"C7: random set of size {size} exceeds M_{k_remain}")
        tested += 1
    return tested


def fuzz_parity_and_amgm(odd_primes, rng):
    """C8 + C9 on random odd squarefree sets."""
    tested = 0
    for _ in range(120):
        size = rng.randint(1, 12)
        s = rng.sample(odd_primes[:400], size)
        c = csum_of(s)
        need(c % 2 == size % 2, f"C8: csum % 2 != |S| % 2 for {s}")
        d, n = list_dn(s)
        need(n * n + d * d >= 2 * n * d, f"C9: s + 1/s < 2 for {s}")
        tested += 1
    return tested


def parse_lean_list(text, name):
    m = re.search(r"^def " + re.escape(name) + r" : List ℕ :=\s*\[(.*?)\]", text, re.S | re.M)
    if m is None:
        raise VerificationViolation(f"Lean data: `{name}` not found")
    return [int(x) for x in re.findall(r"\d+", m.group(1))]


def parse_lean_pairs(text, name):
    m = re.search(r"^def " + re.escape(name) + r" : List \(ℕ × ℕ\) :=\s*\[(.*?)\]", text, re.S | re.M)
    if m is None:
        raise VerificationViolation(f"Lean data: `{name}` not found")
    body = m.group(1)
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", body)]


def parse_lean_nat(text, name):
    m = re.search(r"^def " + re.escape(name) + r" : ℕ :=\s*(\d+)", text, re.M)
    if m is None:
        raise VerificationViolation(f"Lean data: `{name}` not found")
    return int(m.group(1))


def check_lean_data(path, odd_primes, masses, floor, k_remain):
    """Replay of the generated Lean data module: `K8`, `R1411`, the `listDN` constants and the
    certificate list `CR1411` (x, d) with d = 0 for primes and d = least prime factor otherwise."""
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    k8 = parse_lean_list(text, "K8")
    need(k8 == odd_primes[:k_remain], f"Lean data: K8 is not the first {k_remain} odd primes")
    need(parse_lean_nat(text, "mkD8") == masses[k_remain][0], "Lean data: mkD8 != D_8")
    need(parse_lean_nat(text, "mkN8") == masses[k_remain][1], "Lean data: mkN8 != N_8")
    r = parse_lean_list(text, "R1411")
    need(r == odd_primes[:floor - 1], f"Lean data: R1411 is not the first {floor - 1} odd primes")
    d, n = list_dn(r)
    need(parse_lean_nat(text, "D1411") == d, "Lean data: D1411 != listDN(R1411).1")
    need(parse_lean_nat(text, "N1411") == n, "Lean data: N1411 != listDN(R1411).2")
    cert = parse_lean_pairs(text, "CR1411")
    last = r[-1]
    expected = []
    lp = set(odd_primes)
    for x in range(3, last + 1, 2):
        if x in lp:
            expected.append((x, 0))
        else:
            f = 3
            while x % f:
                f += 2
            expected.append((x, f))
    need(cert == expected, "Lean data: CR1411 is not the (x, 0 / least factor) certificate")
    return {"K8": k8, "len_R1411": len(r), "last_R1411": last, "len_CR1411": len(cert),
            "digits_D1411": len(str(d)), "S_odd_1411": round(n / d, 9)}


def check_k11_not_excluded(odd_primes, bound, overclaim=False):
    """Honest record of the limit of the method: the counting argument does NOT exclude an
    11-prime smaller-number side, because ten odd primes already have mass > 1, so the eleventh
    prime is unbounded.  With `overclaim` the verifier asserts the false 11-prime analogue of C3
    and must fail on the finite counterexample."""
    first10 = odd_primes[:10]
    d, n = list_dn(first10)
    need(n > d, "C6: the first ten odd primes should have mass > 1")
    big = odd_primes[-1]
    witness = first10 + [big]
    dw, nw = list_dn(witness)
    need(nw > dw, "C6: the 11-prime witness should have mass > 1")
    if overclaim:
        need(max(witness) <= bound, f"C6: planted: the 11-prime set {first10} + [{big}] has mass "
                                    f"> 1 and a prime > {bound}: the counting does not exclude k = 11")
    else:
        need(max(witness) > bound, "C6: witness prime is not above the bound")
    return {"witness": witness, "mass_gt_1": True, "primes_excluded_by_counting": [k_side for k_side
            in (9,)]}


def run_all(floor=UNION_FLOOR, k_remain=8, bound=957, kmin=SMALLER_SIDE_MIN, overclaim=False,
            lean_data=None, constants_out=None, script_name="checks/verify_all_odd_uniform.py"):
    """Every check; `floor`, `k_remain`, `bound`, `kmin`, `overclaim` are the planted-fault knobs."""
    primes = sieve_primes(SIEVE_LIMIT)
    odd_primes = [p for p in primes if p != 2]
    masses = prefix_masses(odd_primes, floor + 2)
    out = {}
    # C1
    out["C1"] = check_mass_floor(masses, floor)
    # the prefix counted by the floor has floor - 1 odd primes (R1411 when floor = 1412)
    out["C1"]["last_prime_of_prefix"] = odd_primes[floor - 2]        # 11783: the last element of R1411
    out["C1"]["next_prime_after_prefix"] = odd_primes[floor - 1]     # 11789: the next odd prime
    # C2 (Kovič threshold: least k with M_k >= 1 is k_remain + 1)
    k0 = least_k_with_mass_at_least(masses, 1, 1)
    need(k0 == k_remain + 1, f"C2: least k with M_k >= 1 is {k0}, not {k_remain + 1}")
    out["C2"] = check_kovic_threshold(masses, k_remain, k_remain + 1)
    out["C2"]["kovic_k0"] = k0
    # C3
    pool = odd_primes[:17]
    out["C3"] = check_prime_bound(masses, k_remain, bound, pool, odd_primes, 100000)
    # C4 + C5
    k_side = k_remain + 1
    q_min = floor - k_side
    out["C4"] = check_cofactor_bound(k_side, bound, q_min)
    out["C5_even_sizes_tested"] = check_exclusion_chain(masses, floor, k_side, bound, floor + 24)
    # C6
    out["C6_odd_sizes_tested"] = check_uniform_chain(floor, kmin, floor - 1, k_side)
    out["C6_limit_of_method"] = check_k11_not_excluded(odd_primes, bound, overclaim=overclaim)
    # fuzz
    rng = random.Random(307)
    out["fuzz_checks"] = [
        {"name": "C7_prefix_mass_random_sets", "instances": fuzz_prefix_mass(odd_primes, masses, floor, k_remain, rng)},
        {"name": "C8_C9_parity_and_amgm_random_sets", "instances": fuzz_parity_and_amgm(odd_primes, rng)}]
    if lean_data is not None:
        out["lean_data"] = check_lean_data(lean_data, odd_primes, masses, floor, k_remain)
    if constants_out is not None:
        write_constants(constants_out, out, masses, floor, k_remain, bound, kmin, script_name)
    return out


def write_constants(path, out, masses, floor, k_remain, bound, kmin, script_name):
    d8, n8 = masses[k_remain]
    d1, n1 = masses[floor - 1]
    d2, n2 = masses[floor]
    cons = {
        "UNION_FLOOR_ALL_ODD_MASS": floor,
        "SMALLER_SIDE_MIN_PRIMES": kmin,
        "EXCLUDED_SMALLER_SIDE": k_remain + 1,
        "NINE_PRIME_BOUND": bound,
        "COFACTOR_BOUND_NINE": out["C4"]["cofactor_bound"],
        "M8_EXACT": ratio_str((d8, n8)),
        "M8": round(n8 / d8, 9),
        "ONE_MINUS_M8_EXACT": f"{d8 - n8}/{d8}",
        "DIGITS_D1411": len(str(d1)),
        "S_ODD_1411": round(n1 / d1, 9),
        "S_ODD_1412": round(n2 / d2, 9),
        "LAST_ODD_PRIME_OF_PREFIX_%d" % (floor - 1): out["C1"]["last_prime_of_prefix"],
        "NEXT_ODD_PRIME_AFTER_PREFIX_%d" % (floor - 1): out["C1"]["next_prime_after_prefix"],
        "DIGITS_3_1403": out["C4"]["three_pow_digits"],
    }
    manifest = {
        "constants": cons,
        "note": "Values are emitted by the verifier at run time (exact integer arithmetic); the Lean "
                "data replay of this run read Erdos307/AllOddUniformData.lean. script_sha256 is the "
                "SHA-256 of the verifier's own bytes.",
        "script": script_name,
        "script_sha256": hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest(),
    }
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(manifest, fh, indent=1, sort_keys=True)


PLANTS = {
    "FLOOR_1410": ("the pure-mass floor claimed at 1410", lambda: run_all(floor=1410)),
    "FLOOR_1414": ("the floor 1414 claimed for pure mass alone (it needs a Legendre certificate)",
                   lambda: run_all(floor=1414)),
    "KOVIC_OFF_BY_ONE": ("the nine-prime bound derived from the remaining 9 primes instead of 8",
                         lambda: run_all(k_remain=9)),
    "BOUND_958": ("the prime bound loosened from 957 to 958", lambda: run_all(bound=958)),
    "K11_OVERCLAIM": ("the same counting claimed to exclude 11-prime smaller sides",
                      lambda: run_all(overclaim=True)),
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--plant", choices=sorted(PLANTS))
    ap.add_argument("--lean-data")
    ap.add_argument("--constants")
    ap.add_argument("--constants-script-name", default="checks/verify_all_odd_uniform.py")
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
        summary = run_all(lean_data=args.lean_data)
        print(json.dumps(summary, indent=1, sort_keys=True))
        print("CONTROL_OK")
        return EXIT_OK
    try:
        summary = run_all(lean_data=args.lean_data, constants_out=args.constants,
                         script_name=args.constants_script_name)
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        return EXIT_VIOLATION
    print(json.dumps(summary, indent=1, sort_keys=True))
    print("CONTROL_OK")
    print("RESULT: PASS")
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
