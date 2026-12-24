#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for the odd-k-prime-side all-odd barriers (Erdős #307).

Companion of `Erdos307/OddSides*.lean`.  Everything is recomputed from scratch (sieve + integer
arithmetic) and compared with the generated tables `odd_sides_tables.json` and with the literals of
`Erdos307/OddSidesData.lean`:

  C1  parity law, finite range: for every set `S` of at most 5 primes from the first 12 odd primes,
      `csum S % 2 == |S| % 2` (the kernel proves it in general via `csum_mod_two_of_odd`).
  C2  `listDN` replay: for each `k` in {3,5,7}, `listDN K_k = (mkD_k, mkN_k)` and
      `listDN R_k = (D_k, N_k)` for the lists of the Lean data module (parsed from the file).
  C3  certificates: `K_k` is exactly the first `k` odd primes; `R_k` is exactly the first `N_k - 1`
      odd primes; the certificate lists `CK_k`, `CR_k`, `CT` are exactly `[(x, d) for odd x in
      range]` with `d = 0` for primes and `d` = least prime factor otherwise; `trial` is exactly the
      list of odd primes <= 241.
  C4  the inequality chain, exactly: `S_odd(N_k - 1) = N_k / D_k < M_k + 1 / M_k <= S_odd(N_k)`
      (sharpness/minimality of `N_k`), with `M_k = mkN_k / mkD_k`, and `M_k <= 1`.
  C5  the one-variable inequality `s + 1/s >= M_k + 1/M_k` for every `s = mkN/mkD` with
      `0 < s <= M_k`, `s` a reciprocal mass of an odd-prime set of size `<= k` from the first
      12 odd primes (finite-range confirmation of `add_one_div_le`).
  C6  a Python mirror of the Lean bounded trial division `isPrimeBy` agrees with the sieve for every
      odd `n <= max(B) + 2`; the limit control `251 * 257` passes the test although composite
      (the bound `n < 243^2` in `prime_of_isPrimeBy` is necessary).
  C7  a Python mirror of the Lean certificate scan (`stepC`, `scan`, `scanRange`) succeeds on all
      seven certificate lists (the kernel-checked cover statements are true) and fails on the
      negative controls (a missing prime, a wrong factor).

Usage:
  python3 verify_odd_sides.py
  python3 verify_odd_sides.py --self-test        (5 planted faults must be detected, then CONTROL_OK)
  python3 verify_odd_sides.py --plant NAME       (exit 10 + `VIOLATION:` when the plant is detected)
"""
from fractions import Fraction
import argparse
import itertools
import json
import os
import re
import sys

# The generated constants have up to 24577 decimal digits; lift CPython's int/str conversion guard
# (Python >= 3.11 refuses int() on strings longer than 4300 digits by default).
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


EXIT_OK = 0
EXIT_FAIL = 1
EXIT_VIOLATION = 10

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
N_OF = {3: 5763, 5: 1802, 7: 1437}      # the barriers claimed in Lean
Q_OF = {3: 5760, 5: 1797, 7: 1430}      # the `|Q|` bounds claimed in Lean (N_k - k)
TRIAL_BOUND = 241                       # odd prime; the bounded test is sound below (241 + 2)^2
SENTINEL = (0, 0)


class VerificationViolation(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise VerificationViolation(msg)


def sieve_primes(limit):
    s = bytearray([1]) * (limit + 1)
    s[0] = s[1] = 0
    for p in range(2, int(limit ** 0.5) + 1):
        if s[p]:
            s[p * p: limit + 1: p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i in range(2, limit + 1) if s[i]]


def csum(lst):
    n = 1
    for p in lst:
        n *= p
    return sum(n // p for p in lst)


def list_dn(lst):
    """Lean `listDN`: foldl (fun acc p => (acc.1 * p, acc.2 * p + acc.1)) (1, 0)."""
    d, n = 1, 0
    for p in lst:
        d, n = d * p, n * p + d
    return d, n


# ------------------------------------------------------------------ Lean data binding

def parse_lean_data(path):
    """Extract the generated definitions `def <name> : List ℕ := [...]`,
    `def <name> : List (ℕ × ℕ) := [(a, b), ...]` and `def <name> : ℕ := <digits>` from the module."""
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    data = {}
    for m in re.finditer(r"^def (\w+) : List ℕ :=\s*\[(.*?)\]", text, flags=re.DOTALL | re.MULTILINE):
        data[m.group(1)] = [int(x) for x in re.findall(r"\d+", m.group(2))]
    n_lists = len(data)
    for m in re.finditer(r"^def (\w+) : List \(ℕ × ℕ\) :=\s*\[(.*?)\]", text, flags=re.DOTALL | re.MULTILINE):
        need(m.group(1) not in data, f"duplicate definition {m.group(1)} in {path}")
        pairs = re.findall(r"\((\d+),\s*(\d+)\)", m.group(2))
        body = re.sub(r"\(\d+,\s*\d+\)", "", m.group(2))
        need(re.fullmatch(r"[\s,]*", body) is not None, f"malformed pair list {m.group(1)} in {path}")
        data[m.group(1)] = [(int(a), int(b)) for a, b in pairs]
    n_pairs = len(data) - n_lists
    for m in re.finditer(r"^def (\w+) : ℕ :=\s*(\d+)", text, flags=re.MULTILINE):
        need(m.group(1) not in data, f"duplicate definition {m.group(1)} in {path}")
        data[m.group(1)] = int(m.group(2))
    n_ints = len(data) - n_lists - n_pairs
    need((n_lists, n_pairs, n_ints) == (7, 7, 12),
         f"expected 7 lists, 7 certificate lists and 12 integer constants in {path}, "
         f"found {n_lists}, {n_pairs}, {n_ints}")
    return data


# ------------------------------------------------------------------ Lean mirrors

def least_prime_factor(x, primes):
    for p in primes:
        if p * p > x:
            break
        if x % p == 0:
            return p
    return 0


def no_factor_by_mirror(n, trial):
    """Mirror of Lean `noFactorBy n trial`."""
    for p in trial:
        if n < p * p:
            return True
        if n == p:
            return True
        if n % p == 0:
            return False
    return True


def is_prime_by_mirror(n, trial):
    """Mirror of Lean `isPrimeBy` (bounded trial division by the odd primes <= 241)."""
    return 2 < n and n % 2 == 1 and no_factor_by_mirror(n, trial)


def step_c_mirror(x, cur):
    """Mirror of Lean `stepC`; the cursor is a list of pairs, `None` the absorbing failure state."""
    if cur is None:
        return None
    if x % 2 != 1:
        return cur
    if not cur:
        return None
    y, d = cur[0]
    ok = y == x and d < x and (d == 0 or (2 <= d and x % d == 0))
    return cur[1:] if ok else None


def scan_mirror(lo, cur, n):
    """Mirror of Lean `scan lo cur n`: the numbers `lo, lo + 2, ..., lo + 2 (n - 1)`."""
    for _ in range(n):
        cur = step_c_mirror(lo, cur)
        lo += 2
    return cur


def scan_range_mirror(lo, cur, n, fuel):
    """Mirror of Lean `scanRange lo cur n fuel` (ranges of more than 256 numbers are split)."""
    if fuel == 0 or n <= 256:
        return scan_mirror(lo, cur, n)
    first = scan_range_mirror(lo, cur, n // 2, fuel - 1)
    return scan_range_mirror(lo + 2 * (n // 2), first, n - n // 2, fuel - 1)


# ------------------------------------------------------------------ checks

def check_parity(odd_primes):
    """C1: `csum S % 2 == |S| % 2` for odd-prime sets (finite range)."""
    tested = 0
    pool = odd_primes[:12]
    for size in range(0, 6):
        for S in itertools.combinations(pool, size):
            need(csum(S) % 2 == size % 2, f"C1 parity: csum({S}) % 2 != {size % 2}")
            tested += 1
    return tested


def expected_certificate(lo, hi, primes, prime_set):
    """`[(x, d) for odd x in [lo, hi)]`, `d = 0` for a prime `x`, else the least prime factor of `x`."""
    return [(x, 0 if x in prime_set else least_prime_factor(x, primes))
            for x in range(lo, hi, 2)]


def check_tables(data, tabs, primes, odd_primes, nk_override=None):
    """C2-C4 with the parsed Lean data and the generated tables (recomputed)."""
    out = {}
    prime_set = set(primes)
    small_primes = [p for p in primes if p <= 1000]
    need(all(x * x > max(t["last_prime_of_prefix"] for t in tabs) for x in [small_primes[-1]]),
         "internal: trial primes for the certificate recomputation do not reach the range")
    for t in tabs:
        k = t["k"]
        K, R = data[f"K{k}"], data[f"R{k}"]
        CK, CR = data[f"CK{k}"], data[f"CR{k}"]
        mkD, mkN, D, N = data[f"mkD{k}"], data[f"mkN{k}"], data[f"D{k}"], data[f"N{k}"]
        Nk = N_OF[k] if nk_override is None else nk_override[k]
        # C3: genuine prime prefixes and exact certificates
        need(K == t["K"] and K[-1] == t["K_B"], f"C3: K{k} is not the first {k} odd primes")
        need(len(R) == Nk - 1, f"C3: R{k} has length {len(R)}, expected N_{k}-1 = {Nk - 1}")
        need(R == odd_primes[: Nk - 1], f"C3: R{k} is not the first {Nk - 1} odd primes")
        need(CK == expected_certificate(3, K[-1] + 1, small_primes, prime_set), f"C3: certificate CK{k} is wrong")
        need(CR == expected_certificate(3, R[-1] + 1, small_primes, prime_set), f"C3: certificate CR{k} is wrong")
        # consistency with the generated json tables
        need([int(x) for x in t["R"]] == R, f"json/Lean list mismatch for k={k}")
        need([(int(a), int(b)) for a, b in t["CK"]] == CK and [(int(a), int(b)) for a, b in t["CR"]] == CR,
             f"json/Lean certificate mismatch for k={k}")
        need((int(t["mkD"]), int(t["mkN"]), int(t["D"]), int(t["N"])) == (mkD, mkN, D, N),
             f"json/Lean constant mismatch for k={k}")
        # C2: listDN replay
        need(list_dn(K) == (mkD, mkN), f"C2: listDN K{k} != (mkD{k}, mkN{k})")
        need(list_dn(R) == (D, N), f"C2: listDN R{k} != (D{k}, N{k})")
        # C4: the exact inequality chain
        M = Fraction(mkN, mkD)
        T = M + 1 / M
        S_prev = Fraction(N, D)
        need(M <= 1, f"C4: M_{k} > 1")
        need(S_prev < T, f"C4: S_odd(N_{k}-1) = {float(S_prev):.9f} is not < T_{k} = {float(T):.9f}")
        Dn, Nn = list_dn(odd_primes[:Nk])
        S_n = Fraction(Nn, Dn)
        need(T <= S_n, f"C4: T_{k} = {float(T):.9f} is not <= S_odd(N_{k}) = {float(S_n):.9f}")
        need(0 < D, f"C4: D{k} is not positive")
        out[k] = {"M": M, "T": T, "S_prev": S_prev, "S_n": S_n, "digits_D": len(str(D)),
                  "mkN": mkN, "mkD": mkD, "last": R[-1]}
    return out


def check_trial(data, primes):
    """C3 (trial list): `trial` is the list of odd primes <= 241 and `CT` its certificate."""
    odd_small = [p for p in primes if p != 2 and p <= TRIAL_BOUND]
    need(data["trial"] == odd_small, "C3: trial is not the list of odd primes <= 241")
    need(len(data["trial"]) == 52 and data["trial"][-1] == TRIAL_BOUND,
         "C3: unexpected size or end of the trial list")
    need(data["CT"] == expected_certificate(3, TRIAL_BOUND + 1, [p for p in primes if p <= 1000], set(primes)),
         "C3: certificate CT is wrong")
    return len(data["CT"])


def check_isPrimeBy_mirror(limit, trial, is_prime):
    """C6: the bounded trial-division mirror equals the sieve for every odd n <= limit,
    and the limit control behaves as documented."""
    tested = 0
    for n in range(1, limit + 1, 2):
        need(is_prime_by_mirror(n, trial) == is_prime(n), f"C6: isPrimeBy mirror disagrees at n={n}")
        tested += 1
    limit_control = 251 * 257
    need(is_prime_by_mirror(limit_control, trial) and not is_prime(limit_control),
         "C6: limit control 251*257 does not behave as documented")
    need(limit < (TRIAL_BOUND + 2) ** 2, "C6: the table range exceeds the soundness bound of isPrimeBy")
    return tested


def check_scan_mirror(data, tabs, n_offset=0, bad_factor=False):
    """C7: the kernel-checked certificate scans succeed for every table list, and fail for the
    negative controls."""
    tested = 0

    def run(cert, last):
        n = (last - 3) // 2 + 1 + n_offset
        return scan_range_mirror(3, list(cert) + [SENTINEL], n, 64)

    for name, cert, last in (("CT", data["CT"], TRIAL_BOUND),):
        end = run(cert, last)
        need(end == [SENTINEL], f"C7: scan through {name} ends at {str(end)[:40]}, not [(0, 0)]")
        tested += 1
    for t in tabs:
        k = t["k"]
        for name, cert, last in ((f"CK{k}", data[f"CK{k}"], data[f"K{k}"][-1]),
                                 (f"CR{k}", data[f"CR{k}"], data[f"R{k}"][-1])):
            cert = list(cert)
            if bad_factor and name == f"CR{k}":
                cert = [(x, 1 if x == 9 else d) for x, d in cert]     # planted: a wrong factor
            end = run(cert, last)
            need(end == [SENTINEL], f"C7: scan through {name} ends at {str(end)[:40]}, not [(0, 0)]")
            tested += 1
    # negative controls (as in `witness_cover_K5_negative`, `witness_cover_K5_negative_factor`)
    missing = [(3, 0), (5, 0), (7, 0), (9, 3), (11, 0), (15, 3)]
    need(scan_range_mirror(3, missing + [SENTINEL], 6, 0) is None, "C7: scan with 13 missing did not fail")
    wrong = [(3, 0), (5, 0), (7, 0), (9, 5)]
    need(scan_range_mirror(3, wrong + [SENTINEL], 4, 0) is None, "C7: scan with a wrong factor did not fail")
    return tested + 2


def check_one_variable(tabs, odd_primes):
    """C5: `s + 1/s >= M_k + 1/M_k` for all odd-prime sets of size <= k (first 12 odd primes)."""
    tested = 0
    pool = odd_primes[:12]
    for t in tabs:
        k = t["k"]
        M = Fraction(int(t["mkN"]), int(t["mkD"]))
        T = M + 1 / M
        for size in range(1, k + 1):
            for S in itertools.combinations(pool, size):
                s = Fraction(csum(S), list_dn(list(S))[0])
                if s <= M:
                    need(s + 1 / s >= T, f"C5: s + 1/s < M_{k} + 1/M_{k} for S={S}")
                    tested += 1
    return tested


def run_all(nk_override=None, shift=Fraction(0), want_K=None, n_offset=0, bad_factor=False):
    """Run every check; `nk_override`, `shift`, `want_K`, `n_offset`, `bad_factor` are the
    planted-fault knobs."""
    with open(os.path.join(HERE, "odd_sides_tables.json"), "r", encoding="utf-8") as fh:
        doc = json.load(fh)
    tabs = doc["tables"]
    need([t["k"] for t in tabs] == sorted(N_OF), "tables: unexpected k list in odd_sides_tables.json")
    primes = sieve_primes(200000)
    odd_primes = [p for p in primes if p != 2]
    data = parse_lean_data(os.path.join(ROOT, "Erdos307", "OddSidesData.lean"))
    tested_par = check_parity(odd_primes)
    res = check_tables(data, tabs, primes, odd_primes, nk_override=nk_override)
    tested_cert = check_trial(data, primes)
    for k, r in res.items():
        # planted knob `shift`: require the stronger bound T + shift <= S_odd(N_k)
        need(r["T"] + shift <= r["S_n"], f"C4: planted: T_{k} + shift > S_odd(N_{k})")
        # planted knob `want_K`: pretend the first-k list should have k-1 elements
        if want_K is not None:
            need(len(data[f"K{k}"]) == want_K, f"C3: planted: |K{k}| != {want_K}")
        # the |Q| bound claimed in Lean is N_k - k
        need(Q_OF[k] == N_OF[k] - k, f"Q bound {Q_OF[k]} is not N_{k} - {k}")
    tested_one = check_one_variable(tabs, odd_primes)
    maxB = max(t["last_prime_of_prefix"] for t in tabs) + 2
    prime_set = set(primes)
    tested_mirror = check_isPrimeBy_mirror(maxB, data["trial"], lambda x: x in prime_set)
    tested_scan = check_scan_mirror(data, tabs, n_offset=n_offset, bad_factor=bad_factor)
    return {"C1_parity_sets": tested_par,
            "C3_certificate_entries": tested_cert + sum(len(data[f"CK{t['k']}"]) + len(data[f"CR{t['k']}"])
                                                       for t in tabs),
            "C5_one_variable_instances": tested_one,
            "C6_isPrimeBy_mirror_values": tested_mirror,
            "C6_limit_control": "251*257 passes the bounded test although composite (bound 243*243)",
            "C7_scan_checks": tested_scan,
            "tables": {str(k): {"N_k": (nk_override or N_OF)[k], "Q_min": Q_OF[k],
                                "len_R": (nk_override or N_OF)[k] - 1, "last_prime": r["last"],
                                "M_k_exact": f"{r['mkN']}/{r['mkD']}",
                                "T_k_exact": f"{r['mkN'] ** 2 + r['mkD'] ** 2}/{r['mkN'] * r['mkD']}",
                                "M_k": round(float(r["M"]), 9), "T_k": round(float(r["T"]), 9),
                                "S_odd(N_k-1)": round(float(r["S_prev"]), 9),
                                "S_odd(N_k)": round(float(r["S_n"]), 9),
                                "margin_T_minus_S_prev": float(r["T"] - r["S_prev"]),
                                "margin_S_n_minus_T": float(r["S_n"] - r["T"]),
                                "digits_D": r["digits_D"]} for k, r in res.items()}}


PLANTS = {
    "N_MINUS_ONE": ("bounds weakened to N_k - 1 (the prefix R_k itself has |R_k| = N_k - 1 odd primes and mass below T_k)",
                    lambda: run_all(nk_override={3: 5762, 5: 1801, 7: 1436})),
    "T_SHIFT": ("the mass bound T_k claimed with a slack of 1/10^4 above S_odd(N_k)",
                lambda: run_all(shift=Fraction(1, 10 ** 4))),
    "K_SHORT": ("the side-mass table K_k read with one prime too few",
                lambda: run_all(want_K=2)),
    "SCAN_OFF_BY_ONE": ("the certificate scans shortened by one odd number (the last prefix prime uncovered)",
                        lambda: run_all(n_offset=-1)),
    "CERT_BAD_FACTOR": ("a composite certified with the non-factor 1 instead of its least prime factor",
                        lambda: run_all(bad_factor=True)),
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--plant", choices=sorted(PLANTS))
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
    print("CONTROL_OK")
    print("RESULT: PASS")
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
