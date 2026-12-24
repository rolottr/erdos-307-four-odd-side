#!/usr/bin/env python3
"""Generate the exact tables for the odd-k-prime-side all-odd barrier (Erdos #307).

For a solution (P, Q) of  1 = (sum_{p in P} 1/p)(sum_{q in Q} 1/q)  with P a set of k ODD primes
and k odd (so 2 notin P and, by the parity law, 2 notin Q), one has

    recipSum(P u Q) = recipSum P + 1/recipSum P >= M_k + 1/M_k =: T_k,
    M_k := 1/3 + 1/5 + ... + 1/o_k   (first k odd primes),

and recipSum(P u Q) <= S_odd(n) when |P u Q| <= n, S_odd(n) := sum of the reciprocals of the first
n odd primes.  Hence |P u Q| >= N_k, N_k := least n with S_odd(n) >= T_k.

This script computes, in exact integer arithmetic,
  * K_k      : the first k odd primes, with (mkD, mkN) = listDN K_k, so M_k = mkN / mkD,
  * R_k      : the first N_k - 1 odd primes, with (D, N) = listDN R_k, so S_odd(N_k - 1) = N / D,
  * the exact inequality  N * mkN * mkD < (mkN^2 + mkD^2) * D    (i.e. S_odd(N_k - 1) < T_k),
  * the minimality witness S_odd(N_k) >= T_k,
and emits `odd_sides_tables.json` plus the Lean data module `Erdos307/OddSidesData.lean`.

Certificates (so that the Lean kernel checks need as few reduction steps as possible):

  * `trial`  : the 52 odd primes up to 241, the trial-division list for the bounded primality test
               (sound for `n < 243^2 = 59049`);
  * `CT`     : certificate list for the odd numbers `3, 5, ..., 241`: `(x, 0)` if `x` is prime,
               `(x, d)` with `d` the least prime factor if `x` is composite;
  * `CK k`, `CR k` : the same for the odd numbers up to the last element of `K k`, `R k`.

A cursor scan through a certificate list (see `Erdos307/OddSidesLemmas.lean`) shows that every odd
prime below the end of the range is declared prime in the list; the bounded trial division shows that
the declared primes are prime.
"""
import argparse
import json
import os
from fractions import Fraction
import sys

# The generated constants have up to 24577 decimal digits; lift CPython's int/str conversion guard
# (Python >= 3.11 refuses int() on strings longer than 4300 digits by default).
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)



def sieve(limit):
    s = bytearray([1]) * (limit + 1)
    s[0] = s[1] = 0
    for p in range(2, int(limit ** 0.5) + 1):
        if s[p]:
            s[p * p: limit + 1: p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i in range(2, limit + 1) if s[i]]


def list_dn(lst):
    """Lean `listDN`: foldl (fun acc p => (acc.1 * p, acc.2 * p + acc.1)) (1, 0)."""
    d, n = 1, 0
    for p in lst:
        d, n = d * p, n * p + d
    return d, n


TRIAL_BOUND = 241   # odd prime; (241 + 2)^2 = 59049 > 56828


def least_prime_factor(x, primes):
    for p in primes:
        if p * p > x:
            break
        if x % p == 0:
            return p
    return 0


def certificate(lo, hi, primes):
    """[(x, d) for x in lo, lo+2, .., hi-1], d = 0 if x prime else the least prime factor of x."""
    return [[x, least_prime_factor(x, primes)] for x in range(lo, hi, 2)]


def fmt_pairs(pairs, per_line=8):
    parts = ["(%d, %d)" % (x, d) for x, d in pairs]
    lines = []
    for i in range(0, len(parts), per_line):
        lines.append(", ".join(parts[i:i + per_line]))
    return "  [" + ("\n   " + ",\n   ".join(lines)) + "]"


def frac_le(num, den, t):
    """num/den >= t (as Fraction), exactly."""
    return num * t.denominator >= t.numerator * den


def table_for(k, odd_primes, with_prefix=True):
    K = odd_primes[:k]
    mkD, mkN = list_dn(K)
    M = Fraction(mkN, mkD)
    T = M + 1 / M
    # least n with S_odd(n) >= T
    D, N = 1, 0
    n = None
    for i, p in enumerate(odd_primes, start=1):
        N = N * p + D
        D *= p
        if frac_le(N, D, T):
            n = i
            break
    if n is None:
        raise SystemExit(f"k={k}: no N_k found in sieve range")
    Dn, Nn = D, N                     # S_odd(n) = Nn / Dn
    R = odd_primes[: n - 1] if with_prefix else None
    Dr, Nr = list_dn(R) if with_prefix else (0, 0)
    T_num = mkN * mkN + mkD * mkD     # T = T_num / (mkN * mkD)
    T_den = mkN * mkD
    # S_odd(n-1) < T   <=>   Nr * T_den < T_num * Dr
    strict_ok = Nr * T_den < T_num * Dr
    # S_odd(n) >= T     <=>   Nn * T_den >= T_num * Dn
    min_ok = Nn * T_den >= T_num * Dn
    cert_primes = [p for p in odd_primes if p <= 1000]
    tab = {
        "CK": certificate(3, K[-1] + 1, cert_primes),
        "CR": certificate(3, R[-1] + 1, cert_primes),
        "k": k,
        "K": K, "K_B": K[-1], "mkD": str(mkD), "mkN": str(mkN),
        "M_k": str(M), "T_k": str(T), "T_num": str(T_num), "T_den": str(T_den),
        "N_k": n, "last_prime_of_prefix": R[-1], "next_odd_prime": odd_primes[n - 1],
        "prefix_len": n - 1,
        "R": R, "D": str(Dr), "N": str(Nr),
        "digits_D": len(str(Dr)), "digits_N": len(str(Nr)),
        "S_prefix_lt_T": strict_ok, "S_n_ge_T": min_ok,
    }
    return tab


def fmt_list(lst, per_line=12):
    parts = [str(x) for x in lst]
    lines = []
    for i in range(0, len(parts), per_line):
        lines.append(", ".join(parts[i:i + per_line]))
    return "  [" + ("\n   " + ",\n   ".join(lines)) + "]"


def gen_lean(tabs, cover_chunk=512):
    out = []
    out.append("module\n")
    out.append("public import Erdos307.PrimeBounds\n")
    out.append("/-! # Odd-Side Mass Tables (generated by `scripts/gen_odd_sides.py`; do not edit by hand)")
    out.append("")
    out.append("Exact prime lists and integer constants for the all-odd barrier for odd `k`-prime sides")
    out.append("(k = " + ", ".join(str(t["k"]) for t in tabs) + ").  For each `k`: `K k` is the list of the first `k` odd primes")
    out.append("and `(mkD k, mkN k) = listDN (K k)`, so that `recipSum (K k).toFinset = mkN k / mkD k =: M k`;")
    out.append("`R k` is the list of the first `N k - 1` odd primes and `(D k, N k) = listDN (R k)`, so that")
    out.append("`recipSum (R k).toFinset = N k / D k` is the reciprocal mass of the first `N k - 1` odd primes.")
    out.append("The kernel checks of these tables live in `Erdos307/OddSides*.lean`.")
    out.append("-/\n")
    out.append("@[expose] public section\n")
    out.append("set_option maxRecDepth 4000000")
    out.append("set_option maxHeartbeats 4000000000\n")
    out.append("namespace Erdos307")
    out.append("namespace OddSides\n")
    for t in tabs:
        k = t["k"]
        out.append(f"/-- The first {k} odd primes. -/")
        out.append(f"def K{k} : List ℕ :={fmt_list(t['K'])}\n")
        out.append(f"/-- `listDN K{k}`: `M_{k} = mkN{k} / mkD{k}`. -/")
        out.append(f"def mkD{k} : ℕ := {t['mkD']}")
        out.append(f"def mkN{k} : ℕ := {t['mkN']}\n")
        out.append(f"/-- The first {t['prefix_len']} odd primes (one fewer than `N_{k} = {t['N_k']}`). -/")
        out.append(f"def R{k} : List ℕ :={fmt_list(t['R'])}\n")
        out.append(f"/-- `listDN R{k}`: the reciprocal mass of `R{k}` is `N{k} / D{k}`. -/")
        out.append(f"def D{k} : ℕ :=\n   {t['D']}")
        out.append(f"def N{k} : ℕ :=\n   {t['N']}\n")
        out.append(f"/-- Certificate for the odd numbers `3, 5, …, {t['K_B']}`: `(x, 0)` for a prime `x`, "
                   f"`(x, d)` with `d` the least prime factor otherwise. -/")
        out.append(f"def CK{k} : List (ℕ × ℕ) :={fmt_pairs(t['CK'])}\n")
        out.append(f"/-- Certificate for the odd numbers `3, 5, …, {t['last_prime_of_prefix']}`. -/")
        out.append(f"def CR{k} : List (ℕ × ℕ) :={fmt_pairs(t['CR'])}\n")
    out.append("/-- The odd primes up to 241: the trial-division list of the bounded primality test. -/")
    out.append(f"def trial : List ℕ :={fmt_list(TRIAL)}")
    out.append("/-- Certificate for the odd numbers `3, 5, …, 241` (primality of the trial list). -/")
    out.append(f"def CT : List (ℕ × ℕ) :={fmt_pairs(CT)}\n")
    out.append("end OddSides")
    out.append("end Erdos307")
    out.append("")
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ks", default="3,5,7")
    ap.add_argument("--out-json")
    ap.add_argument("--out-lean")
    args = ap.parse_args()
    ks = [int(x) for x in args.ks.split(",")]
    primes = sieve(200000)
    odd = [p for p in primes if p != 2]
    globals()["TRIAL"] = [p for p in odd if p <= TRIAL_BOUND]
    globals()["CT"] = certificate(3, TRIAL_BOUND + 1, [p for p in primes if p <= 1000])
    tabs = [table_for(k, odd) for k in ks]
    for t in tabs:
        if not (t["S_prefix_lt_T"] and t["S_n_ge_T"]):
            raise SystemExit(f"k={t['k']}: table check failed {t['S_prefix_lt_T']} {t['S_n_ge_T']}")
        print(f"k={t['k']}: M_k={t['M_k']} ({float(Fraction(t['M_k'])):.6f})  T_k={t['T_k']}  "
              f"N_k={t['N_k']}  prefix={t['prefix_len']} primes up to {t['last_prime_of_prefix']}  "
              f"next={t['next_odd_prime']}  digits(D)={t['digits_D']}")
    if args.out_json:
        with open(args.out_json, "w", encoding="utf-8") as fh:
            json.dump({"trial": TRIAL, "trial_bound": TRIAL_BOUND, "CT": CT, "tables": tabs},
                      fh, indent=1, sort_keys=True)
            fh.write("\n")
    if args.out_lean:
        with open(args.out_lean, "w", encoding="utf-8") as fh:
            fh.write(gen_lean(tabs))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
