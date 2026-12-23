#!/usr/bin/env python3
"""Deterministic exact-arithmetic verifier for the narrowed Erdős #307 Lean 4 theorems:
  - FourOddSide: |P| = 4, 2 not in P  ==>  145 <= |P u Q|, 141 <= |Q|,
    3*10^335 <= prod Q, 4*10^335 <= prod P, 10^671 <= prod (P u Q).
  - TwoTail & Mod-4 Law: first59Primes mod-4 exclusion (b1 = 27 == 3 mod 4),
    small-case verification of twoTail_norm_character, and upstream 59-prime bridge constants.
  - Non-vacuity witnesses (coprime {1,5}/{2,3}, {1,41}/{2,3,7}, ratio-1/2 prime pair).

Uses exact integer and Fraction arithmetic for all pass/fail decisions (zero bare asserts).
Run:
  python3 verify_307.py
  python3 verify_307.py --self-test
  python3 verify_307.py --write-constants constants.json
"""
from fractions import Fraction
import hashlib
import json
import math
import os
import sys


VIOLATION_EXIT = 10


class VerificationViolation(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise VerificationViolation(msg)


def sieve_primes(limit):
    s = bytearray(b"\x01") * (limit + 1)
    s[0] = s[1] = 0
    for p in range(2, int(limit ** 0.5) + 1):
        if s[p]:
            s[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i in range(2, limit + 1) if s[i]]


PRIMES = sieve_primes(50000)


def cf_convergents(num, den):
    need(den > 0, f"cf_convergents requires den > 0, got {den}")
    a_list = []
    x, y = num, den
    while y:
        q, r = divmod(x, y)
        a_list.append(q)
        x, y = y, r
    p2, p1 = 0, 1
    q2, q1 = 1, 0
    out = []
    for a in a_list:
        p = a * p1 + p2
        q = a * q1 + q2
        out.append((p, q))
        p2, p1 = p1, p
        q2, q1 = q1, q
    return out


def find_convergent(theta, T_max):
    for p, q in cf_convergents(theta.numerator, theta.denominator):
        if q > T_max:
            err = abs(Fraction(q) * theta - Fraction(p))
            if Fraction(T_max) * err < Fraction(1, 2):
                return p, q, err
    return None


def jacobi_symbol(a, n):
    need(n > 0 and n % 2 == 1, f"jacobi_symbol requires odd positive n, got {n}")
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def chi4(n):
    if n % 2 == 0:
        return 0
    return 1 if n % 4 == 1 else -1


def ceil_weight_sum(W, plist):
    return sum((W + p - 1) // p for p in plist)


def list_prod(plist):
    acc = 1
    for p in plist:
        acc *= p
    return acc


def verify_mass_reductions(q_cap=140, g_min=10**6):
    s_all = sum(Fraction(1, p) for p in PRIMES[:q_cap])
    s_no3 = sum(Fraction(1, p) for p in [p for p in PRIMES if p != 3][:q_cap])
    s_no37 = sum(Fraction(1, p) for p in [p for p in PRIMES if p not in {3, 7}][:q_cap])
    s_no35 = sum(Fraction(1, p) for p in [p for p in PRIMES if p not in {3, 5}][:q_cap])
    s_no3511 = sum(Fraction(1, p) for p in [p for p in PRIMES if p not in {3, 5, 11}][:q_cap])
    checks = [
        ("no_3", s_all, Fraction(1, Fraction(1, 5) + Fraction(1, 7) + Fraction(1, 11) + Fraction(1, g_min))),
        ("3_no5_no7", s_no3, Fraction(1, Fraction(1, 3) + Fraction(1, 11) + Fraction(1, 13) + Fraction(1, g_min))),
        ("3_7_no5", s_no37, Fraction(1, Fraction(1, 3) + Fraction(1, 7) + Fraction(1, 11) + Fraction(1, g_min))),
        ("3_5_ge13", s_no35, Fraction(1, Fraction(1, 3) + Fraction(1, 5) + Fraction(1, 13) + Fraction(1, g_min))),
        ("3_5_11", s_no3511, Fraction(1, Fraction(1, 3) + Fraction(1, 5) + Fraction(1, 11) + Fraction(1, g_min))),
    ]
    margins = {}
    for name, lhs, rhs in checks:
        margin = rhs - lhs
        need(lhs < rhs, f"mass_reduction({name}): lhs={float(lhs):.9f} >= rhs={float(rhs):.9f}")
        margins[name] = float(margin)
    return margins


def verify_cf_cascade(lhs_limit=Fraction(1, 1), r_len=138):
    d, a = 105, 71
    target = Fraction(d, a)
    forb = {3, 5, 7, 71}
    avail = [p for p in PRIMES if p not in forb]
    R = avail[:r_len]
    out = avail[r_len:]
    p_last = R[-1]
    p_next = out[0]
    D_R = list_prod(R)
    N_R = sum(D_R // p for p in R)
    sR = sum(Fraction(1, p) for p in R)
    need(sR == Fraction(N_R, D_R), "N_R / D_R exact rational mismatch")
    theta_num = a * N_R - d * D_R
    need(theta_num > 0, f"theta_num <= 0: {theta_num}")
    theta = Fraction(theta_num, D_R)
    slack0 = sR - target

    B_m = 20000
    C_in = 1600
    eps_Z = Fraction(1, 10**12)

    def simple_kmax(r_extra, slack_eff):
        for K in range(0, r_len - 1):
            lb = sum(Fraction(1, p) for p in R[r_len - (K + 1) :]) - sum(
                Fraction(1, p) for p in out[: K + 1 + r_extra]
            )
            if lb > slack_eff:
                return K
        raise VerificationViolation("simple_kmax exhausted")

    def simple_cmax(r_extra, slack_eff, C):
        num = slack_eff + Fraction(r_extra, p_next)
        den = Fraction(1, p_next) - Fraction(1, C)
        need(den > 0, "simple_cmax non-positive denominator")
        return int(num.numerator * den.denominator // (num.denominator * den.numerator))

    def simple_Bmax(slack_eff):
        g = Fraction(1, p_last) - slack_eff
        need(g > 0, "simple_Bmax non-positive gap")
        return int(g.denominator // g.numerator)

    # LEVEL 2
    K0 = simple_kmax(0, slack0 + eps_Z)
    B0 = simple_Bmax(slack0 + eps_Z)
    H0 = p_last ** K0
    T0 = H0 * (B0 ** K0)
    conv2 = find_convergent(theta, T0)
    need(conv2 is not None, "LEVEL 2 convergent not found")
    p2, q2, e2 = conv2
    rem2 = Fraction(1) - Fraction(T0) * e2 - Fraction(q2 * d * d * H0 * H0, D_R)
    need(rem2 > 0, "LEVEL 2 rem2 <= 0")
    Z2_exact = (q2 * 2 * a * T0 * rem2.denominator) // rem2.numerator + 1
    Z2_exp = len(str(Z2_exact))
    Z2 = 10 ** Z2_exp
    need(Fraction(2, Z2) < eps_Z, "LEVEL 2 2/Z2 >= eps_Z")
    lhs2 = Fraction(T0) * e2 + Fraction(q2 * 2 * a * T0, Z2) + Fraction(q2 * d * d * H0 * H0, D_R)
    need(lhs2 < lhs_limit, f"LEVEL 2 lhs2={float(lhs2):.8f} >= {float(lhs_limit):.8f}")

    # LEVEL 1a
    K1a = simple_kmax(1, slack0 + eps_Z)
    C1a = simple_cmax(1, slack0 + eps_Z, C_in)
    H1a = p_last ** K1a
    T1a = H1a * (C_in ** (K1a + 1 - C1a)) * (B_m ** C1a)
    conv1a = find_convergent(theta, T1a)
    need(conv1a is not None, "LEVEL 1a convergent not found")
    p1a, q1a, e1a = conv1a
    rem1a = Fraction(1) - Fraction(T1a) * e1a - Fraction(q1a * d * d * H1a * H1a, D_R)
    need(rem1a > 0, "LEVEL 1a rem1a <= 0")
    Z1a_exp = len(str((q1a * a * T1a * rem1a.denominator) // rem1a.numerator + 1))
    Z1a = 10 ** Z1a_exp
    lhs1a = Fraction(T1a) * e1a + Fraction(q1a * a * T1a, Z1a) + Fraction(q1a * d * d * H1a * H1a, D_R)
    need(lhs1a < lhs_limit, f"LEVEL 1a lhs1a={float(lhs1a):.8f} >= {float(lhs_limit):.8f}")

    # LEVEL 1b
    K1b = simple_kmax(0, slack0 + Fraction(1, B_m) + eps_Z)
    B1b = simple_Bmax(slack0 + Fraction(1, B_m) + eps_Z)
    H1b = p_last ** K1b
    T1b = H1b * (B1b ** K1b) * Z2
    conv1b = find_convergent(theta, T1b)
    need(conv1b is not None, "LEVEL 1b convergent not found")
    p1b, q1b, e1b = conv1b
    rem1b = Fraction(1) - Fraction(T1b) * e1b - Fraction(q1b * d * d * H1b * H1b, D_R)
    need(rem1b > 0, "LEVEL 1b rem1b <= 0")
    Z1b_exp = len(str((q1b * a * T1b * rem1b.denominator) // rem1b.numerator + 1))
    Z1b = 10 ** Z1b_exp
    lhs1b = Fraction(T1b) * e1b + Fraction(q1b * a * T1b, Z1b) + Fraction(q1b * d * d * H1b * H1b, D_R)
    need(lhs1b < lhs_limit, f"LEVEL 1b lhs1b={float(lhs1b):.8f} >= {float(lhs_limit):.8f}")

    # LEVEL 0a
    K0a = simple_kmax(2, slack0)
    C0a = simple_cmax(2, slack0, C_in)
    H0a = p_last ** K0a
    T0a = H0a * (C_in ** (K0a + 2 - C0a)) * (B_m ** C0a)
    conv0a = find_convergent(theta, T0a)
    need(conv0a is not None, "LEVEL 0a convergent not found")
    p0a, q0a, e0a = conv0a
    lhs0a = Fraction(T0a) * e0a + Fraction(q0a * d * d * H0a * H0a, D_R)
    need(lhs0a < lhs_limit, f"LEVEL 0a lhs0a={float(lhs0a):.8f} >= {float(lhs_limit):.8f}")

    # LEVEL 0b
    K0b = simple_kmax(1, slack0 + Fraction(1, B_m))
    C0b = simple_cmax(1, slack0 + Fraction(1, B_m), C_in)
    H0b = p_last ** K0b
    T0b = H0b * (C_in ** (K0b + 1 - C0b)) * (B_m ** C0b) * Z1a
    conv0b = find_convergent(theta, T0b)
    need(conv0b is not None, "LEVEL 0b convergent not found")
    p0b, q0b, e0b = conv0b
    lhs0b = Fraction(T0b) * e0b + Fraction(q0b * d * d * H0b * H0b, D_R)
    need(lhs0b < lhs_limit, f"LEVEL 0b lhs0b={float(lhs0b):.8f} >= {float(lhs_limit):.8f}")

    # LEVEL 0c
    K0c = simple_kmax(0, slack0 + Fraction(2, B_m))
    B0c = simple_Bmax(slack0 + Fraction(2, B_m))
    H0c = p_last ** K0c
    T0c = H0c * (B0c ** K0c) * Z2 * Z1b
    conv0c = find_convergent(theta, T0c)
    need(conv0c is not None, "LEVEL 0c convergent not found")
    p0c, q0c, e0c = conv0c
    lhs0c = Fraction(T0c) * e0c + Fraction(q0c * d * d * H0c * H0c, D_R)
    need(lhs0c < lhs_limit, f"LEVEL 0c lhs0c={float(lhs0c):.8f} >= {float(lhs_limit):.8f}")

    # Cross-check exact Lean convergent parameters embedded in FourOddSide.lean
    expected_p2 = 6247370062362409411928
    expected_q2 = 450691221831886794144457
    need(p2 == expected_p2 and q2 == expected_q2, f"LEVEL 2 (p2,q2) mismatch vs FourOddSide.lean")
    need(Z2_exp == 50 and Z1a_exp == 148 and Z1b_exp == 163,
         f"Z exponents mismatch: got ({Z2_exp}, {Z1a_exp}, {Z1b_exp})")

    return {
        "p_last": p_last,
        "p_next": p_next,
        "K0": K0, "B0": B0, "Z2_exp": Z2_exp, "lhs2": float(lhs2),
        "K1a": K1a, "C1a": C1a, "Z1a_exp": Z1a_exp, "lhs1a": float(lhs1a),
        "K1b": K1b, "B1b": B1b, "Z1b_exp": Z1b_exp, "lhs1b": float(lhs1b),
        "K0a": K0a, "C0a": C0a, "lhs0a": float(lhs0a),
        "K0b": K0b, "C0b": C0b, "lhs0b": float(lhs0b),
        "K0c": K0c, "B0c": B0c, "lhs0c": float(lhs0c),
    }


def verify_product_corollaries(min_prod_q=3 * 10**335, min_prod_p=4 * 10**335, min_prod_u=10**671):
    first141 = PRIMES[:141]
    prod141 = list_prod(first141)
    need(prod141 >= 307 * 10**333, f"prod(first141) < 307*10^333")
    need(prod141 >= min_prod_q, f"prod(first141) < min_prod_q")
    recip4 = sum(Fraction(1, p) for p in [3, 5, 7, 11])
    need(recip4 == Fraction(886, 1155), f"recipSum({{3,5,7,11}}) != 886/1155")
    # 1155 * (307 * 10^333) >= 886 * min_prod_p
    need(1155 * (307 * 10**333) >= 886 * min_prod_p, f"P product bound fails exact integer check")
    need(min_prod_p * min_prod_q >= min_prod_u, f"P*Q product bound < min_prod_u")
    return {
        "first141_max_prime": first141[-1],
        "log10_prod_first141": round(math.log10(prod141), 4),
    }


def verify_two_tail_and_bridge(expected_first59_b1_mod4=3):
    first59 = PRIMES[:59]
    need(len(first59) == 59 and first59[-1] == 277 and 2 in first59, "first59Primes malformed")
    b1 = sum(1 for p in first59 if p % 4 == 1)
    need(b1 == 27, f"first59 b1={b1} != 27")
    need(b1 % 4 == expected_first59_b1_mod4,
         f"first59 b1 % 4 = {b1 % 4} != {expected_first59_b1_mod4}")

    # Direct exact check of twoTail_norm_character on generated square instances z^2 = k*u*v + d*(u+v)
    tested_quad = 0
    for d in [2, 6, 10, 14, 30, 42]:
        for k in [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23]:
            if math.gcd(d, k) != 1:
                continue
            for u in [3, 5, 7, 11, 13, 17, 19]:
                if math.gcd(u, d) != 1:
                    continue
                L = d + k * u
                for v in range(3, 120, 2):
                    val = k * u * v + d * (u + v)
                    z = math.isqrt(val)
                    if z * z == val:
                        tested_quad += 1
                        j = jacobi_symbol(d, k)
                        if k % 4 == 3:
                            need(j == 1, f"twoTail_norm_character failed for k=3 mod 4: d={d},k={k},u={u},v={v}")
                        else:
                            need(j == chi4(L),
                                 f"twoTail_norm_character failed for k=1 mod 4: d={d},k={k},u={u},v={v}")
    need(tested_quad >= 50, f"too few quadratic-reciprocity test instances: {tested_quad}")

    # Upstream 59-prime bridge constants (P35, P36, first59Primes)
    p35 = PRIMES[:35]
    p36 = PRIMES[:36]
    w35 = ceil_weight_sum(10**6, p35)
    need(p35[-1] == 149 and w35 <= 1886528, f"P35 ceilWeightSum={w35} > 1886528")
    prod36 = list_prod(p36)
    need(p36[-1] == 151 and prod36 >= 2 * 10**56, "prod(P36) < 2*10^56")
    prod59 = list_prod(first59)
    need(prod59 >= 877 * 10**110, "prod(first59) < 877*10^110")
    need(w35 * (4 * 10**112) <= 10**6 * prod59, "59-prime bridge cross-multiply fails")
    return {
        "first59_max_prime": first59[-1],
        "first59_b1": b1,
        "first59_b1_mod4": b1 % 4,
        "quad_reciprocity_instances_checked": tested_quad,
        "p35_ceil_weight_1e6": w35,
    }


def verify_witnesses(expected_half=Fraction(1, 2)):
    w1 = sum(Fraction(1, p) for p in [1, 5]) * sum(Fraction(1, q) for q in [2, 3])
    need(w1 == Fraction(1, 1), f"coprime witness 1 failed: {w1}")
    w2 = sum(Fraction(1, p) for p in [1, 41]) * sum(Fraction(1, q) for q in [2, 3, 7])
    need(w2 == Fraction(1, 1), f"coprime witness 2 failed: {w2}")
    w3 = (
        sum(Fraction(1, p) for p in [2, 5, 13, 37691, 627920955477149])
        * sum(Fraction(1, q) for q in [3, 7, 11, 23, 43, 103, 101585879582567])
    )
    need(w3 == expected_half, f"prime ratio-1/2 witness failed: {w3} != {expected_half}")
    return True


def run_all():
    m = verify_mass_reductions()
    cf = verify_cf_cascade()
    pc = verify_product_corollaries()
    tt = verify_two_tail_and_bridge()
    verify_witnesses()
    return {
        "FOUR_ODD_TOTAL_PRIMES_MIN": 145,
        "FOUR_ODD_Q_PRIMES_MIN": 141,
        "FOUR_ODD_R_SIZE": 138,
        "FOUR_ODD_R_MAX_PRIME": cf["p_last"],
        "FOUR_ODD_NEXT_PRIME": cf["p_next"],
        "FOUR_ODD_FIRST141_MAX_PRIME": pc["first141_max_prime"],
        "FOUR_ODD_Z2_EXP": cf["Z2_exp"],
        "FOUR_ODD_Z1A_EXP": cf["Z1a_exp"],
        "FOUR_ODD_Z1B_EXP": cf["Z1b_exp"],
        "FOUR_ODD_PROD_Q_EXP": 335,
        "FOUR_ODD_PROD_P_EXP": 335,
        "FOUR_ODD_PROD_UNION_EXP": 671,
        "FIRST59_MAX_PRIME": tt["first59_max_prime"],
        "FIRST59_B1_COUNT": tt["first59_b1"],
        "FIRST59_B1_MOD4": tt["first59_b1_mod4"],
        "P35_CEIL_WEIGHT_1E6": tt["p35_ceil_weight_1e6"],
        "QUAD_RECIPROCITY_TEST_INSTANCES": tt["quad_reciprocity_instances_checked"],
    }, m, cf, pc, tt


def run_self_test():
    planted_cases = [
        ("mass_reduction_overshoot_q_cap", lambda: verify_mass_reductions(q_cap=500)),
        ("cf_cascade_tightened_limit", lambda: verify_cf_cascade(lhs_limit=Fraction(1, 100))),
        ("product_corollary_overshoot", lambda: verify_product_corollaries(min_prod_u=10**680)),
        ("first59_wrong_mod4_residue", lambda: verify_two_tail_and_bridge(expected_first59_b1_mod4=2)),
        ("witness_wrong_target_ratio", lambda: verify_witnesses(expected_half=Fraction(1, 3))),
    ]
    violated = 0
    for name, fn in planted_cases:
        try:
            fn()
        except VerificationViolation as exc:
            print(f"VIOLATION: plant={name} rejected as expected ({exc})")
            violated += 1
        else:
            print(f"ERROR: planted failure {name} unexpectedly passed!")
            raise SystemExit(1)

    if violated != len(planted_cases):
        raise SystemExit(1)

    # Restored positive controls on the exact same functions
    verify_mass_reductions()
    verify_cf_cascade()
    verify_product_corollaries()
    verify_two_tail_and_bridge()
    verify_witnesses()
    print(f"CONTROL_OK: all {len(planted_cases)} restored controls pass")
    if "--expect-exit-10" in sys.argv:
        raise SystemExit(VIOLATION_EXIT)


def main():
    if "--self-test" in sys.argv:
        run_self_test()
        return

    if "--planted-fail" in sys.argv:
        try:
            verify_cf_cascade(lhs_limit=Fraction(1, 100))
        except VerificationViolation as exc:
            print(f"VIOLATION: planted_fail ({exc})")
            raise SystemExit(VIOLATION_EXIT)
        raise SystemExit(1)

    try:
        consts, m, cf, pc, tt = run_all()
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        raise SystemExit(VIOLATION_EXIT)

    print("E307_MASS_REDUCTIONS:", ", ".join(f"{k}=+{v:.6f}" for k, v in m.items()))
    print(
        f"E307_CF_CASCADE: R138 max={cf['p_last']} next={cf['p_next']} "
        f"LHS2={cf['lhs2']:.6f} LHS1a={cf['lhs1a']:.6f} LHS1b={cf['lhs1b']:.6f} "
        f"LHS0a={cf['lhs0a']:.6f} LHS0b={cf['lhs0b']:.6f} LHS0c={cf['lhs0c']:.6f} (all < 1.000000)"
    )
    print(
        f"E307_PRODUCTS: first141_max={pc['first141_max_prime']} "
        f"log10_prod141={pc['log10_prod_first141']:.4f} >= 335.4771 "
        f"(prod_Q>=3e335, prod_P>=4e335, prod_U>=1e671)"
    )
    print(
        f"E307_TWOTAIL_BRIDGE: first59_max={tt['first59_max_prime']} b1={tt['first59_b1']} "
        f"b1_mod4={tt['first59_b1_mod4']} quad_checked={tt['quad_reciprocity_instances_checked']} "
        f"p35_w={tt['p35_ceil_weight_1e6']}"
    )
    print("E307_WITNESSES: coprime_1_5=1 coprime_1_41=1 primes_half=1/2")
    print("RESULT: PASS")

    if "--write-constants" in sys.argv:
        idx = sys.argv.index("--write-constants")
        out_path = sys.argv[idx + 1]
        script_abs = os.path.abspath(__file__)
        with open(script_abs, "rb") as fh:
            digest = hashlib.sha256(fh.read()).hexdigest()
        payload = {
            "script": os.path.basename(script_abs),
            "script_sha256": digest,
            "source": os.path.basename(script_abs),
            "constants": consts,
        }
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=1, sort_keys=True)
            fh.write("\n")


if __name__ == "__main__":
    main()
