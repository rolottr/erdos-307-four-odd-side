# Continuation Prompt — Erdős Problem #307 (Pure-Kernel Lean 4 Frontier)

Copy-paste everything below the horizontal rule into a fresh research session to continue from the verified pure-kernel Lean 4 frontier in `rolottr/erdos-307-four-odd-side` (`v0.1.1`, with the `v0.2.0` addendum of 2026-12-24 marked *Update 2026-12-24*).

---

## Problem Statement (Exact Upstream)

**Erdős Problem #307** (asked by Barbeau, 1976; equivalent to proper two-cycles $n'' = n$ of the arithmetic derivative, Ufnarovski–Åhlander 2003 Conjecture 4):

> Do there exist two finite sets of primes $P, Q$ such that
> $$1 = \left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right)\text{?}$$

Upstream formal declaration (`google-deepmind/formal-conjectures`, commit `c92e9b90b5f9d2f433d49516ab938480f6260764`, `FormalConjectures/ErdosProblems/307.lean`, blob `2a3c049f3f56a92b2092ac325fcceeb0fd226623`, SHA-256 `226b9308d37e2c12bcdf89e306aeb0ede3a3ef3b201d70afdb9bc9d419a0fabf`, 4,899 bytes):
```lean
theorem erdos_307 : ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)
```

The full Erdős Problem #307 existence question remains **open**.

## What Is Already Proved & Kernel-Verified (Do Not Re-Prove)

In `rolottr/erdos-307-four-odd-side` `v0.1.1` (Lean/Mathlib `v4.37.0`, Lean module system, **0 `sorry` in `Solution.lean` and all proof modules, 0 `admit`, 0 `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only**, verified with `lake build`, `leanchecker`, out-of-band axiom audit, and on the 8 compared theorems' export, Palomar `comparator`, `con-ron --verified`, and local `nanoda_bin`):

1. **Four-Prime Odd Side Barrier (`Erdos307.erdos307_four_odd_side_ge_145` & `_symm`, `Erdos307/FourOddSide.lean` + `Solution.lean`):**
   If $(P, Q)$ is any prime solution with $|P| = 4$ and $2 \notin P$ (symmetrically $|Q| = 4$, $2 \notin Q$), then unconditionally:
   - the union satisfies $|P \cup Q| \ge 145$ and $\prod_{r \in P \cup Q} r \ge 10^{671}$,
   - the side opposite the four odd primes has at least $141$ elements and product at least $3 \cdot 10^{335}$,
   - while the four-prime side has product at least $4 \cdot 10^{335}$.
   *Method:* Pure-kernel 3-level continued-fraction Diophantine cascade against the 138-prime reference set $R_{138}$ (first 138 primes avoiding $\{3, 5, 7, 71\}$, $\max = 821$, next $= 823$) after closing all non-$\{3, 5, 7\}$ triples via 5 exact reciprocal-mass inequalities.
   *Frontier status (2026-12-23):* Strictly improves Bonfioli v1.78.4's sorry-free Lean 4 theorem (`giant_b` in `lean/Erdos307/Giant.lean`, `132 -> 145`) and Phillips C116 refereed (`142 -> 145`, non-Lean), unconditionally kernel-certifies Phillips' uncertified conditional `145` in pure-kernel Lean 4, and exceeds Ye & Tao's general 4-prime Lean 4 theorem (`four_force_68`) by $+77$ primes in the odd 4-prime regime.

2. **Unified Two-Tail + Global Mod-4 Core Exclusion (`Erdos307/TwoTail.lean`, `Erdos307/Basic.lean`, `Solution.lean`):**
   - `erdos307_mod4_law` (crediting Bonfioli `prop:onemodfour` / `OneModFour.lean` and Phillips C57): if $2 \in P \cup Q$, then $|\{p \in P \cup Q : p \equiv 1 \pmod 4\}| \equiv 2 \pmod 4$.
   - `twoTail_norm_character` (self-contained port of Yicheng Qiao's `norm_character` at commit `658eb1e6`, which already covers both $k \equiv 3 \pmod 4$ and $k \equiv 1 \pmod 4$) & `erdos307_twoTail_mod4_exclusion`: combines the global mod-4 law with `twoTail_norm_character` into a unified core exclusion across both odd residue classes modulo 4.
   - `erdos307_twoTail_b1_mod4_ne_three`: 7-line height-independent exclusion of every core $S \ni 2$ with $b_1(S) \equiv 3 \pmod 4$.
   - `erdos307_first59_twoTail_impossible`: 3-line pure-kernel exclusion of `first59Primes` ($\{p \le 277\}$) with zero big-integer Jacobi arithmetic.

3. **Upstream Barrier Reproduction & Non-Vacuity Witnesses (`Erdos307/Main.lean`, `Erdos307/Witnesses.lean`):**
   - `erdos307_barrier_59`: exact signature match to upstream `Erdos307.erdos_307.barrier` (`59 ≤ #(P ∪ Q) ∧ (4 * 10 ^ 112 : ℚ) ≤ (∏ p ∈ P, (p : ℚ)) ^ 2`, originally due to Bonfioli).
   - Non-vacuity witnesses (`{1,5}/{2,3}`, `{1,41}/{2,3,7}`, Phillips' ratio-$1/2$ prime pair, plus positive/negative `checkCovers` controls).

4. **All-Odd Barriers for Odd-Cardinality Sides of at Most 3, 5, 7 Primes (*Update 2026-12-24*, `v0.2.0`; `Erdos307/OddSides.lean` with `Erdos307/OddSides{Data,Lemmas,TablesR3,TablesR57}.lean`):**
   If one side $P$ of a prime solution has **odd** cardinality at most 3, 5, or 7 and $2 \notin P$, then $2 \notin P \cup Q$ and $|P \cup Q| \ge 5763$, $1802$, or $1437$ (the other side has at least $5760$, $1797$, or $1430$ elements) — `erdos307_odd_side_forces_all_odd`, `erdos307_odd_side_le_{three,five,seven}_ge_{5763,1802,1437}`, and the `_symm` counterparts. These are pure mass bounds (Bonfioli's `prop:sectorbarrier` method restricted to sides avoiding 2; the parity law is re-proved independently) with kernel-checked odd-prime prefix data up to 56827; zero `sorry`, zero `native_decide`. The method gives nothing for odd sides of 9 or more primes or for sides containing 2.

## *Update 2026-12-24 (`v0.3.0`)*: uniform all-odd theorem for every odd side cardinality

5. **Uniform All-Odd Theorem (`Erdos307.erdos307_all_odd_smaller_side_ge_11`, `erdos307_odd_side_uniform`, `erdos307_odd_side_nine`, and four companions; `Erdos307/AllOddUniform*.lean`):**
   In an all-odd solution (`2 ∉ P ∪ Q`) both sides have odd cardinality, `|P ∪ Q| ≥ 1412`, and the **side with the smaller product has at least 11 prime factors** (Kovič 2012, Proposition 17: at least nine). For every odd `k`, a side of `k` primes avoiding `2` forces `2 ∉ Q`, `Odd |Q|`, `|P ∪ Q| ≥ 1412`, and `1412 − k ≤ |other side|` whenever it is the smaller-number side; a nine-prime side avoiding `2` is always the larger-number side (`1403 ≤ |Q|`).
   *Method:* the cofactor-sum identity `csum P = dprod Q`, the pure-mass floor `1412` (`S_odd(1411) < 2`), Kovič's threshold (`M_8 < 1`), and the new counting step: a 9-prime 2-free side of mass `> 1` has all primes `≤ 957` (`1 − M_8 = 116453/111546435`), so `dprod Q = csum P ≤ 9·957^8 < 3^1403 ≤ dprod Q`. Kernel-checked data: the first 1411 odd primes (`listDN` constants of 5037 digits). `lake comparator` accepted on the 22-theorem tree; zero `sorry`, zero `native_decide`. Checked mechanically and by second-kernel replay (`con-ron` on the full-environment export; `con-ron` and `nanoda` on the declaration-closure export), and reviewed by two independent Gemini sessions on 2026-12-25 (no mathematical or kernel objection; documentation and metadata corrections applied).
   *Open after this:* the case of a smaller-number side with exactly 11 primes (ten odd primes already have mass `> 1`, so the eleventh prime is unbounded); it is the two-cycle equation with one free prime.


## Current Live External Frontier (As of 2026-12-23 — Do NOT Duplicate)

*Update 2026-12-24 (`v0.2.0` recheck, `docs/prior_work_2026-12-24.md`):* Bonfioli released `v1.78.5` (Zenodo `25582218`; `prop:wangtwo`: two-member side $\ge 1418$, `prop:threeplus`: three-prime member $\ge 211$, `prop:l61n173`, all computer-assisted; Lean `OddSector.lean` = parity law, `SectorBarrier.lean` = two-prime side barrier $\ge 69$); `EuclidProofs/euclid-erdos-307` formalises the parity law and a $\ge 9$ bound for 2-avoiding sides with reciprocal sum above 1 (Kovič 2012, Proposition 17); `v0.1.1` of this repository is registered at Palomar as `PALOMAR-2026-12-24-000117`, whose version 2 is the registered 15-theorem `v0.2.0` tree. The problem remains open.

- **General cardinality:** $|P \cup Q| \ge 61$ in pure-kernel Lean 4 — Yicheng Qiao (`YichengQiao/erdos307-lean`, commit `658eb1e6`, 2026-12-02); also Bonfioli (`ElVec1o/erdos307`, v1.78.4, Zenodo `25340481`).
- **Largest prime & product bounds:** $\max(P \cup Q) \ge 617$ (external search + 120 terminal supports checked in Lean 4), $\min(\prod P, \prod Q) > 9.35 \cdot 10^{62}$, $\prod(P \cup Q) > 10^{126}$, $k = 61$ smaller side in $\{15, 17..30\}$, 3-prime side $\ge 211$ (Lean 4) / $213$ (external), upper bound $O_\varepsilon(X^{8/9+\varepsilon})$ on ordered solutions with $A, B \le X$ — Zi Ye & Weiqi Tao (`yeezy888/erdos307-lean`, v1.0.0, Zenodo `25437792`, 2026-12-20).
- **Even 4-prime side (overall 4-prime side):** $|P \cup Q| \ge 68$ — Semih Sancar (`SemihSancarLabs/erdos307-four-primes`, 2026-12-20, working note; cites Bonfioli's Lean 4 `giant_b` `132` for odd 4-prime) and Ye & Tao (`four_force_68`, Lean 4).
- **All-odd case ($2 \notin P \cup Q$):** $|P \cup Q| \ge 1414$ (Lean 4) — D. Phillips (`duggiephresh/erdos-307`, Zenodo `25167882`, C56).
- **Coprime variant ($1 \notin P \cup Q$):** Solved ($|Q| = 5, |P| = 968$, Palomar `PALOMAR-2026-11-26-000045`, Phillips).

## Dead Ends & Superseded Routes (Do Not Waste Time Here)

1. **General `|P ∪ Q| ≥ 60`, `|P| ≠ 6` at `|P ∪ Q| = 61`, and `max ≥ 379`:** Already overtaken by Qiao (`61`) and Ye–Tao (`617`, `10^126`, `{15, 17..30}`).
2. **Pushing `FourOddSide` past 145 via the same $R_{138}$ CF cascade:** At $|Q| = 141$ (`|P ∪ Q| = 145`), the slack of $R_{138}$ plus 3 extra primes exceeds $1/823$ and the continued-fraction denominator grows past $D_R$ for level 0c unless a deeper reference set / prime-splitting sieve is used.
3. **Naive brute-force max-prime certificates inside the Lean kernel:** Uncompressed branch-and-bound certificates blow up quickly past `379`; pushing a pure-kernel certificate past `617` requires either a much tighter GF(2) Legendre-rank + mod-4 certificate format or compressed branch-and-bound witness tables.

## High-Value Concrete Next Steps (Genuinely Beyond the 2026-12-23 Frontier)

1. **Push 4-Prime Even Side past `68` (to `70` or `72`) in Pure-Kernel Lean 4:**
   Sancar (`68`) and Ye–Tao (`four_force_68`) both stop at `68` for even 4-prime sides ($2 \in P$, $|P| = 4$). The 8 remaining $(p, r)$ pairs at $|P \cup Q| = 68$ (listed in Sancar's `table66.py`) are finite and tightly constrained by the parity law ($|Q|$ even), mod-4 law, and the 3-level CF cascade already engineered in `Erdos307/FourOddSide.lean`. Closing those 8 pairs in pure-kernel Lean 4 would raise the *unconditional* 4-prime side barrier from `68` to **`70`** (improving both Sancar and Ye–Tao).
2. **5-Prime Odd Side Barrier (`|P| = 5, 2 ∉ P`) in Pure-Kernel Lean 4:**
   For 5 odd primes on one side, $\sum_{p \in P} 1/p \le 1/3 + 1/5 + 1/7 + 1/11 + 1/13 = 12673/15015 < 0.844023$, forcing $\sum_{q \in Q} 1/q > 15015/12673 \approx 1.18480$ (and $2 \in Q$ unless $|P \cup Q| \ge 1414$). Apply our exact `Erdos307/FourOddSide.lean` `cf_kill` + `Erdos307/PrimeBounds.lean` machinery to obtain a new pure-kernel Lean 4 barrier for 5-prime odd sides.
   *Update 2026-12-24 (`v0.2.0`):* the all-odd case is now settled by mass: `erdos307_odd_side_le_five_ge_1802` proves $2 \notin Q$ and $|P \cup Q| \ge 1802$ for every 5-prime side avoiding 2. What remains open is a Diophantine (continued-fraction) refinement of that case.
3. **Pure-Kernel Certification of `max(P ∪ Q) ≥ 617` (or `≥ 631`):**
   Ye–Tao's `max ≥ 617` relies on an unverified external C search (`Leaves613.lean` checks only the 120 terminal supports in Lean). Designing a compact pure-kernel branch-and-bound + GF(2) Legendre certificate checker in Lean 4 that verifies the full search tree (or pushes the search to `631`+) would close the gap between external C searches and pure-kernel Lean 4.
4. **Close $k = 61$ Remaining Side Sizes (`15, 17..30`) or Push Global Cardinality to `62`:**
   Use `erdos307_twoTail_mod4_exclusion` (both $k \equiv 3$ and $k \equiv 1 \pmod 4$) to prune 59-prime cores for the `k = 61` two-tail problem, and check whether combining it with Ye–Tao's height bound ($AB < 10^{259}$) rules out $k = 61$ completely (`|P ∪ Q| ≥ 62`).

## Verification Rails

- Run a fresh live prior-work check (`erdosproblems.com/307`, `erdosproblems.ai/problems/307`, `erdosproblemaday.com/problem/307`, `ElVec1o/erdos307`, `yeezy888/erdos307-lean`, `duggiephresh/erdos-307`, `SemihSancarLabs/erdos307-four-primes`, `YichengQiao/erdos307-lean`) before starting any new campaign.
- Verify any new Lean 4 extension with `bash verify.sh` (zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, `leanchecker` replay, and second-kernel checks `con-ron` + `nanoda`).
