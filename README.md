# Erdős Problem #307: Pure-Kernel Lean 4 Four-Prime Odd Side Barrier (`|P ∪ Q| ≥ 145`, `∏ ≥ 10^671`), Two-Tail Mod-4 Exclusion, and All-Odd Barriers for Odd Sides of at Most 3, 5, 7 Primes

**Status:** Verified partial results for an open problem (`v0.2.0`, 2026-12-24 — adds the seven odd-side all-odd barrier theorems of Section 4 on top of `v0.1.1`; the eight `v0.1.1` compared theorems, their proofs, and the six `v0.1.1` proof modules are unchanged, and `Challenge.lean` differs from `v0.1.1` only by the seven added statements and doc comments). **Erdős Problem #307 remains open** and is not settled here.

- **Lean / Mathlib:** `v4.37.0` (Lean module system, `Challenge.lean` / `Solution.lean` / `comparator.json`; 13 local Lean modules)
- **Proof integrity:** zero `sorry` in `Solution.lean` and every proof module (`Challenge.lean` contains only the 15 deliberate statement holes), zero `admit`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only
- **Kernel & review checks:** `lake build` (0 warnings), `leanchecker` replay, and out-of-band axiom audit (`scripts/lean_gate.py`) covering all 15 compared theorems and all 15 auxiliary controls (7 in `Erdos307/Witnesses.lean`, 8 in `Erdos307/OddSides.lean`); Palomar `comparator` (`lake comparator`: judgement `accepted`) and independent second-kernel replay (`con-ron --verified`, `con-ron --verified --compare`, `nanoda_bin`) on the export of the full 15-theorem tree; exact-arithmetic cross-checks (`checks/verify_307.py`, `checks/verify_odd_sides.py`); plus independent cross-family proof-blind statement check (`MATCH / NON-VACUOUS`) and blind adversarial review (`NO OBJECTION` on the mathematics, Lean 4 and second-kernel soundness) of the 15-theorem tree (see [Port & Verification Notes](#port-and-verification-notes))

---

## Problem Statement (Exact Upstream)

**Erdős Problem #307** (posed by E. J. Barbeau, 1976; equivalent to proper two-cycles $n'' = n$ of the arithmetic derivative, Ufnarovski–Åhlander 2003 Conjecture 4) asks:

> Do there exist two finite sets of primes $P, Q$ such that
> $$1 = \left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right)\text{?}$$

This repository targets the exact equation from `google-deepmind/formal-conjectures`, [`FormalConjectures/ErdosProblems/307.lean`](https://github.com/google-deepmind/formal-conjectures/blob/c92e9b90b5f9d2f433d49516ab938480f6260764/FormalConjectures/ErdosProblems/307.lean) (pinned at commit `c92e9b90b5f9d2f433d49516ab938480f6260764`, file last modified `2f4e7be560d25fe5f4abb11bed52a7e7dc0776ab`, git blob `2a3c049f3f56a92b2092ac325fcceeb0fd226623`, exact SHA-256 `226b9308d37e2c12bcdf89e306aeb0ede3a3ef3b201d70afdb9bc9d419a0fabf`, 4,899 bytes; verbatim reference copy in `upstream/FormalConjectures-ErdosProblems-307.lean.txt`, verified by `scripts/check_statements.py`):

```lean
theorem erdos_307 : ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)
```

---

## Main Theorems Proved in Lean 4 (`Challenge.lean` / `Solution.lean`)

All fifteen compared theorems are stated in [`Challenge.lean`](Challenge.lean) (importing only `Mathlib`), proved in [`Solution.lean`](Solution.lean) via backing theorems in `Erdos307/`, and listed in [`comparator.json`](comparator.json). Sections 1–3 present the eight theorems of `v0.1.1` (unchanged); Section 4 presents the seven theorems added in `v0.2.0`.

### 1. Four-Prime Odd Side Barrier (`|P ∪ Q| ≥ 145`, `∏ ≥ 10^671`)

If $(P, Q)$ is any prime solution of Erdős #307 where one side consists of four odd primes ($|P| = 4$ and $2 \notin P$, or symmetrically $|Q| = 4$ and $2 \notin Q$), then unconditionally:

- the union satisfies $|P \cup Q| \ge 145$ and $\prod_{r \in P \cup Q} r \ge 10^{671}$,
- the side opposite the four odd primes has at least $141$ elements and product at least $3 \cdot 10^{335}$,
- while the four-prime side has product at least $4 \cdot 10^{335}$.

```lean
theorem erdos307_four_odd_side_ge_145 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h4 : P.card = 4) (h2notP : 2 ∉ P)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    145 ≤ (P ∪ Q).card ∧ 141 ≤ Q.card ∧
    (3 * 10 ^ 335 : ℕ) ≤ ∏ q ∈ Q, q ∧
    (4 * 10 ^ 335 : ℕ) ≤ ∏ p ∈ P, p ∧
    (10 ^ 671 : ℕ) ≤ ∏ r ∈ P ∪ Q, r
```
(and symmetric `erdos307_four_odd_side_ge_145_symm` for `Q.card = 4`, `2 ∉ Q`).

**Proof method (`Erdos307/FourOddSide.lean`, `Erdos307/PrimeBounds.lean`):**
1. Five exact reciprocal-mass inequalities rule out every 4-odd-prime set $P$ not containing $\{3, 5, 7\}$, forcing $P = \{3, 5, 7, p_4\}$ with $p_4 \ge 11$ and $2 \in Q$ (since if $2 \notin Q$ then all primes are odd and mass bounds already force $|Q| > 140$).
2. The remaining case $P = \{3, 5, 7, p_4\}$ is closed for all $|Q| \le 140$ via a pure-kernel 3-level continued-fraction Diophantine cascade (`cf_kill`) against the 138-prime reference set $R_{138}$ (the first 138 primes avoiding $\{3, 5, 7, 71\}$, $\max R_{138} = 821$, next prime $823$), eliminating $p_4 \in \{11, 13, \dots\}$ and all candidate gaps in exact integer arithmetic inside the Lean kernel.
3. Once $|Q| \ge 141$, disjointness of $P$ and $Q$ (proved in `Erdos307/Basic.lean`) yields $|P \cup Q| = 4 + |Q| \ge 145$, and exact product lower bounds on the first 141 primes (plus the identity $\sum_{p \in P} 1/p \cdot \sum_{q \in Q} 1/q = 1$) yield $\prod Q \ge 3 \cdot 10^{335}$, $\prod P \ge 4 \cdot 10^{335}$, and $\prod(P \cup Q) \ge 10^{671}$.

### 2. Unified Two-Tail + Global Mod-4 Core Exclusion

```lean
theorem erdos307_mod4_law {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (h2 : 2 ∈ P ∪ Q) :
    ((P ∪ Q).filter (fun p => p % 4 = 1)).card % 4 = 2

theorem twoTail_norm_character {d k u v z : ℕ}
    (hd : Even d) (hk : Odd k) (hu : Odd u)
    (hdk : d.Coprime k) (hud : u.Coprime d)
    (hz : z ^ 2 = k * u * v + d * (u + v)) :
    (k % 4 = 3 → jacobiSym (d : ℤ) k = 1) ∧
    (k % 4 = 1 → jacobiSym (d : ℤ) k = ZMod.χ₄ (d + k * u : ℕ))

theorem erdos307_twoTail_mod4_exclusion {P Q S : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hU : P ∪ Q = (S ∪ {u}) ∪ {v}) (h2 : 2 ∈ S)
    (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v) :
    let d := dprod S
    let k := csum S + 2 * d
    let b1 := (S.filter (fun p => p % 4 = 1)).card
    (k % 4 = 3 → jacobiSym (d : ℤ) k = 1) ∧
    (k % 4 = 1 → (b1 % 4 = 0 → jacobiSym (d : ℤ) k = -1) ∧
                 (b1 % 4 = 2 → jacobiSym (d : ℤ) k = 1) ∧
                 (b1 % 2 = 1 → False))

theorem erdos307_twoTail_b1_mod4_ne_three {P Q S : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hU : P ∪ Q = (S ∪ {u}) ∪ {v}) (h2 : 2 ∈ S)
    (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v)
    (hb3 : (S.filter (fun p => p % 4 = 1)).card % 4 = 3) : False

theorem erdos307_first59_twoTail_impossible {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hU : P ∪ Q = (first59Primes.toFinset ∪ {u}) ∪ {v})
    (hu : u ∉ first59Primes.toFinset) (hv : v ∉ first59Primes.toFinset) (hne : u ≠ v) : False
```

- `erdos307_mod4_law` independently proves the global mod-4 congruence law previously established by V. Bonfioli (`OneModFour.lean`) and D. Phillips (C57).
- `twoTail_norm_character` is a self-contained Lean 4 port of Yicheng Qiao's `norm_character` (commit `658eb1e6`, which already covers both $k \equiv 3 \pmod 4$ and $k \equiv 1 \pmod 4$).
- `erdos307_twoTail_mod4_exclusion` combines the two into a unified core obstruction across both residue classes of $k \bmod 4$.
- `erdos307_twoTail_b1_mod4_ne_three` gives a 7-line height-independent exclusion of every core $S \ni 2$ with $b_1(S) \equiv 3 \pmod 4$ (for arbitrary additional primes $u, v \notin S$), yielding `erdos307_first59_twoTail_impossible` in 3 lines without big-integer Jacobi evaluation.

### 3. Upstream Barrier Reproduction & Non-Vacuity Witnesses

- `erdos307_barrier_59` reproduces the exact signature of upstream `Erdos307.erdos_307.barrier` (`59 ≤ #(P ∪ Q) ∧ (4 * 10 ^ 112 : ℚ) ≤ (∏ p ∈ P, (p : ℚ)) ^ 2`, originally due to V. Bonfioli).
- `Erdos307/Witnesses.lean` provides the 7 auxiliary `v0.1.1` control theorems checked by Lean, `leanchecker`, and `scripts/lean_gate.py` (outside `comparator.json`; none is a solution of the open prime reciprocal-product equation; the 8 auxiliary `v0.2.0` controls are listed in Section 4): two coprime controls allowing `1` (`{1,5}/{2,3}` and `{1,41}/{2,3,7}`), Phillips' ratio-$1/2$ disjoint prime pair (`RHS = 1/2`), an auxiliary local four-prime condition control (`witness_four_odd_hypotheses`: `P = {3, 5, 7, 11}` satisfies `(∀ p ∈ P, p.Prime) ∧ P.card = 4 ∧ 2 ∉ P`), an auxiliary local two-tail core condition control (`witness_twoTail_core_hypotheses`: `S = {2, 5, 13, 17}` satisfies `(∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ (S.filter (· % 4 = 1)).card % 4 = 3`), and positive/negative `checkCovers` controls.

### 4. All-Odd Barriers for Odd `k`-Prime Sides (`k ≤ 7`) — added in `v0.2.0`

Seven new compared theorems and eight new auxiliary controls in `Erdos307/OddSides.lean`, backed by `Erdos307/OddSidesLemmas.lean`, `Erdos307/OddSidesTablesR3.lean`, `Erdos307/OddSidesTablesR57.lean`, and the generated `Erdos307/OddSidesData.lean` (so that `comparator.json` lists 15 compared theorems and `verify.sh` builds 13 modules: the 8 of `v0.1.1` plus these 5). Details: [`docs/odd_sides_2026-12-24.md`](docs/odd_sides_2026-12-24.md).

If `1 = recipSum P · recipSum Q` and the side `P` has **odd** cardinality `k` with `2 ∉ P`, then

- **Parity law** `erdos307_odd_side_forces_all_odd`: `2 ∉ P ∪ Q` (the solution is all-odd);
- **Barriers** (and the three symmetric statements with the roles of `P`, `Q` exchanged):

| hypotheses on `P` | theorem | `|P ∪ Q| ≥` | `|Q| ≥` |
|---|---|---|---|
| `Odd P.card`, `P.card ≤ 3`, `2 ∉ P` | `erdos307_odd_side_le_three_ge_5763` | 5763 | 5760 |
| `Odd P.card`, `P.card ≤ 5`, `2 ∉ P` | `erdos307_odd_side_le_five_ge_1802` | 1802 | 1797 |
| `Odd P.card`, `P.card ≤ 7`, `2 ∉ P` | `erdos307_odd_side_le_seven_ge_1437` | 1437 | 1430 |

The hypothesis domains are nested: the last row covers every odd-cardinality side of at most seven primes (giving `≥ 1437`); it does not imply the stronger bounds `5763` or `1802`.

**Method and prior work.** The mass argument is Bonfioli's sector barrier (`prop:sectorbarrier` in `ElVec1o/erdos307`, Lean file `lean/Erdos307/SectorBarrier.lean`): a side of `j` primes has reciprocal mass at most the mass `T_j` of the `j` smallest primes, and the union then has mass at least `T_j + 1 / T_j`; with `2` allowed this gives `|P ∪ Q| ≥ 69` for two-prime sides, and Bonfioli's witnesses show that the mass condition alone forces nothing beyond 59 for `j = 3, 4, 5`. The results of this section restrict that method to sides avoiding `2`: by the parity law the union is all-odd, the side mass is at most `M_k` (mass of the first `k` odd primes, `M_k ≤ 1` for `k ≤ 7`), and a union of at most `n` odd primes has mass at most `S_odd(n)` (mass of the first `n` odd primes); hence `|P ∪ Q| ≥ N_k` for the least `n` with `S_odd(n) ≥ M_k + 1 / M_k`, namely `N_3 = 5763`, `N_5 = 1802`, `N_7 = 1437`. The parity law itself is not new — it is the parity fact of Bonfioli's `prop:oddsector` (`lean/Erdos307/OddSector.lean`) and is also formalised in `EuclidProofs/euclid-erdos-307` (`two_mem_P_obstruction`, `both_odd_obstruction`) — and is proved independently here from this repository's own `two_mem_forces_other_even`. As of 2026-12-24, no earlier claim was found in the sources of [`docs/prior_work_2026-12-24.md`](docs/prior_work_2026-12-24.md) for a barrier on a side of odd cardinality `≤ 7` avoiding `2`. On the sub-case of three-prime sides avoiding `2` the bounds strengthen Bonfioli's `prop:threeplus` (`≥ 211` for any three-prime member; computer-assisted, not formalised); they are complementary to it and to `prop:wangtwo` (two-member sides, `≥ 1418`, after H. Wang's note), to Kovič's Proposition 10 (an odd *smaller* member of a two-cycle has at least nine prime factors), and they refine Phillips' C56 (all-odd `≥ 1414`).

These are pure mass bounds: they do not touch the Diophantine structure and give nothing for `k ≥ 9` (`M_k > 1`) or for even-cardinality or `2`-containing sides. Erdős Problem #307 remains open.

The finite data (prime prefixes up to 56827, with products of up to 24577 digits) are checked by the Lean 4 kernel alone (`decide +kernel`, no `native_decide`): a certificate scan through a generated list of pairs `(x, d)` (`d = 0` for a declared prime, otherwise the least prime factor of `x`) shows that every odd prime below the end of each prefix lies in the list, and a bounded trial division by the odd primes up to 241 shows that the elements of the list are prime. Zero `sorry`, standard axioms only. `checks/verify_odd_sides.py` recomputes all data independently (sieve, exact rationals, planted faults). The eight auxiliary controls of `Erdos307/OddSides.lean` (positive and negative controls for the certificate scan, controls for the bounded primality test including `witness_isPrimeBy_limit` — the composite `251 · 257` passes the test, so the hypothesis `n < 243²` is necessary —, non-vacuity of the odd-side hypotheses, and prefix identities) are checked by Lean, `leanchecker`, and `scripts/lean_gate.py`; none is a solution of the open equation.

---

## What Is NOT Claimed

- **Full conjecture:** Erdős Problem #307 (`∃ P Q, ...`) remains **open**.
- **Global cardinality record:** Yicheng Qiao (`YichengQiao/erdos307-lean`, commit `658eb1e6`) and Vico Bonfioli (`ElVec1o/erdos307`, v1.78.4) already prove $|P \cup Q| \ge 61$ in Lean 4. We do not claim a general cardinality record.
- **Global max-prime or product record:** Zi Ye & Weiqi Tao (`yeezy888/erdos307-lean`, v1.0.0, Zenodo `25437792`) establish $\max(P \cup Q) \ge 617$ (external search + 120 terminal supports checked in Lean 4), $\min(A, B) > 9.35 \cdot 10^{62}$, $AB > 10^{126}$, and $k = 61$ smaller side in $\{15, 17..30\}$. Our $10^{671}$ product bound applies specifically to solutions having a **4-prime odd side**, not to general solutions.
- **Even 4-prime side (`2 ∈ P`, `|P| = 4`):** Currently bounded at $|P \cup Q| \ge 68$ by Semih Sancar (`SemihSancarLabs/erdos307-four-primes`, non-Lean working note) and Zi Ye & Weiqi Tao (`four_force_68`, Lean 4). Our `145` barrier covers the **odd** 4-prime side (`2 ∉ P`, `|P| = 4`, or symmetrically for `Q`).
- **Generalization of `norm_character`:** `twoTail_norm_character` is a self-contained port of Yicheng Qiao's `norm_character` (which already covers both $k \equiv 3 \pmod 4$ and $k \equiv 1 \pmod 4$); our addition is the unified Jacobi-symbol obstruction `erdos307_twoTail_mod4_exclusion` that combines it with the global mod-4 law, from which the `b1 % 4 = 3` core exclusion and its `first59Primes` corollary follow (both are consequences of the global law: two added primes change `b1` by at most two).
- **Scope of the odd-side barriers (`v0.2.0`):** they hold only when one side has odd cardinality `≤ 7` and avoids `2`. Nothing is claimed for even-cardinality sides or sides containing `2` (see Bonfioli `prop:threeplus` / `prop:wangtwo`, Sancar, and Ye & Tao for other side shapes), and nothing for `k ≥ 9`.
- **Novelty wording:** "no earlier claim found on 2026-12-24 in the sources of [`docs/prior_work_2026-12-24.md`](docs/prior_work_2026-12-24.md)" for the odd-side barriers; the parity law and the mass method are prior work (Bonfioli `prop:oddsector`, `prop:sectorbarrier`; `EuclidProofs/euclid-erdos-307`) and are credited as such.

---

## Prior Work (Checked 2026-12-24)

See [`docs/prior_work_2026-12-24.md`](docs/prior_work_2026-12-24.md) for the dated release-day recheck (and [`docs/prior_work_2026-12-23.md`](docs/prior_work_2026-12-23.md) for the record of the previous release).

| Author / Source | Date | What It Establishes | Relation to This Repository |
|---|---|---|---|
| **E. J. Barbeau** (1976); **V. Ufnarovski & B. Åhlander** (2003) | 1976 / 2003 | Problem statement; equivalence with proper two-cycles $n'' = n$ | Background / problem formulation |
| **Jurij Kovič** (*J. Integer Seq.* 15, Art. 12.3.8) | 2012-03-25 | Necessary conditions on two-cycles of the arithmetic derivative; Proposition 10: the smaller member of a two-cycle, when odd, has at least nine prime factors | Background; complementary to the odd-side barriers, which concern an odd-cardinality side of at most seven primes avoiding `2` (hence the larger member) |
| **Vico Bonfioli** ([`ElVec1o/erdos307`](https://github.com/ElVec1o/erdos307) v1.78.5, commit `eb828892`, [Zenodo `25582218`](https://zenodo.org/records/25582218); v1.78.4 = commit `a46fe878`, [Zenodo `25340481`](https://zenodo.org/records/25340481)) | 2026-12-23 | `|P ∪ Q| ≥ 61`, `erdos_307.barrier` (`59`), `OneModFour.lean` (global mod-4 law), `Four.lean` (`66`), sorry-free Lean 4 theorem `giant_b` (`|P ∪ Q| ≥ 132` for an odd 4-prime side); Lean `prop:oddsector` (`OddSector.lean`: parity of the cofactor sum of an odd squarefree number) and `prop:sectorbarrier` (`SectorBarrier.lean`: a two-prime side forces `|P ∪ Q| ≥ 69`); release notes `prop:wangtwo` (v1.78.3: a two-member side forces `≥ 1418`, after H. Wang's note), `prop:threeplus` (v1.78.4: a three-prime member forces `≥ 211`), `prop:l61n173` (v1.78.5) — computer-assisted, not formalised in Lean | Our `erdos307_four_odd_side_ge_145` strictly improves Bonfioli's Lean 4 odd 4-prime bound (`132 -> 145`); `erdos307_mod4_law` and `erdos307_barrier_59` independently prove Bonfioli's mod-4 law and 59-prime barrier; the `v0.2.0` odd-side barriers re-prove the parity fact of `prop:oddsector` independently and restrict the mass method of `prop:sectorbarrier` to sides avoiding `2` (strengthening `prop:threeplus` on three-prime sides avoiding `2`) |
| **`EuclidProofs/euclid-erdos-307`** (commit `15921c36`, zero-Mathlib Lean 4) | 2026-12-02 | Parity and mod-4 obstructions in Lean (`2 ∈ P` forces `2 ∉ Q` and `|Q|` even; `2 ∉ P ∪ Q` forces `|P|`, `|Q|` odd), `|P| ≥ 9` for a 2-avoiding prime set with `∑ 1/p > 1`, global `|P| + |Q| ≥ 59` | The parity law is prior Lean work there as well; `erdos307_odd_side_forces_all_odd` is an independent proof. Not imported |
| **D. Phillips** ([`duggiephresh/erdos-307`](https://github.com/duggiephresh/erdos-307), [Zenodo `25167882`](https://zenodo.org/records/25167882), `CLAIMS.md`) | 2026-12-13 | C56 all-odd `≥ 1414` (Lean 4); C57 `max ≥ 577` + mod-4 law; **C116 odd 4-prime side: refereed non-Lean `|P ∪ Q| ≥ 142` (`|P| ≥ 138`) + `|P| ≠ 140`, plus uncertified conditional corollary `≥ 145`**; coprime variant solved (`PALOMAR-2026-11-26-000045`) | Our `erdos307_four_odd_side_ge_145` improves C116's refereed `142 -> 145` and unconditionally certifies `145` (plus product bounds `≥ 10^671`) in pure-kernel Lean 4; the `v0.2.0` odd-side barriers refine C56 when one side has odd cardinality `≤ 7` and avoids `2` |
| **Yicheng Qiao** ([`YichengQiao/erdos307-lean`](https://github.com/YichengQiao/erdos307-lean), commit `658eb1e6`) | 2026-12-02 | Pure-kernel Lean 4 `61 ≤ #(P ∪ Q)`, `First59.lean`, and `norm_character` (both mod-4 classes) | `twoTail_norm_character` is a self-contained port of Qiao's `norm_character`; we combine it with `erdos307_mod4_law` to prove `erdos307_twoTail_mod4_exclusion` and derive `erdos307_twoTail_b1_mod4_ne_three` |
| **Zi Ye & Weiqi Tao** ([`yeezy888/erdos307-lean`](https://github.com/yeezy888/erdos307-lean) v1.0.0, commit `ed54d9ad`, [Zenodo `25437792`](https://zenodo.org/records/25437792)) | 2026-12-20 | `max ≥ 617` (external search + 120 Lean leaves), `min(A,B) > 9.35e62`, `AB > 10^126`, `k = 61` smaller side in `{15, 17..30}`, 3-prime `211`/`213`, general 4-prime `four_force_68` (Lean) | Stronger general frontier (supersedes `60`, `379`); does not establish the odd 4-prime `145` barrier |
| **Semih Sancar** ([`SemihSancarLabs/erdos307-four-primes`](https://github.com/SemihSancarLabs/erdos307-four-primes), commit `fb3b8875`) | 2026-12-20 | Working note (non-Lean) proving even 4-prime side `|P ∪ Q| ≥ 68`, citing Bonfioli's `132` for odd 4-prime | Orthogonal (even 4-prime case) |
| **Palomar Registry** | 2026-12-24 | `PALOMAR-2026-12-24-000117`: `v0.1.1` of this repository (source commit `3b72ed08`) registered 2026-12-24; review outcome `neutral` with two advisory wording warnings | The two warnings (provenance grouping of the two exclusions; described coverage of `scripts/check_statements.py`) are addressed in `v0.2.0` |

---

## How to Verify

Run the full verification suite with a single command (requires Lean 4 via `elan` and Python 3.10+):

```bash
bash verify.sh
```

`verify.sh` executes six stages in order:
1. `python3 -I -B scripts/check_statements.py` — a text-level check, independent of Lean: verifies the SHA-256 of the vendored upstream `307.lean` (`226b9308d37e2c12bcdf89e306aeb0ede3a3ef3b201d70afdb9bc9d419a0fabf`, 4,899 bytes); that `dprod`, `csum`, `first59Primes` are verbatim identical in `Challenge.lean` and their backing files `Erdos307/Basic.lean`, `Erdos307/TwoTail.lean`; that all 15 compared theorem signatures are identical (after whitespace normalisation) in `Challenge.lean` and `Solution.lean`; that 14 of them are stated with the exact upstream equation; and that `erdos307_barrier_59` matches the upstream `erdos_307.barrier` signature. It does not check proofs: the `Solution.lean` proofs are verified by the Lean kernel in stages 3–4 and by the Palomar comparator.
2. `lake env lean Challenge.lean` — checks that `Challenge.lean` elaborates with **exactly 15** deliberate `sorry` warnings and zero other diagnostics.
3. `lake build` on all 13 modules (`Erdos307.{Basic,PrimeBounds,FourOddSide,TwoTail,Main,Witnesses}`, `Erdos307.{OddSidesData,OddSidesLemmas,OddSidesTablesR3,OddSidesTablesR57,OddSides}`, `Erdos307`, `Solution`) — **0 errors, 0 warnings**.
4. `python3 -B scripts/lean_gate.py` — source scan (forbidding `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`), pinned `lake-manifest.json` check, `leanchecker` kernel replay of every local module, and out-of-band axiom audit (`scripts/lean/GateAudit.lean`) confirming all 15 compared theorems and all 15 auxiliary controls (7 in `Erdos307/Witnesses.lean`, 8 in `Erdos307/OddSides.lean`) use only `{propext, Classical.choice, Quot.sound}`.
5. `python3 -O checks/verify_307.py` (normal run, `--self-test`, and `--planted-fail` expecting exit code `10`) — independent exact-arithmetic Python cross-check of all 5 mass reductions, the 3-level CF cascade against $R_{138}$, the 141-prime product bounds, `first59Primes` mod-4 parity, and the non-vacuity witnesses; and `python3 -O checks/verify_odd_sides.py` (normal run, `--self-test`, and `--plant N_MINUS_ONE` expecting exit code `10`) — independent exact-arithmetic cross-check of the odd-side tables (sieve, `listDN` replay, prime-prefix identity, the certificate lists entry by entry, the inequality chain `S_odd(N_k − 1) < T_k ≤ S_odd(N_k)`, finite-range parity and one-variable checks, mirrors of the bounded primality test and of the certificate scan).
6. `sha256sum -c SHA256SUMS` (or `shasum -a 256 -c SHA256SUMS`) — checksum verification of every tracked file.

`lake comparator --config comparator.json` additionally checks, in a sandbox, that every theorem named in `comparator.json` proves in `Solution.lean` the same statement as in `Challenge.lean`, uses no axiom outside the permitted list, and is accepted by the kernel.

---

## Port and Verification Notes

- **Blind-reviewed snapshot (`v4.34.1`):** The underlying proofs were originally developed and frozen under Lean/Mathlib `v4.34.1`, where they passed:
  - an independent proof-blind statement check (Grok, 2026-12-23): `MATCH / NON-VACUOUS`, including an `rfl` bridge against `FormalConjectures/ErdosProblems/307.lean`;
  - an independent cross-family blind adversarial review (GLM 5.4 High, 2026-12-23): `NO OBJECTION FOUND` after applying prior-work citation refinements (crediting Bonfioli's `giant_b` as sorry-free Lean 4 and Qiao's `norm_character` as already covering both mod-4 classes).
- **Port to Lean/Mathlib `v4.37.0` and the Lean module system (`v0.1.0`):** This public release ports the reviewed `v4.34.1` snapshot to Lean/Mathlib `v4.37.0` for Palomar Registry compatibility. The exact changes from the reviewed `v4.34.1` snapshot are:
  1. Adding `module`, `public import` headers, and `@[expose] public section` ... `end` to every `.lean` file, and removing `private ` on top-level helpers referenced by public theorems.
  2. Renaming the 8 compared theorem declarations in `Erdos307/FourOddSide.lean`, `Erdos307/TwoTail.lean`, and `Erdos307/Main.lean` to `*_thm` backing names, and declaring the exact public names in `Solution.lean` alongside the high-trust `Challenge.lean` and `comparator.json`.
  3. Replacing the `FormalConjectures` package dependency with the vendored verbatim reference file `upstream/FormalConjectures-ErdosProblems-307.lean.txt` plus `scripts/check_statements.py` so `Challenge.lean` imports only `Mathlib`.
  4. Rewriting internal doc-comment references to match the public repository layout.
  No proof lines or tactic scripts changed between `v4.34.1` and `v4.37.0`.
- The `v4.37.0` port itself was checked mechanically (`lake build` with 0 warnings, `leanchecker`, and `scripts/lean_gate.py` covering all 8 compared theorems and all 7 auxiliary witnesses; Palomar `comparator` and independent second-kernel replay via `con-ron --verified`, plus `nanoda_bin` in local dry-run replay, strictly on the export associated with the 8 compared theorems in `comparator.json`), not separately blind-reviewed.
- **Metadata-only revision (`v0.1.1`):** Addresses the Palomar editorial review of `v0.1.0` (which passed mechanical verification and significance with zero math/Lean objections) by clarifying orientation-neutral wording for the four-prime side and opposite side, naming the exact local four-prime and core conditions of the auxiliary witnesses in `Erdos307/Witnesses.lean`, scoping independent second-kernel replay (`con-ron`/`nanoda`) strictly to the 8-theorem export, and setting Qiao's `norm_character` provenance relationship to `adapts` while keeping `First59.lean` as `independently-proves`. Every `.lean` file, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, and script is byte-identical to `v0.1.0`.
- **Odd-side extension (`v0.2.0`, 2026-12-24):** Adds `Erdos307/OddSides{Data,Lemmas,TablesR3,TablesR57}.lean`, `Erdos307/OddSides.lean`, `checks/verify_odd_sides.py`, `scripts/gen_odd_sides.py`, and `docs/odd_sides_2026-12-24.md`; adds seven statements to `Challenge.lean` and `Solution.lean` and their names to `comparator.json` (the eight `v0.1.1` names and the other keys are unchanged); extends `verify.sh` and `scripts/check_statements.py` to the 15-theorem tree. Relative to `v0.1.1`: the six `v0.1.1` proof modules, `lake-manifest.json`, `lean-toolchain`, the vendored upstream file, `checks/verify_307.py`, and `scripts/lean_gate.py` are byte-identical; the three `v0.1.1` definitions and the eight `v0.1.1` theorem statements are textually unchanged in `Challenge.lean` and `Solution.lean` (`Challenge.lean` differs only by the seven added statements and doc comments). The extension was checked mechanically (`lake build` with 0 warnings, `leanchecker` and `scripts/lean_gate.py` on all 15 compared theorems and all 15 controls, `lake comparator` judgement `accepted`, and second-kernel replay with `con-ron --verified`, `con-ron --verified --compare` and `nanoda_bin` on the export of the full tree, measured at 11.4–12.7 GiB peak memory in the independent review replay). `Erdos307/OddSides*.lean` raise elaborator limits only (`set_option maxRecDepth 4000000`, `set_option maxHeartbeats 4000000000`) for the generated 28413-entry certificate list and the kernel reduction depth of the kernel checks (`decide +kernel`); no `native_decide` is used anywhere. Reviews of the 15-theorem tree: an independent proof-blind statement check returned `MATCH / NON-VACUOUS` for all 15 compared theorems, and an independent cross-family blind review (which replayed `lake build`, `scripts/lean_gate.py`, `lake comparator`, `con-ron` and `nanoda_bin` itself) found no objection on the mathematics, Lean 4, or second-kernel soundness and requested local corrections to documentation, counts and metadata, all applied in `v0.2.0`. No external human mathematician has peer-reviewed the proofs.

---

## Continuation Guide

To continue from this frontier (e.g., pushing the even 4-prime side from `68` to `70`, or kernelizing `max ≥ 617`), see [`CONTINUE_PROMPT.md`](CONTINUE_PROMPT.md); its `v0.2.0` addendum lists the odd-side barriers that are already proved.

---

## AI Involvement

AI agents (Gemini and GLM 5.4 sessions, plus a proof-blind Grok statement-check session) assisted with proof construction, Lean 4 formalization, the `v4.37.0` module-system port, adversarial review, and repository packaging under the supervision of Nicolas Fernando Martini, who reviewed the scope, prior-work attribution, and release artifacts of `v0.1.0` and `v0.1.1` and approved their publication. The `v0.2.0` odd-side extension was constructed by a GLM 5.4 session and reviewed by two independent Gemini sessions (a proof-blind statement check and a cross-family blind review with its own kernel replays); it is prepared here for the maintainer's release review. All mathematical claims rest strictly on Lean 4 kernel checking (`lean`, `leanchecker`, and for the whole tree's export, `con-ron --verified` and `nanoda_bin`), not on the AI sessions.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
