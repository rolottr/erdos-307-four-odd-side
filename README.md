# Erdős Problem #307: Pure-Kernel Lean 4 Four-Prime Odd Side Barrier (`|P ∪ Q| ≥ 145`, `∏ ≥ 10^671`) and Two-Tail Mod-4 Exclusion

**Status:** Verified partial results for an open problem (`v0.1.1`, 2026-12-23 — metadata- and documentation-only revision over `v0.1.0`; all `.lean` files, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, and scripts are byte-identical to `v0.1.0`). **Erdős Problem #307 remains open** and is not settled here.

- **Lean / Mathlib:** `v4.37.0` (Lean module system, `Challenge.lean` / `Solution.lean` / `comparator.json`)
- **Proof integrity:** zero `sorry` in `Solution.lean` and every proof module (`Challenge.lean` contains only the 8 deliberate statement holes), zero `admit`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only
- **Kernel & review checks:** `lake build` (0 warnings), `leanchecker` replay, and out-of-band axiom audit (`scripts/lean_gate.py`) covering all 8 compared theorems and all 7 auxiliary witnesses in `Erdos307/Witnesses.lean`; Palomar `comparator` and independent second-kernel replay (`con-ron --verified`, plus `nanoda_bin` in local dry-run replay) covering strictly the export associated with the 8 compared theorems listed in `comparator.json`; exact-arithmetic cross-check (`checks/verify_307.py`); plus independent cross-family proof-blind statement check (`MATCH / NON-VACUOUS`) and blind adversarial review (`NO OBJECTION FOUND`) on the frozen `v4.34.1` snapshot (see [Port & Verification Notes](#port-and-verification-notes))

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

All eight compared theorems are stated in [`Challenge.lean`](Challenge.lean) (importing only `Mathlib`), proved in [`Solution.lean`](Solution.lean) via backing theorems in `Erdos307/`, and listed in [`comparator.json`](comparator.json).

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
- `Erdos307/Witnesses.lean` provides 7 auxiliary control theorems checked by Lean, `leanchecker`, and `scripts/lean_gate.py` (outside `comparator.json`; none is a solution of the open prime reciprocal-product equation): two coprime controls allowing `1` (`{1,5}/{2,3}` and `{1,41}/{2,3,7}`), Phillips' ratio-$1/2$ disjoint prime pair (`RHS = 1/2`), an auxiliary local four-prime condition control (`witness_four_odd_hypotheses`: `P = {3, 5, 7, 11}` satisfies `(∀ p ∈ P, p.Prime) ∧ P.card = 4 ∧ 2 ∉ P`), an auxiliary local two-tail core condition control (`witness_twoTail_core_hypotheses`: `S = {2, 5, 13, 17}` satisfies `(∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ (S.filter (· % 4 = 1)).card % 4 = 3`), and positive/negative `checkCovers` controls.

---

## What Is NOT Claimed

- **Full conjecture:** Erdős Problem #307 (`∃ P Q, ...`) remains **open**.
- **Global cardinality record:** Yicheng Qiao (`YichengQiao/erdos307-lean`, commit `658eb1e6`) and Vico Bonfioli (`ElVec1o/erdos307`, v1.78.4) already prove $|P \cup Q| \ge 61$ in Lean 4. We do not claim a general cardinality record.
- **Global max-prime or product record:** Zi Ye & Weiqi Tao (`yeezy888/erdos307-lean`, v1.0.0, Zenodo `25437792`) establish $\max(P \cup Q) \ge 617$ (external search + 120 terminal supports checked in Lean 4), $\min(A, B) > 9.35 \cdot 10^{62}$, $AB > 10^{126}$, and $k = 61$ smaller side in $\{15, 17..30\}$. Our $10^{671}$ product bound applies specifically to solutions having a **4-prime odd side**, not to general solutions.
- **Even 4-prime side (`2 ∈ P`, `|P| = 4`):** Currently bounded at $|P \cup Q| \ge 68$ by Semih Sancar (`SemihSancarLabs/erdos307-four-primes`, non-Lean working note) and Zi Ye & Weiqi Tao (`four_force_68`, Lean 4). Our `145` barrier covers the **odd** 4-prime side (`2 ∉ P`, `|P| = 4`, or symmetrically for `Q`).
- **Generalization of `norm_character`:** `twoTail_norm_character` is a self-contained port of Yicheng Qiao's `norm_character` (which already covers both $k \equiv 3 \pmod 4$ and $k \equiv 1 \pmod 4$); our addition is combining it with the global mod-4 law in `erdos307_twoTail_mod4_exclusion` and deriving the `b1 % 4 = 3` core exclusion.

---

## Prior Work (Checked 2026-12-23)

See [`docs/prior_work_2026-12-23.md`](docs/prior_work_2026-12-23.md) for the full dated search record.

| Author / Source | Date | What It Establishes | Relation to This Repository |
|---|---|---|---|
| **E. J. Barbeau** (1976); **V. Ufnarovski & B. Åhlander** (2003) | 1976 / 2003 | Problem statement; equivalence with proper two-cycles $n'' = n$ | Background / problem formulation |
| **Vico Bonfioli** ([`ElVec1o/erdos307`](https://github.com/ElVec1o/erdos307) v1.78.4, commit `a46fe878`, [Zenodo `25340481`](https://zenodo.org/records/25340481)) | 2026-12-17 | `|P ∪ Q| ≥ 61`, `erdos_307.barrier` (`59`), `OneModFour.lean` (global mod-4 law), `Four.lean` (`66`), and **sorry-free Lean 4 theorem `giant_b` in `lean/Erdos307/Giant.lean` (`|P ∪ Q| ≥ 132` for odd 4-prime side)** | Our `erdos307_four_odd_side_ge_145` strictly improves Bonfioli's Lean 4 odd 4-prime bound (`132 -> 145`); `erdos307_mod4_law` and `erdos307_barrier_59` independently prove Bonfioli's mod-4 law and 59-prime barrier |
| **D. Phillips** ([`duggiephresh/erdos-307`](https://github.com/duggiephresh/erdos-307), [Zenodo `25167882`](https://zenodo.org/records/25167882), `CLAIMS.md`) | 2026-12-13 | C56 all-odd `≥ 1414` (Lean 4); C57 `max ≥ 577` + mod-4 law; **C116 odd 4-prime side: refereed non-Lean `|P ∪ Q| ≥ 142` (`|P| ≥ 138`) + `|P| ≠ 140`, plus uncertified conditional corollary `≥ 145`**; coprime variant solved (`PALOMAR-2026-11-26-000045`) | Our `erdos307_four_odd_side_ge_145` improves C116's refereed `142 -> 145` and unconditionally certifies `145` (plus product bounds `≥ 10^671`) in pure-kernel Lean 4 |
| **Yicheng Qiao** ([`YichengQiao/erdos307-lean`](https://github.com/YichengQiao/erdos307-lean), commit `658eb1e6`) | 2026-12-02 | Pure-kernel Lean 4 `61 ≤ #(P ∪ Q)`, `First59.lean`, and `norm_character` (both mod-4 classes) | `twoTail_norm_character` is a self-contained port of Qiao's `norm_character`; we combine it with `erdos307_mod4_law` to prove `erdos307_twoTail_mod4_exclusion` and `erdos307_twoTail_b1_mod4_ne_three` |
| **Zi Ye & Weiqi Tao** ([`yeezy888/erdos307-lean`](https://github.com/yeezy888/erdos307-lean) v1.0.0, commit `ed54d9ad`, [Zenodo `25437792`](https://zenodo.org/records/25437792)) | 2026-12-20 | `max ≥ 617` (external search + 120 Lean leaves), `min(A,B) > 9.35e62`, `AB > 10^126`, `k = 61` smaller side in `{15, 17..30}`, 3-prime `211`/`213`, general 4-prime `four_force_68` (Lean) | Stronger general frontier (supersedes `60`, `379`); does not establish the odd 4-prime `145` barrier |
| **Semih Sancar** ([`SemihSancarLabs/erdos307-four-primes`](https://github.com/SemihSancarLabs/erdos307-four-primes), commit `fb3b8875`) | 2026-12-20 | Working note (non-Lean) proving even 4-prime side `|P ∪ Q| ≥ 68`, citing Bonfioli's `132` for odd 4-prime | Orthogonal (even 4-prime case) |

---

## How to Verify

Run the full verification suite with a single command (requires Lean 4 via `elan` and Python 3.10+):

```bash
bash verify.sh
```

`verify.sh` executes six stages in order:
1. `python3 -I -B scripts/check_statements.py` — checks SHA-256 of the vendored upstream `307.lean` (`226b9308d37e2c12bcdf89e306aeb0ede3a3ef3b201d70afdb9bc9d419a0fabf`, 4,899 bytes), verbatim identity of `dprod`, `csum`, `first59Primes`, and exact signature agreement of all 8 compared theorems across `Challenge.lean`, `Solution.lean`, `Erdos307/`, and upstream `erdos_307.barrier`.
2. `lake env lean Challenge.lean` — checks that `Challenge.lean` elaborates with **exactly 8** deliberate `sorry` warnings and zero other diagnostics.
3. `lake build` on all 8 modules (`Erdos307.{Basic,PrimeBounds,FourOddSide,TwoTail,Main,Witnesses}`, `Erdos307`, `Solution`) — **0 errors, 0 warnings**.
4. `python3 -B scripts/lean_gate.py` — source scan (forbidding `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`), pinned `lake-manifest.json` check, `leanchecker` kernel replay of every local module, and out-of-band axiom audit (`scripts/lean/GateAudit.lean`) confirming all 8 compared theorems and 7 witnesses use only `{propext, Classical.choice, Quot.sound}`.
5. `python3 -O checks/verify_307.py` (normal run, `--self-test`, and `--planted-fail` expecting exit code `10`) — independent exact-arithmetic Python cross-check of all 5 mass reductions, the 3-level CF cascade against $R_{138}$, the 141-prime product bounds, `first59Primes` mod-4 parity, and the non-vacuity witnesses.
6. `sha256sum -c SHA256SUMS` (or `shasum -a 256 -c SHA256SUMS`) — checksum verification of every tracked file.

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

---

## Continuation Guide

To continue from this frontier (e.g., pushing the even 4-prime side from `68` to `70`, establishing a 5-prime odd side barrier, or kernelizing `max ≥ 617`), see [`CONTINUE_PROMPT.md`](CONTINUE_PROMPT.md).

---

## AI Involvement

AI agents (Gemini and GLM 5.4 sessions, plus a proof-blind Grok statement-check session) assisted with proof construction, Lean 4 formalization, the `v4.37.0` module-system port, adversarial review, and repository packaging under the supervision of Nicolas Fernando Martini, who reviewed the scope, prior-work attribution, and release artifacts and approved publication. All mathematical claims rest strictly on Lean 4 kernel checking (`lean`, `leanchecker`, and for the 8 compared theorems' export, `con-ron --verified` and local `nanoda_bin` replay), not on the AI sessions.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
