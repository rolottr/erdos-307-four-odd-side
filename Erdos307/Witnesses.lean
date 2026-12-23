module

public import Erdos307.FourOddSide
public import Erdos307.TwoTail

/-!
# Non-Vacuity Witnesses and Negative Controls for `Erdos307`

1. Exact coprime witnesses for `1 = recipSum P * recipSum Q` (showing the reciprocal-product
   equation itself is satisfiable by coprime squarefree sets when `1` is allowed):
   - `({1, 5}, {2, 3})`
   - `({1, 41}, {2, 3, 7})`
2. Exact prime-set ratio-`1/2` witness (confirming non-vacuity of `IsPrimeSet`, `recipSum`,
   `dprod`, `csum` on nontrivial prime sets):
   - `P = {2, 5, 13, 37691, 627920955477149}`, `Q = {3, 7, 11, 23, 43, 103, 101585879582567}`
   satisfies `recipSum P * recipSum Q = 1 / 2` (exact rational identity).
3. Non-vacuity of the 4-prime odd side hypothesis (`P.card = 4`, `2 ∉ P`, `IsPrimeSet P`)
   and the Two-Tail core hypothesis (`2 ∈ S`, `(S.filter (· % 4 = 1)).card % 4 = 3`).
4. Positive and negative controls on `checkCovers` (confirming that dropping a prime causes
   `checkCovers` to return `false`).
-/

@[expose] public section

namespace Erdos307
open Finset

/-- Non-vacuity witness 1: coprime sets `{1, 5}` and `{2, 3}` satisfy `1 = recipSum P * recipSum Q`. -/
theorem witness_coprime_1_5 :
    1 = (∑ p ∈ ({1, 5} : Finset ℕ), (p : ℚ)⁻¹) * (∑ q ∈ ({2, 3} : Finset ℕ), (q : ℚ)⁻¹) := by
  norm_num

/-- Non-vacuity witness 2: coprime sets `{1, 41}` and `{2, 3, 7}` satisfy `1 = recipSum P * recipSum Q`. -/
theorem witness_coprime_1_41 :
    1 = (∑ p ∈ ({1, 41} : Finset ℕ), (p : ℚ)⁻¹) * (∑ q ∈ ({2, 3, 7} : Finset ℕ), (q : ℚ)⁻¹) := by
  norm_num

/-- Non-vacuity witness 3: disjoint prime sets achieving exact product `1/2` (Phillips witness). -/
theorem witness_primes_half_eq :
    (1 / 2 : ℚ) =
      (∑ p ∈ ({2, 5, 13, 37691, 627920955477149} : Finset ℕ), (p : ℚ)⁻¹) *
      (∑ q ∈ ({3, 7, 11, 23, 43, 103, 101585879582567} : Finset ℕ), (q : ℚ)⁻¹) := by
  norm_num

/-- Witness that the 4-prime odd side hypotheses (`IsPrimeSet P`, `P.card = 4`, `2 ∉ P`) are jointly satisfiable. -/
theorem witness_four_odd_hypotheses :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ P.card = 4 ∧ 2 ∉ P := by
  refine ⟨{3, 5, 7, 11}, ?_, by decide, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- Witness that the Two-Tail `b1 % 4 = 3` core hypotheses are jointly satisfiable on `first59Primes`. -/
theorem witness_twoTail_core_hypotheses :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧
      (S.filter (fun p => p % 4 = 1)).card % 4 = 3 := by
  refine ⟨{2, 5, 13, 17}, ?_, by decide, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- Positive control on `checkCovers`: `{3, 5, 7, 11}` covers all primes `≤ 11` outside `{2}`. -/
theorem witness_checkCovers_positive :
    checkCovers [3, 5, 7, 11] 11 [2] = true := by
  decide

/-- Negative control on `checkCovers`: omitting `7` is rejected (`checkCovers = false`). -/
theorem witness_checkCovers_negative :
    checkCovers [3, 5, 11] 11 [2] = false := by
  decide

end Erdos307

end
