module

public import Erdos307

/-!
# Verified Solutions for Erdős Problem #307 (`FourOddSide` + `TwoTail` + `OddSides`)

Declares the fifteen public theorems compared against `Challenge.lean` via `comparator.json`,
backed by the `*_thm` proofs in `Erdos307/FourOddSide.lean`, `Erdos307/TwoTail.lean`,
`Erdos307/Main.lean`, and `Erdos307/OddSides.lean`. Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

@[expose] public section

namespace Erdos307

open scoped Finset

/-- Proved from `erdos307_four_odd_side_ge_145_thm` (`Erdos307/FourOddSide.lean`). -/
theorem erdos307_four_odd_side_ge_145 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h4 : P.card = 4) (h2notP : 2 ∉ P)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    145 ≤ (P ∪ Q).card ∧ 141 ≤ Q.card ∧
    (3 * 10 ^ 335 : ℕ) ≤ ∏ q ∈ Q, q ∧
    (4 * 10 ^ 335 : ℕ) ≤ ∏ p ∈ P, p ∧
    (10 ^ 671 : ℕ) ≤ ∏ r ∈ P ∪ Q, r :=
  erdos307_four_odd_side_ge_145_thm hP hQ h4 h2notP heq

/-- Proved from `erdos307_four_odd_side_ge_145_symm_thm` (`Erdos307/Main.lean`). -/
theorem erdos307_four_odd_side_ge_145_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h4 : Q.card = 4) (h2notQ : 2 ∉ Q)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    145 ≤ (P ∪ Q).card ∧ 141 ≤ P.card ∧
    (3 * 10 ^ 335 : ℕ) ≤ ∏ p ∈ P, p ∧
    (4 * 10 ^ 335 : ℕ) ≤ ∏ q ∈ Q, q ∧
    (10 ^ 671 : ℕ) ≤ ∏ r ∈ P ∪ Q, r :=
  erdos307_four_odd_side_ge_145_symm_thm hP hQ h4 h2notQ heq

/-- Proved from `erdos307_mod4_law_thm` (`Erdos307/Main.lean`). -/
theorem erdos307_mod4_law {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (h2 : 2 ∈ P ∪ Q) :
    ((P ∪ Q).filter (fun p => p % 4 = 1)).card % 4 = 2 :=
  erdos307_mod4_law_thm hP hQ heq h2

/-- Proved from `twoTail_norm_character_thm` (`Erdos307/TwoTail.lean`). -/
theorem twoTail_norm_character {d k u v z : ℕ}
    (hd : Even d) (hk : Odd k) (hu : Odd u)
    (hdk : d.Coprime k) (hud : u.Coprime d)
    (hz : z ^ 2 = k * u * v + d * (u + v)) :
    (k % 4 = 3 → jacobiSym (d : ℤ) k = 1) ∧
    (k % 4 = 1 → jacobiSym (d : ℤ) k = ZMod.χ₄ (d + k * u : ℕ)) :=
  twoTail_norm_character_thm hd hk hu hdk hud hz

/-- Proved from `erdos307_twoTail_mod4_exclusion_thm` (`Erdos307/TwoTail.lean`). -/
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
                 (b1 % 2 = 1 → False)) :=
  erdos307_twoTail_mod4_exclusion_thm hP hQ heq hU h2 hu hv hne

/-- Proved from `erdos307_twoTail_b1_mod4_ne_three_thm` (`Erdos307/TwoTail.lean`). -/
theorem erdos307_twoTail_b1_mod4_ne_three {P Q S : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hU : P ∪ Q = (S ∪ {u}) ∪ {v}) (h2 : 2 ∈ S)
    (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v)
    (hb3 : (S.filter (fun p => p % 4 = 1)).card % 4 = 3) : False :=
  erdos307_twoTail_b1_mod4_ne_three_thm hP hQ heq hU h2 hu hv hne hb3

/-- Proved from `erdos307_first59_twoTail_impossible_thm` (`Erdos307/TwoTail.lean`). -/
theorem erdos307_first59_twoTail_impossible {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hU : P ∪ Q = (first59Primes.toFinset ∪ {u}) ∪ {v})
    (hu : u ∉ first59Primes.toFinset) (hv : v ∉ first59Primes.toFinset) (hne : u ≠ v) : False :=
  erdos307_first59_twoTail_impossible_thm hP hQ heq hU hu hv hne

/-- Proved from `erdos307_barrier_59_thm` (`Erdos307/Main.lean`). -/
theorem erdos307_barrier_59 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) (hQne : Q.Nonempty)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    59 ≤ #(P ∪ Q) ∧ (4 * 10 ^ 112 : ℚ) ≤ (∏ p ∈ P, (p : ℚ)) ^ 2 :=
  erdos307_barrier_59_thm hP hQ hQne heq

/-- Proved from `erdos307_odd_side_forces_all_odd_thm` (`Erdos307/OddSides.lean`). -/
theorem erdos307_odd_side_forces_all_odd {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hodd : Odd P.card) (h2notP : 2 ∉ P) : 2 ∉ P ∪ Q :=
  erdos307_odd_side_forces_all_odd_thm hP hQ heq hodd h2notP

/-- Proved from `erdos307_odd_side_le_three_ge_5763_thm` (`Erdos307/OddSides.lean`). -/
theorem erdos307_odd_side_le_three_ge_5763 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : P.card ≤ 3) (hodd : Odd P.card) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ 5763 ≤ (P ∪ Q).card ∧ 5760 ≤ Q.card :=
  erdos307_odd_side_le_three_ge_5763_thm hP hQ heq hle hodd h2notP

/-- Proved from `erdos307_odd_side_le_five_ge_1802_thm` (`Erdos307/OddSides.lean`). -/
theorem erdos307_odd_side_le_five_ge_1802 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : P.card ≤ 5) (hodd : Odd P.card) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ 1802 ≤ (P ∪ Q).card ∧ 1797 ≤ Q.card :=
  erdos307_odd_side_le_five_ge_1802_thm hP hQ heq hle hodd h2notP

/-- Proved from `erdos307_odd_side_le_seven_ge_1437_thm` (`Erdos307/OddSides.lean`). -/
theorem erdos307_odd_side_le_seven_ge_1437 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : P.card ≤ 7) (hodd : Odd P.card) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ 1437 ≤ (P ∪ Q).card ∧ 1430 ≤ Q.card :=
  erdos307_odd_side_le_seven_ge_1437_thm hP hQ heq hle hodd h2notP

/-- Proved from `erdos307_odd_side_le_three_ge_5763_symm_thm` (`Erdos307/OddSides.lean`). -/
theorem erdos307_odd_side_le_three_ge_5763_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : Q.card ≤ 3) (hodd : Odd Q.card) (h2notQ : 2 ∉ Q) :
    2 ∉ P ∧ 5763 ≤ (P ∪ Q).card ∧ 5760 ≤ P.card :=
  erdos307_odd_side_le_three_ge_5763_symm_thm hP hQ heq hle hodd h2notQ

/-- Proved from `erdos307_odd_side_le_five_ge_1802_symm_thm` (`Erdos307/OddSides.lean`). -/
theorem erdos307_odd_side_le_five_ge_1802_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : Q.card ≤ 5) (hodd : Odd Q.card) (h2notQ : 2 ∉ Q) :
    2 ∉ P ∧ 1802 ≤ (P ∪ Q).card ∧ 1797 ≤ P.card :=
  erdos307_odd_side_le_five_ge_1802_symm_thm hP hQ heq hle hodd h2notQ

/-- Proved from `erdos307_odd_side_le_seven_ge_1437_symm_thm` (`Erdos307/OddSides.lean`). -/
theorem erdos307_odd_side_le_seven_ge_1437_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : Q.card ≤ 7) (hodd : Odd Q.card) (h2notQ : 2 ∉ Q) :
    2 ∉ P ∧ 1437 ≤ (P ∪ Q).card ∧ 1430 ≤ P.card :=
  erdos307_odd_side_le_seven_ge_1437_symm_thm hP hQ heq hle hodd h2notQ

end Erdos307

end
