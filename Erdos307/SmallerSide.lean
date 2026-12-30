module

public import Erdos307.AllOddUniform

/-!
# The location of the prime `2` across every solution (Erdős #307)

Pure-kernel Lean 4. Let `(P, Q)` be a prime solution
(`1 = recipSum P * recipSum Q`) whose smaller-number side is `P` (`dprod P ≤ dprod Q`; the two
products are never equal, so `dprod P < dprod Q`). **No hypothesis on the prime `2`.**

* `erdos307_smaller_side_two_or_ge_ten`: `2 ∈ P` or `P` has at least **ten** prime factors, at
  least **eleven** when their number is odd.
* `erdos307_two_free_smaller_side`: if `2 ∉ P`, then either `P` has odd cardinality and the
  solution is all-odd (`2 ∉ Q`, `11 ≤ |P|`, `|P ∪ Q| ≥ 1412`: the uniform all-odd theorem), or
  `P` has even cardinality, `2 ∈ Q`, `10 ≤ |P|` and `Q ≠ {2}`.
* `erdos307_smaller_side_ge_four`: `4 ≤ |P|`; `erdos307_two_in_smaller_side`: if `2 ∈ P` then
  `4 ≤ |P|`, `2 ∉ Q` and `|Q|` is even; `erdos307_two_in_larger_side`: if `2 ∈ Q` then `2 ∉ P`,
  `|P|` is even, `10 ≤ |P|` and `Q ≠ {2}`.
* `erdos307_smaller_side_trichotomy`: exactly one of all-odd, `2` in the larger side, `2` in the
  smaller side, with the conclusions above.

**Method.** `csum P = dprod Q` and `csum Q = dprod P` (`solution_structure`) give
`recipSum P = dprod Q / dprod P > 1`. A `2`-free side of mass `> 1` has at least nine primes
(Kovič 2012, Proposition 17; `nine_le_of_mass_gt`), so an even one has at least ten. A `2`-free
side of odd cardinality forces `2 ∉ Q` (`two_notMem_of_odd_card`) and the all-odd theorem applies.
A side containing `2` with at most two primes has mass at most `5/6`; with three primes its mass
exceeds `1` only for `{2, 3, 5}`, whose cofactor sum `31` is prime, so `Q = {31}` and
`1 = (31/30) · (1/31)` is false. The singleton `{2}` cannot be a side because its cofactor sum
is `1`.

**What is not proved.** No bound above ten for a `2`-free smaller side of even cardinality: pure
mass admits ten primes (`witness_even_ten_sharp`), and mass below one allows `2` with six odd
primes (`witness_larger_side_six_odd_primes`). The smaller side having at least four
primes is also in `EuclidProofs/euclid-erdos-307` (`card_ge_four_of_solution_gt`); the bound ten
improves on the nine of that development (`odd_card_ge_nine_of_gt`) for even cardinality.
-/

@[expose] public section

namespace Erdos307

open Finset
open OddSides
open AllOddUniform

namespace SmallerSide

/-! ### The two products are strictly ordered, and so are the two masses -/

/-- `dprod P ≤ dprod Q` is strict: the two products of a solution are never equal. -/
theorem lt_of_le {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (hle : dprod P ≤ dprod Q) : dprod P < dprod Q :=
  lt_of_le_of_ne hle (dprod_ne_dprod hP hQ heq)

/-- The mass of a nonempty prime set is positive. -/
theorem recipSum_pos {P : Finset ℕ} (hP : IsPrimeSet P) (hne : P.Nonempty) : 0 < recipSum P := by
  obtain ⟨p, hp⟩ := hne
  unfold recipSum
  exact Finset.sum_pos (fun q hq => by have := (hP q hq).pos; positivity) ⟨p, hp⟩

/-- The smaller-number side has mass `> 1`. -/
theorem recipSum_gt_one_of_lt {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (hlt : dprod P < dprod Q) : 1 < recipSum P := by
  rw [recipSum_eq_div hP, (solution_structure hP hQ heq).1, lt_div_iff₀ (dprod_pos_rat hP), one_mul]
  exact_mod_cast hlt

/-- The larger-number side has mass `< 1`. -/
theorem recipSum_lt_one_of_lt {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (hlt : dprod P < dprod Q) : recipSum Q < 1 := by
  obtain ⟨hp, hpP⟩ := (solution_nonempty heq).1
  have hgt := recipSum_gt_one_of_lt hP hQ heq hlt
  have hpos : 0 < recipSum P := recipSum_pos hP ⟨hp, hpP⟩
  have hQeq : recipSum Q = 1 / recipSum P := by
    rw [eq_div_iff hpos.ne', mul_comm]
    exact heq.symm
  rw [hQeq]
  exact (div_lt_one hpos).2 hgt

/-! ### Sides containing `2` with at most three primes -/

theorem inv_le_inv_of_le {x y : ℕ} (hy : 0 < y) (h : y ≤ x) : (x : ℚ)⁻¹ ≤ (y : ℚ)⁻¹ := by
  have hx : 0 < x := lt_of_lt_of_le hy h
  rw [← one_div, ← one_div]
  exact (div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)).2
    (by simp only [one_mul]; exact_mod_cast h)

/-- Every element of a prime set avoiding `2` is at least `3`. -/
theorem three_le_of_two_notMem {S : Finset ℕ} (hS : IsPrimeSet S) (h2 : 2 ∉ S) {a : ℕ}
    (ha : a ∈ S) : 3 ≤ a := by
  have h1 := (hS a ha).two_le
  have hodd := odd_of_mem hS h2 a ha
  omega

/-- A side containing `2` with at most two primes has mass at most `5/6 < 1`. -/
theorem recipSum_lt_one_of_two_mem_card_le_two {P : Finset ℕ} (hP : IsPrimeSet P) (h2 : 2 ∈ P)
    (hcard : P.card ≤ 2) : recipSum P < 1 := by
  rw [← insert_erase h2, recipSum_insert (notMem_erase 2 P)]
  have hc : (P.erase 2).card ≤ 1 := by rw [Finset.card_erase_of_mem h2]; omega
  have hPe : IsPrimeSet (P.erase 2) := fun p hp => hP p (mem_of_mem_erase hp)
  have hsub : ∀ a ∈ P.erase 2, ∀ b ∈ P.erase 2, a = b := Finset.card_le_one.mp hc
  rcases Finset.eq_empty_or_nonempty (P.erase 2) with hs | hne
  · rw [hs]
    have h0 : recipSum (∅ : Finset ℕ) = 0 := by simp [recipSum]
    rw [h0]
    norm_num [one_div]
  · obtain ⟨a, ha⟩ := hne
    have ha3 : 3 ≤ a := three_le_of_two_notMem hPe (notMem_erase 2 P) ha
    have hs : P.erase 2 = {a} :=
      Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨a, ha⟩, fun x hx => hsub x hx a ha⟩
    have h1 : recipSum ({a} : Finset ℕ) = (a : ℚ)⁻¹ := by simp [recipSum]
    rw [hs, h1]
    have hle := inv_le_inv_of_le (x := a) (y := 3) (by omega) ha3
    norm_num [one_div] at hle ⊢
    linarith

/-- For distinct odd numbers `3 ≤ x ≤ y`, the only pair with `1/2 + 1/x + 1/y > 1`
is `x = 3`, `y = 5`. -/
theorem triple_key {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hxo : x % 2 = 1) (hyo : y % 2 = 1)
    (hne : x ≠ y) (hle : x ≤ y) (hgt : (2 : ℚ)⁻¹ + (x : ℚ)⁻¹ + (y : ℚ)⁻¹ > 1) :
    x = 3 ∧ y = 5 := by
  have hy2 : x + 2 ≤ y := by omega
  have hle5 : ∀ n : ℕ, 5 ≤ n → (n : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ :=
    fun n hn => inv_le_inv_of_le (x := n) (y := 5) (by omega) hn
  have hle7 : ∀ n : ℕ, 7 ≤ n → (n : ℚ)⁻¹ ≤ (7 : ℚ)⁻¹ :=
    fun n hn => inv_le_inv_of_le (x := n) (y := 7) (by omega) hn
  have hle3 : ∀ n : ℕ, 3 ≤ n → (n : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ :=
    fun n hn => inv_le_inv_of_le (x := n) (y := 3) (by omega) hn
  have hnum57 : (2 : ℚ)⁻¹ + (5 : ℚ)⁻¹ + (7 : ℚ)⁻¹ < 1 := by norm_num [one_div]
  have hnum37 : (2 : ℚ)⁻¹ + (3 : ℚ)⁻¹ + (7 : ℚ)⁻¹ < 1 := by norm_num [one_div]
  by_cases hx5 : 5 ≤ x
  · have h7 : 7 ≤ y := by omega
    linarith [hle5 x hx5, hle7 y h7, hnum57]
  · have hx3 : x = 3 := by omega
    by_cases hy7 : 7 ≤ y
    · linarith [hle3 x (by omega), hle7 y hy7, hnum37]
    · have hlt7 : y < 7 := by omega
      subst hx3
      exact ⟨rfl, by omega⟩

/-- A three-prime side containing `2` whose mass exceeds `1` is `{2, 3, 5}`. -/
theorem eq_235_of_two_mem_card_three {P : Finset ℕ} (hP : IsPrimeSet P) (h2 : 2 ∈ P)
    (h3 : P.card = 3) (hgt : 1 < recipSum P) : P = {2, 3, 5} := by
  have hPe : IsPrimeSet (P.erase 2) := fun p hp => hP p (mem_of_mem_erase hp)
  have hcard : (P.erase 2).card = 2 := by rw [Finset.card_erase_of_mem h2]; omega
  obtain ⟨a, g, hne, hs⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ P.erase 2 := by rw [hs]; simp
  have hg : g ∈ P.erase 2 := by rw [hs]; simp
  have h3a := three_le_of_two_notMem hPe (notMem_erase 2 P) ha
  have h3g := three_le_of_two_notMem hPe (notMem_erase 2 P) hg
  have hoa := odd_of_mem hPe (notMem_erase 2 P) a ha
  have hog := odd_of_mem hPe (notMem_erase 2 P) g hg
  have hpair : recipSum ({a, g} : Finset ℕ) = (a : ℚ)⁻¹ + (g : ℚ)⁻¹ := by simp [recipSum, hne]
  have hsum : (2 : ℚ)⁻¹ + (a : ℚ)⁻¹ + (g : ℚ)⁻¹ > 1 := by
    rw [← insert_erase h2, recipSum_insert (notMem_erase 2 P), hs, hpair] at hgt
    linarith
  rcases le_total a g with hle | hle
  · obtain ⟨rfl, rfl⟩ := triple_key h3a h3g hoa hog hne hle hsum
    refine (insert_erase h2).symm.trans ?_
    rw [hs]
  · obtain ⟨rfl, rfl⟩ := triple_key h3g h3a hog hoa (Ne.symm hne) hle (by linarith)
    refine (insert_erase h2).symm.trans ?_
    rw [hs]
    decide

/-- No solution has a one-prime side: `csum {p} = 1 = dprod Q` would make `Q` empty. -/
theorem not_one {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h1 : P.card = 1) : False := by
  obtain ⟨_, ⟨q, hqQ⟩⟩ := solution_nonempty heq
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
  have hc : csum ({p} : Finset ℕ) = 1 := by simp [csum]
  have hstr : csum ({p} : Finset ℕ) = dprod Q := (solution_structure hP hQ heq).1
  rw [hc] at hstr
  exact (hQ q hqQ).not_dvd_one (hstr.symm ▸ dvd_dprod hqQ)

/-- No solution has the singleton `{2}` as a side. -/
theorem not_two_singleton {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2 : 2 ∈ Q) (h1 : Q.card = 1) : False := by
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
  have hq2 : 2 = q := Finset.mem_singleton.mp h2
  subst hq2
  exact not_one hQ hP (by rw [mul_comm]; exact heq) rfl

/-- No smaller-number side of three primes contains `2`: it would be `{2, 3, 5}`, and
`csum {2, 3, 5} = 31` is prime, so `Q = {31}` and `1 = (31/30) · (1/31)`. -/
theorem not_three_two_mem {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2 : 2 ∈ P) (h3 : P.card = 3)
    (hlt : dprod P < dprod Q) : False := by
  have hgt := recipSum_gt_one_of_lt hP hQ heq hlt
  have hs : P = {2, 3, 5} := eq_235_of_two_mem_card_three hP h2 h3 hgt
  subst hs
  have h31 : csum ({2, 3, 5} : Finset ℕ) = 31 := by decide +kernel
  have hstr : csum ({2, 3, 5} : Finset ℕ) = dprod Q := (solution_structure hP hQ heq).1
  rw [h31] at hstr
  have hd : ∀ q ∈ Q, q = 31 := by
    intro q hq
    exact (Nat.prime_dvd_prime_iff_eq (hQ q hq) (by decide)).mp
      (by rw [hstr]; exact dvd_dprod hq)
  obtain ⟨q, hq⟩ := (solution_nonempty heq).2
  have hQ31 : Q = {31} :=
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨q, hq⟩, fun x hx => hd x hx⟩
  subst hQ31
  norm_num [recipSum] at heq

/-! ### Main statements -/

/-- The smaller-number side of a solution has at least four primes. -/
theorem smaller_side_ge_four {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (hlt : dprod P < dprod Q) : 4 ≤ P.card := by
  by_contra h
  have hgt := recipSum_gt_one_of_lt hP hQ heq hlt
  have hle3 : P.card ≤ 3 := by omega
  by_cases h2 : 2 ∈ P
  · by_cases h3 : P.card = 3
    · exact not_three_two_mem hP hQ heq h2 h3 hlt
    · have hlt1 := recipSum_lt_one_of_two_mem_card_le_two hP h2 (by omega)
      linarith
  · rcases Nat.even_or_odd P.card with he | ho
    · have hlt1 := recipSum_lt_one_of_card_le_eight hP h2 (by omega)
      linarith
    · have h2Q : 2 ∉ Q := two_notMem_of_odd_card hP hQ heq ho
      have hmod := Nat.odd_iff.mp ho
      rcases (show P.card = 1 ∨ P.card = 3 by omega) with h1 | h3
      · exact not_one hP hQ heq h1
      · obtain ⟨_, h11, _, _, _⟩ := smaller_side_thm hP hQ heq h2 h2Q hlt
        omega

/-- If the larger-number side contains `2`, the smaller side avoids `2`, is even, and has at
least ten primes; the larger side is not the singleton `{2}`. -/
theorem two_in_larger_side {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2Q : 2 ∈ Q) (hlt : dprod P < dprod Q) :
    2 ∉ P ∧ Even P.card ∧ 10 ≤ P.card ∧ Q.card ≠ 1 := by
  have h2P : 2 ∉ P := Finset.disjoint_right.mp (solution_disjoint hP hQ heq) h2Q
  have heq' : 1 = recipSum Q * recipSum P := by rw [mul_comm]; exact heq
  have heven : Even P.card := two_mem_forces_other_even hQ hP heq' h2Q
  have hgt := recipSum_gt_one_of_lt hP hQ heq hlt
  have h9 := nine_le_of_mass_gt hP h2P hgt
  have hmod := Nat.even_iff.mp heven
  exact ⟨h2P, heven, by omega, fun h1 => not_two_singleton hP hQ heq h2Q h1⟩

/-- A `2`-free smaller-number side: odd cardinality (all-odd, at least eleven primes) or even
cardinality (then `2 ∈ Q` and at least ten primes). -/
theorem two_free_smaller {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2P : 2 ∉ P) (hlt : dprod P < dprod Q) :
    (Odd P.card ∧ 2 ∉ Q ∧ 11 ≤ P.card ∧ 1412 ≤ (P ∪ Q).card) ∨
      (Even P.card ∧ 2 ∈ Q ∧ 10 ≤ P.card ∧ Q.card ≠ 1) := by
  rcases Nat.even_or_odd P.card with he | ho
  · have h2Q : 2 ∈ Q := even_card_two_notMem_forces_two_mem_other hP hQ heq he h2P
    obtain ⟨_, hev, h10, h1⟩ := two_in_larger_side hP hQ heq h2Q hlt
    exact Or.inr ⟨hev, h2Q, h10, h1⟩
  · have h2Q : 2 ∉ Q := two_notMem_of_odd_card hP hQ heq ho
    obtain ⟨hodd, h11, hfloor, _, _⟩ := smaller_side_thm hP hQ heq h2P h2Q hlt
    exact Or.inl ⟨hodd, h2Q, h11, hfloor⟩

/-- If the smaller-number side contains `2`, it has at least four primes, the other side avoids
`2`, and the other side has even cardinality. -/
theorem two_in_smaller_side {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2P : 2 ∈ P) (hle : dprod P ≤ dprod Q) :
    4 ≤ P.card ∧ 2 ∉ Q ∧ Even Q.card := by
  have hlt := lt_of_le hP hQ heq hle
  exact ⟨smaller_side_ge_four hP hQ heq hlt,
    Finset.disjoint_left.mp (solution_disjoint hP hQ heq) h2P,
    two_mem_forces_other_even hP hQ heq h2P⟩

/-- The smaller-number side contains `2` or has at least ten primes (eleven if their number
is odd). -/
theorem smaller_side_two_or_ge_ten {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (hle : dprod P ≤ dprod Q) :
    2 ∈ P ∨ (10 ≤ P.card ∧ (Odd P.card → 11 ≤ P.card)) := by
  by_cases h2 : 2 ∈ P
  · exact Or.inl h2
  · have hlt := lt_of_le hP hQ heq hle
    rcases two_free_smaller hP hQ heq h2 hlt with ⟨ho, _, h11, _⟩ | ⟨he, _, h10, _⟩
    · have hmod := Nat.odd_iff.mp ho
      exact Or.inr ⟨by omega, fun _ => h11⟩
    · refine Or.inr ⟨h10, fun hod => ?_⟩
      have h1 := Nat.odd_iff.mp hod
      have h0 := Nat.even_iff.mp he
      omega

/-- **Trichotomy for the location of `2`** in a solution with smaller-number side `P`:
all-odd (`P` odd, at least eleven primes, `|P ∪ Q| ≥ 1412`); or `2` in the larger side
(`P` even, at least ten primes, `Q ≠ {2}`); or `2` in the smaller side (`4 ≤ |P|`, `2 ∉ Q`,
`|Q|` even). -/
theorem smaller_side_trichotomy {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (hle : dprod P ≤ dprod Q) :
    (2 ∉ P ∪ Q ∧ Odd P.card ∧ 11 ≤ P.card ∧ 1412 ≤ (P ∪ Q).card) ∨
      (2 ∈ Q ∧ Q.card ≠ 1 ∧ Even P.card ∧ 10 ≤ P.card) ∨
      (2 ∈ P ∧ 4 ≤ P.card ∧ 2 ∉ Q ∧ Even Q.card) := by
  by_cases h2P : 2 ∈ P
  · obtain ⟨h4, h2Q, hev⟩ := two_in_smaller_side hP hQ heq h2P hle
    exact Or.inr (Or.inr ⟨h2P, h4, h2Q, hev⟩)
  by_cases h2Q : 2 ∈ Q
  · obtain ⟨_, hev, h10, h1⟩ := two_in_larger_side hP hQ heq h2Q (lt_of_le hP hQ heq hle)
    exact Or.inr (Or.inl ⟨h2Q, h1, hev, h10⟩)
  · obtain ⟨hodd, h11, hfloor, _, _⟩ :=
      smaller_side_thm hP hQ heq h2P h2Q (lt_of_le hP hQ heq hle)
    exact Or.inl ⟨fun h => (mem_union.mp h).elim h2P h2Q, hodd, h11, hfloor⟩

/-! ### Controls -/

/-- Sharpness of ten for even cardinality: an even `2`-free set of ten primes with mass `> 1`
exists, so no bound above ten follows from mass alone. This set is not a side of a solution. -/
theorem witness_even_ten_sharp :
    1 < recipSum ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ∧
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ).card = 10 ∧
      2 ∉ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by
  norm_num [recipSum]

/-- The inequality `recipSum Q < 1` alone allows `2` and six odd primes.
This witness makes no claim about the existence of solutions. -/
theorem witness_larger_side_six_odd_primes :
    recipSum ({2, 7, 11, 13, 17, 19, 23} : Finset ℕ) < 1 ∧
      ({2, 7, 11, 13, 17, 19, 23} : Finset ℕ).card = 7 := by
  norm_num [recipSum]

end SmallerSide

/-! ### Public forms -/

/-- **The smaller-number side of any solution contains the prime `2` or has at least ten prime
factors** (at least eleven when their number is odd). -/
theorem erdos307_smaller_side_two_or_ge_ten_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (hle : dprod P ≤ dprod Q) :
    2 ∈ P ∨ (10 ≤ P.card ∧ (Odd P.card → 11 ≤ P.card)) :=
  SmallerSide.smaller_side_two_or_ge_ten hP hQ heq hle

/-- Symmetric form: the smaller-number side is `Q`. -/
theorem erdos307_smaller_side_two_or_ge_ten_symm_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (hle : dprod Q ≤ dprod P) :
    2 ∈ Q ∨ (10 ≤ Q.card ∧ (Odd Q.card → 11 ≤ Q.card)) := by
  have heq' : 1 = recipSum Q * recipSum P := by rw [mul_comm]; exact heq
  exact SmallerSide.smaller_side_two_or_ge_ten hQ hP heq' hle

/-- **A smaller-number side avoiding `2`**: odd cardinality and all-odd (at least eleven primes,
`|P ∪ Q| ≥ 1412`), or even cardinality with `2 ∈ Q` and at least ten primes. -/
theorem erdos307_two_free_smaller_side_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (h2notP : 2 ∉ P)
    (hle : dprod P ≤ dprod Q) :
    (Odd P.card ∧ 2 ∉ Q ∧ 11 ≤ P.card ∧ 1412 ≤ (P ∪ Q).card) ∨
      (Even P.card ∧ 2 ∈ Q ∧ 10 ≤ P.card ∧ Q.card ≠ 1) :=
  SmallerSide.two_free_smaller hP hQ heq h2notP (SmallerSide.lt_of_le hP hQ heq hle)

/-- **The smaller-number side of any solution has at least four prime factors.** -/
theorem erdos307_smaller_side_ge_four_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (hle : dprod P ≤ dprod Q) :
    4 ≤ P.card :=
  SmallerSide.smaller_side_ge_four hP hQ heq (SmallerSide.lt_of_le hP hQ heq hle)

/-- Symmetric form: the smaller-number side is `Q`. -/
theorem erdos307_smaller_side_ge_four_symm_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (hle : dprod Q ≤ dprod P) :
    4 ≤ Q.card := by
  have heq' : 1 = recipSum Q * recipSum P := by rw [mul_comm]; exact heq
  exact SmallerSide.smaller_side_ge_four hQ hP heq' (SmallerSide.lt_of_le hQ hP heq' hle)

/-- **If the larger-number side contains `2`**: the smaller side avoids `2`, has even cardinality
and at least ten primes, and the larger side is not the singleton `{2}`. -/
theorem erdos307_two_in_larger_side_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (h2Q : 2 ∈ Q)
    (hle : dprod P ≤ dprod Q) : 2 ∉ P ∧ Even P.card ∧ 10 ≤ P.card ∧ Q.card ≠ 1 :=
  SmallerSide.two_in_larger_side hP hQ heq h2Q (SmallerSide.lt_of_le hP hQ heq hle)

/-- **If the smaller-number side contains `2`**: it has at least four primes, the other side
avoids `2`, and the other side has even cardinality. -/
theorem erdos307_two_in_smaller_side_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (h2P : 2 ∈ P)
    (hle : dprod P ≤ dprod Q) : 4 ≤ P.card ∧ 2 ∉ Q ∧ Even Q.card :=
  SmallerSide.two_in_smaller_side hP hQ heq h2P hle

/-- **Trichotomy for the location of `2`** in any solution with smaller-number side `P`. -/
theorem erdos307_smaller_side_trichotomy_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (hle : dprod P ≤ dprod Q) :
    (2 ∉ P ∪ Q ∧ Odd P.card ∧ 11 ≤ P.card ∧ 1412 ≤ (P ∪ Q).card) ∨
      (2 ∈ Q ∧ Q.card ≠ 1 ∧ Even P.card ∧ 10 ≤ P.card) ∨
      (2 ∈ P ∧ 4 ≤ P.card ∧ 2 ∉ Q ∧ Even Q.card) :=
  SmallerSide.smaller_side_trichotomy hP hQ heq hle

end Erdos307

end
