module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Core arithmetic-derivative & quadratic-reciprocity framework for Erdős Problem #307

Establishes:
* Rigidity (`csum P = dprod Q`, `csum Q = dprod P`, `Disjoint P Q`)
* Pythagorean square identities (`csum U + 2 * dprod U = (dprod P + dprod Q)^2`, etc.)
* Strict mass bound (`2 < recipSum (P ∪ Q)`)
* Parity laws (`2 ∈ P → Even Q.card`, `Even P.card → 2 ∉ P → 2 ∈ Q`)
* Local Legendre condition (`∀ p ∈ P ∪ Q, p ≠ 2 → jacobiSym (dprod ((P ∪ Q).erase p)) p = 1`)
* Global mod-4 law (`2 ∈ P ∪ Q → ((P ∪ Q).filter (· % 4 = 1)).card % 4 = 2`)
-/

@[expose] public section

namespace Erdos307
open Finset

def dprod (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def csum (S : Finset ℕ) : ℕ := ∑ p ∈ S, ∏ r ∈ S.erase p, r
def recipSum (S : Finset ℕ) : ℚ := ∑ p ∈ S, (p : ℚ)⁻¹
def IsPrimeSet (S : Finset ℕ) : Prop := ∀ p ∈ S, p.Prime

theorem dprod_pos {S : Finset ℕ} (hS : IsPrimeSet S) : 0 < dprod S :=
  Finset.prod_pos fun p hp => (hS p hp).pos

theorem dprod_pos_rat {S : Finset ℕ} (hS : IsPrimeSet S) : (0 : ℚ) < dprod S := by
  exact_mod_cast dprod_pos hS

theorem dvd_dprod {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) : p ∣ dprod S :=
  Finset.dvd_prod_of_mem (fun x => x) hp

theorem dprod_erase_mul {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    dprod (S.erase p) * p = dprod S :=
  S.prod_erase_mul (fun x => x) hp

theorem dprod_union {A B : Finset ℕ} (hd : Disjoint A B) :
    dprod (A ∪ B) = dprod A * dprod B :=
  Finset.prod_union hd

theorem dprod_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) :
    dprod (insert p S) = p * dprod S :=
  Finset.prod_insert hp

theorem recipSum_nonneg (S : Finset ℕ) : 0 ≤ recipSum S :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem recipSum_union {A B : Finset ℕ} (hd : Disjoint A B) :
    recipSum (A ∪ B) = recipSum A + recipSum B :=
  Finset.sum_union hd

theorem recipSum_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) :
    recipSum (insert p S) = (p : ℚ)⁻¹ + recipSum S :=
  Finset.sum_insert hp

theorem recipSum_erase_add {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    recipSum (S.erase p) + (p : ℚ)⁻¹ = recipSum S :=
  S.sum_erase_add (fun x => (x : ℚ)⁻¹) hp

theorem dprod_mul_recipSum {S : Finset ℕ} (hS : IsPrimeSet S) :
    (dprod S : ℚ) * recipSum S = csum S := by
  unfold recipSum csum
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (hS p hp).pos
  rw [← div_eq_mul_inv, div_eq_iff hp0.ne']
  exact_mod_cast (dprod_erase_mul hp).symm

theorem recipSum_eq_div {S : Finset ℕ} (hS : IsPrimeSet S) :
    recipSum S = (csum S : ℚ) / (dprod S : ℚ) := by
  have hd : (dprod S : ℚ) ≠ 0 := (dprod_pos_rat hS).ne'
  rw [eq_div_iff hd, mul_comm]
  exact dprod_mul_recipSum hS

theorem coprime_dprod_csum {S : Finset ℕ} (hS : IsPrimeSet S) :
    Nat.Coprime (dprod S) (csum S) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply (hS p hp).coprime_iff_not_dvd.mpr
  have hcop : p.Coprime (dprod (S.erase p)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hne, hm⟩ := mem_erase.mp hr
    exact (Nat.coprime_primes (hS p hp) (hS r hm)).mpr hne.symm
  have hdvd : p ∣ ∑ r ∈ S.erase p, dprod (S.erase r) := by
    apply Finset.dvd_sum
    intro r hr
    exact dvd_dprod (mem_erase.mpr ⟨(mem_erase.mp hr).1.symm, hp⟩)
  unfold csum
  change ¬ p ∣ ∑ r ∈ S, dprod (S.erase r)
  rw [← S.sum_erase_add (fun r => dprod (S.erase r)) hp, Nat.dvd_add_right hdvd]
  exact (hS p hp).coprime_iff_not_dvd.mp hcop

theorem csum_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) :
    csum (insert p S) = p * csum S + dprod S := by
  unfold csum dprod
  rw [Finset.sum_insert hp, Finset.erase_insert hp, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hne : r ≠ p := fun h => hp (h ▸ hr)
  have he : (insert p S).erase r = insert p (S.erase r) := Finset.erase_insert_of_ne hne.symm
  rw [he, Finset.prod_insert (by simp [hp])]

theorem csum_union {A B : Finset ℕ} (hd : Disjoint A B) :
    csum (A ∪ B) = csum A * dprod B + dprod A * csum B := by
  induction A using Finset.induction_on with
  | empty => simp [csum, dprod]
  | insert p s hps ih =>
    have hds : Disjoint s B := Disjoint.mono_left (Finset.subset_insert p s) hd
    have hpB : p ∉ B := Finset.disjoint_left.mp hd (Finset.mem_insert_self p s)
    have hpu : p ∉ s ∪ B := by simp [hps, hpB]
    rw [Finset.insert_union, csum_insert hpu, ih hds, csum_insert hps, dprod_insert hps,
        dprod_union hds]
    ring

theorem solution_structure {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) :
    csum P = dprod Q ∧ csum Q = dprod P := by
  have hmul : csum P * csum Q = dprod P * dprod Q := by
    have hq : (csum P : ℚ) * csum Q = (dprod P : ℚ) * dprod Q := by
      rw [← dprod_mul_recipSum hP, ← dprod_mul_recipSum hQ]
      calc (dprod P : ℚ) * recipSum P * ((dprod Q : ℚ) * recipSum Q)
          = (dprod P : ℚ) * dprod Q * (recipSum P * recipSum Q) := by ring
        _ = (dprod P : ℚ) * dprod Q := by rw [← heq, mul_one]
    exact_mod_cast hq
  have h1 : csum P = dprod Q := by
    apply Nat.dvd_antisymm
    · exact (coprime_dprod_csum hP).symm.dvd_of_dvd_mul_left
        (hmul ▸ dvd_mul_right (csum P) (csum Q))
    · exact (coprime_dprod_csum hQ).dvd_of_dvd_mul_right
        (hmul.symm ▸ dvd_mul_left (dprod Q) (dprod P))
  have h2 : csum Q = dprod P := by
    rw [h1] at hmul
    exact Nat.eq_of_mul_eq_mul_left (dprod_pos hQ) (by linarith)
  exact ⟨h1, h2⟩

theorem solution_disjoint {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) : Disjoint P Q := by
  have h1 := (solution_structure hP hQ heq).1
  refine Finset.disjoint_left.mpr fun p hpP hpQ => ?_
  have hdvd : p ∣ csum P := h1 ▸ dvd_dprod hpQ
  have hcop : p.Coprime (csum P) :=
    Nat.coprime_prod_left_iff.mp (coprime_dprod_csum hP) p hpP
  exact (hP p hpP).coprime_iff_not_dvd.mp hcop hdvd

theorem solution_nonempty {P Q : Finset ℕ} (heq : 1 = recipSum P * recipSum Q) :
    P.Nonempty ∧ Q.Nonempty := by
  constructor
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at heq
    simp [recipSum] at heq
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at heq
    simp [recipSum] at heq

theorem csum_union_eq {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) :
    csum (P ∪ Q) = dprod P ^ 2 + dprod Q ^ 2 := by
  obtain ⟨h1, h2⟩ := solution_structure hP hQ heq
  rw [csum_union (solution_disjoint hP hQ heq), h1, h2]
  ring

theorem plus_square {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) :
    csum (P ∪ Q) + 2 * dprod (P ∪ Q) = (dprod P + dprod Q) ^ 2 := by
  rw [csum_union_eq hP hQ heq, dprod_union (solution_disjoint hP hQ heq)]
  ring

theorem minus_square_int {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) :
    (csum (P ∪ Q) : ℤ) - 2 * (dprod (P ∪ Q) : ℤ) = ((dprod P : ℤ) - (dprod Q : ℤ)) ^ 2 := by
  have h1 : (csum (P ∪ Q) : ℤ) = (dprod P : ℤ) ^ 2 + (dprod Q : ℤ) ^ 2 := by
    exact_mod_cast csum_union_eq hP hQ heq
  have h2 : (dprod (P ∪ Q) : ℤ) = (dprod P : ℤ) * (dprod Q : ℤ) := by
    exact_mod_cast dprod_union (solution_disjoint hP hQ heq)
  rw [h1, h2]; ring

theorem dprod_ne_dprod {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) : dprod P ≠ dprod Q := by
  intro h
  obtain ⟨⟨p, hp⟩, _⟩ := solution_nonempty heq
  have hdvd : p ∣ dprod Q := h ▸ dvd_dprod hp
  have hcop : Nat.Coprime (dprod P) (dprod Q) := by
    rw [← (solution_structure hP hQ heq).1]
    exact coprime_dprod_csum hP
  have hp1 : p ∣ 1 := by
    have : p ∣ Nat.gcd (dprod P) (dprod Q) := Nat.dvd_gcd (dvd_dprod hp) hdvd
    rwa [hcop.gcd_eq_one] at this
  exact (hP p hp).not_dvd_one hp1

theorem mass_union_gt_two {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) : 2 < recipSum (P ∪ Q) := by
  have hU : IsPrimeSet (P ∪ Q) := fun r hr =>
    (Finset.mem_union.mp hr).elim (hP r) (hQ r)
  have hpos : (0 : ℚ) < dprod (P ∪ Q) := dprod_pos_rat hU
  rw [recipSum_eq_div hU, lt_div_iff₀ hpos]
  have hne : (dprod P : ℤ) ≠ (dprod Q : ℤ) := by exact_mod_cast dprod_ne_dprod hP hQ heq
  have hsq : (0 : ℤ) < ((dprod P : ℤ) - (dprod Q : ℤ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  rw [← minus_square_int hP hQ heq] at hsq
  have hq : (0 : ℚ) < (csum (P ∪ Q) : ℚ) - 2 * (dprod (P ∪ Q) : ℚ) := by exact_mod_cast hsq
  linarith

/-! ### Parity laws -/

theorem dprod_odd_of_two_notMem {S : Finset ℕ} (hS : IsPrimeSet S) (h2 : 2 ∉ S) :
    Odd (dprod S) := by
  induction S using Finset.induction_on with
  | empty => simp [dprod]
  | insert p s hps ih =>
    rw [dprod_insert hps]
    have hp := (hS p (mem_insert_self p s)).odd_of_ne_two fun h => h2 (h ▸ mem_insert_self p s)
    exact hp.mul (ih (fun q hq => hS q (mem_insert_of_mem hq)) (fun h => h2 (mem_insert_of_mem h)))

theorem csum_mod_two_of_odd {S : Finset ℕ} (hodd : Odd (dprod S)) :
    csum S % 2 = S.card % 2 := by
  have h1 : ∀ p ∈ S, dprod (S.erase p) % 2 = 1 := by
    intro p hp
    have hmul := dprod_erase_mul hp
    have ho : dprod S % 2 = 1 := Nat.odd_iff.mp hodd
    rw [← hmul, Nat.mul_mod] at ho
    have hp2 : p % 2 = 0 ∨ p % 2 = 1 := by omega
    have he2 : dprod (S.erase p) % 2 = 0 ∨ dprod (S.erase p) % 2 = 1 := by omega
    rcases hp2 with h1 | h1 <;> rcases he2 with h2 | h2 <;> simp [h1, h2] at ho ⊢
  unfold csum
  change (∑ p ∈ S, dprod (S.erase p)) % 2 = S.card % 2
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h1]
  simp

theorem two_mem_forces_other_even {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2 : 2 ∈ P) : Even Q.card := by
  have h2Q : 2 ∉ Q := Finset.disjoint_left.mp (solution_disjoint hP hQ heq) h2
  have hoddQ : Odd (dprod Q) := dprod_odd_of_two_notMem hQ h2Q
  have hpar := csum_mod_two_of_odd hoddQ
  rw [(solution_structure hP hQ heq).2] at hpar
  have h2dvd : 2 ∣ dprod P := dvd_dprod h2
  have h0 : dprod P % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
  rw [h0] at hpar
  exact Nat.even_iff.mpr hpar.symm

theorem even_card_two_notMem_forces_two_mem_other {P Q : Finset ℕ}
    (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (heven : Even P.card) (h2 : 2 ∉ P) : 2 ∈ Q := by
  by_contra h2Q
  have hoddP : Odd (dprod P) := dprod_odd_of_two_notMem hP h2
  have hoddQ : Odd (dprod Q) := dprod_odd_of_two_notMem hQ h2Q
  have hpar := csum_mod_two_of_odd hoddP
  rw [(solution_structure hP hQ heq).1, Nat.odd_iff.mp hoddQ, Nat.even_iff.mp heven] at hpar
  omega

/-! ### Local Legendre condition and Global Mod-4 Law -/

theorem csum_mod_mem {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    csum S ≡ dprod (S.erase p) [MOD p] := by
  unfold csum
  change (∑ r ∈ S, dprod (S.erase r)) ≡ dprod (S.erase p) [MOD p]
  rw [← S.sum_erase_add (fun r => dprod (S.erase r)) hp]
  have hdvd : p ∣ ∑ r ∈ S.erase p, dprod (S.erase r) := by
    apply Finset.dvd_sum
    intro r hr
    exact dvd_dprod (mem_erase.mpr ⟨(mem_erase.mp hr).1.symm, hp⟩)
  obtain ⟨k, hk⟩ := hdvd
  rw [hk]
  exact Nat.ModEq.symm (by simp [Nat.ModEq, Nat.mul_add_mod_self_left])

theorem local_legendre {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) {p : ℕ} (hp : p ∈ P ∪ Q) (_hp2 : p ≠ 2) :
    jacobiSym (dprod ((P ∪ Q).erase p) : ℤ) p = 1 := by
  have hU : IsPrimeSet (P ∪ Q) := fun r hr => (Finset.mem_union.mp hr).elim (hP r) (hQ r)
  have hprime : p.Prime := hU p hp
  have hcsum := csum_union_eq hP hQ heq
  have hmod1 : csum (P ∪ Q) ≡ dprod ((P ∪ Q).erase p) [MOD p] := csum_mod_mem hp
  have hcop : Nat.Coprime (dprod ((P ∪ Q).erase p)) p := by
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨hne, hm⟩ := mem_erase.mp hr
    exact (Nat.coprime_primes (hU r hm) hprime).mpr hne
  have hsq : ∃ x : ℕ, dprod ((P ∪ Q).erase p) ≡ x ^ 2 [MOD p] := by
    rcases Finset.mem_union.mp hp with hpP | hpQ
    · refine ⟨dprod Q, ?_⟩
      have hdvd : p ∣ dprod P ^ 2 := dvd_pow (dvd_dprod hpP) (by norm_num)
      obtain ⟨k, hk⟩ := hdvd
      have h2 : csum (P ∪ Q) ≡ dprod Q ^ 2 [MOD p] := by
        rw [hcsum, hk]
        exact Nat.ModEq.symm (by simp [Nat.ModEq, Nat.mul_add_mod_self_left])
      exact hmod1.symm.trans h2
    · refine ⟨dprod P, ?_⟩
      have hdvd : p ∣ dprod Q ^ 2 := dvd_pow (dvd_dprod hpQ) (by norm_num)
      obtain ⟨k, hk⟩ := hdvd
      have h2 : csum (P ∪ Q) ≡ dprod P ^ 2 [MOD p] := by
        rw [hcsum, hk, add_comm]
        exact Nat.ModEq.symm (by simp [Nat.ModEq, Nat.mul_add_mod_self_left])
      exact hmod1.symm.trans h2
  obtain ⟨x, hx⟩ := hsq
  have hxZ : (dprod ((P ∪ Q).erase p) : ℤ) ≡ (x : ℤ) ^ 2 [ZMOD p] := by exact_mod_cast hx
  have hjac := jacobiSym.mod_left' hxZ
  have hx_cop : ((x : ℤ)).gcd p = 1 := by
    have hcopx : Nat.Coprime (x ^ 2) p := by
      have : Nat.gcd (dprod ((P ∪ Q).erase p)) p = Nat.gcd (x ^ 2) p := hx.gcd_eq
      rw [hcop.gcd_eq_one] at this
      exact this.symm
    have hcopx' : Nat.Coprime x p := (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) x p).mp hcopx
    simpa using hcopx'.gcd_eq_one
  rw [hjac, jacobiSym.sq_one' hx_cop]

/-- Product of `jacobiSym (∏ r ∈ O.erase p, r) p` over all `p ∈ O` equals
    `(-1) ^ (a * (a - 1) / 2)` where `a = #{p ∈ O : p % 4 = 3}`. -/
theorem jacobiSym_prod_left {ι : Type*} (s : Finset ι) (f : ι → ℤ) (b : ℕ) :
    jacobiSym (∏ i ∈ s, f i) b = ∏ i ∈ s, jacobiSym (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, jacobiSym.mul_left, ih]

theorem jacobiSym_prod_right {ι : Type*} (s : Finset ι) (a : ℤ) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    jacobiSym a (∏ i ∈ s, f i) = ∏ i ∈ s, jacobiSym a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_right]
  | insert x s hxs ih =>
    have hx : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs, jacobiSym.mul_right' a hx hprod, ih hs]

theorem prod_jacobi_self_odd {O : Finset ℕ} (hO : ∀ p ∈ O, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ O, jacobiSym (dprod (O.erase p) : ℤ) p =
      (-1 : ℤ) ^ ((O.filter (fun p => p % 4 = 3)).card *
                  ((O.filter (fun p => p % 4 = 3)).card - 1) / 2) := by
  induction O using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    have hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 := fun p hp => hO p (mem_insert_of_mem hp)
    have hq : q.Prime ∧ q ≠ 2 := hO q (mem_insert_self q s)
    have hq_odd : Odd q := hq.1.odd_of_ne_two hq.2
    rw [Finset.prod_insert hqs, Finset.erase_insert hqs]
    -- Split each `p ∈ s`: `(insert q s).erase p = insert q (s.erase p)`
    have hstep : ∀ p ∈ s,
        jacobiSym (dprod ((insert q s).erase p) : ℤ) p =
          jacobiSym (q : ℤ) p * jacobiSym (dprod (s.erase p) : ℤ) p := by
      intro p hp
      have hne : p ≠ q := fun h => hqs (h ▸ hp)
      have he : (insert q s).erase p = insert q (s.erase p) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hx, rfl | hs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hs⟩
        · rintro (rfl | ⟨hx, hs⟩)
          · exact ⟨hne.symm, Or.inl rfl⟩
          · exact ⟨hx, Or.inr hs⟩
      rw [he, dprod_insert (by simp [hqs]), Nat.cast_mul, jacobiSym.mul_left]
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, ih hs]
    -- Expand `jacobiSym (dprod s) q = ∏ p ∈ s, jacobiSym p q`
    have hprod_left : jacobiSym (dprod s : ℤ) q = ∏ p ∈ s, jacobiSym (p : ℤ) q := by
      unfold dprod; rw [Nat.cast_prod, jacobiSym_prod_left]
    rw [hprod_left, ← mul_assoc, ← Finset.prod_mul_distrib]
    -- Quadratic reciprocity for each `p ∈ s`!
    have hrec : ∀ p ∈ s, jacobiSym (p : ℤ) q * jacobiSym (q : ℤ) p =
        if q % 4 = 3 ∧ p % 4 = 3 then (-1 : ℤ) else 1 := by
      intro p hp
      have hp_odd : Odd p := (hs p hp).1.odd_of_ne_two (hs p hp).2
      have hqr := jacobiSym.quadratic_reciprocity hq_odd hp_odd
      -- `jacobiSym q p = (-1)^((q/2)*(p/2)) * jacobiSym p q`
      rw [hqr, ← mul_assoc, mul_comm (jacobiSym (p : ℤ) q), mul_assoc]
      have hcop : ((p : ℤ)).gcd q = 1 := by
        have hne : p ≠ q := fun h => hqs (h ▸ hp)
        simpa using ((Nat.coprime_primes (hs p hp).1 hq.1).mpr hne).gcd_eq_one
      have hsq1 : jacobiSym (p : ℤ) q * jacobiSym (p : ℤ) q = 1 := by
        rcases jacobiSym.eq_one_or_neg_one hcop with h | h <;> rw [h] <;> norm_num
      rw [hsq1, mul_one]
      have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
        have := Nat.odd_iff.mp hq_odd; omega
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
        have := Nat.odd_iff.mp hp_odd; omega
      rcases hq4 with hq1 | hq3 <;> rcases hp4 with hp1 | hp3
      · simp [hq1, hp1, Nat.even_iff.mpr (show (q / 2) % 2 = 0 by omega), pow_mul]
      · simp [hq1, hp3, Nat.even_iff.mpr (show (q / 2) % 2 = 0 by omega), pow_mul]
      · simp [hq3, hp1]
        have hev : Even (q / 2 * (p / 2)) := Even.mul_left (Nat.even_iff.mpr (by omega)) _
        exact hev.neg_one_pow
      · simp [hq3, hp3]
        have hodd : Odd (q / 2 * (p / 2)) :=
          Odd.mul (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
        exact hodd.neg_one_pow
    rw [Finset.prod_congr rfl hrec]
    set a := (s.filter (fun p => p % 4 = 3)).card with ha_def
    by_cases hq3 : q % 4 = 3
    · have hfilt : (insert q s).filter (fun p => p % 4 = 3) =
          insert q (s.filter (fun p => p % 4 = 3)) := by
        rw [Finset.filter_insert]; simp [hq3]
      have hcard : ((insert q s).filter (fun p => p % 4 = 3)).card = a + 1 := by
        rw [hfilt, Finset.card_insert_of_notMem (by simp [hqs]), ha_def]
      have hprod_neg : (∏ p ∈ s, if q % 4 = 3 ∧ p % 4 = 3 then (-1 : ℤ) else 1) =
          (-1 : ℤ) ^ a := by
        simp only [hq3, true_and]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [hprod_neg, hcard, ← pow_add]
      congr 1
      have harith : a + a * (a - 1) / 2 = (a + 1) * a / 2 := by
        cases a with
        | zero => simp
        | succ k =>
          have h1 : (k + 1) * k = 2 * ((k + 1) * k / 2) :=
            (Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd).symm
          have h2 : (k + 2) * (k + 1) = 2 * ((k + 2) * (k + 1) / 2) :=
            (Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 2)).two_dvd).symm
          have hlin : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          have hmul : 2 * ((k + 1) + (k + 1) * k / 2) = 2 * ((k + 2) * (k + 1) / 2) := by
            linarith
          have hdiv : (k + 1) + (k + 1) * k / 2 = (k + 2) * (k + 1) / 2 := by omega
          simpa using hdiv
      simpa using harith
    · have hfilt : (insert q s).filter (fun p => p % 4 = 3) =
          s.filter (fun p => p % 4 = 3) := by
        rw [Finset.filter_insert]; simp [hq3]
      simp [hq3, hfilt, ha_def]

theorem mod4_law_of_two_mem {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2 : 2 ∈ P ∪ Q) :
    ((P ∪ Q).filter (fun p => p % 4 = 1)).card % 4 = 2 := by
  have hU : IsPrimeSet (P ∪ Q) := fun r hr => (Finset.mem_union.mp hr).elim (hP r) (hQ r)
  set U := P ∪ Q
  set O := U.erase 2
  have hO_prime : ∀ p ∈ O, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨hU p (mem_of_mem_erase hp), (mem_erase.mp hp).1⟩
  have h2notO : 2 ∉ O := notMem_erase 2 U
  have hU_eq : U = insert 2 O := (insert_erase h2).symm
  -- Step 1: Multiply local Legendre over p ∈ O to get `jacobiSym 2 (dprod O) = (-1)^(a*(a-1)/2)`
  have hleg_prod : ∏ p ∈ O, jacobiSym (dprod (U.erase p) : ℤ) p = 1 :=
    Finset.prod_eq_one fun p hp =>
      local_legendre hP hQ heq (mem_of_mem_erase hp) (hO_prime p hp).2
  have hsplit_leg : ∀ p ∈ O,
      jacobiSym (dprod (U.erase p) : ℤ) p =
        jacobiSym 2 p * jacobiSym (dprod (O.erase p) : ℤ) p := by
    intro p hp
    have hne : p ≠ 2 := (hO_prime p hp).2
    have he : U.erase p = insert 2 (O.erase p) := by
      rw [hU_eq]
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hx, rfl | hO⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hO⟩
      · rintro (rfl | ⟨hx, hO⟩)
        · exact ⟨hne.symm, Or.inl rfl⟩
        · exact ⟨hx, Or.inr hO⟩
    rw [he, dprod_insert (by simp [h2notO]), Nat.cast_mul, jacobiSym.mul_left]
    simp
  rw [Finset.prod_congr rfl hsplit_leg, Finset.prod_mul_distrib,
      prod_jacobi_self_odd hO_prime] at hleg_prod
  have hjac2_prod : (∏ p ∈ O, jacobiSym (2 : ℤ) p) = jacobiSym 2 (dprod O) := by
    unfold dprod; exact (jacobiSym_prod_right O 2 id (fun p hp => (hO_prime p hp).1.ne_zero)).symm
  rw [hjac2_prod] at hleg_prod
  set a := (O.filter (fun p => p % 4 = 3)).card with ha_def
  set b := (O.filter (fun p => p % 4 = 1)).card with hb_def
  set v := dprod O with hv_def
  have hv_odd : Odd v := dprod_odd_of_two_notMem (fun p hp => (hO_prime p hp).1) h2notO
  -- From `jacobiSym 2 v * (-1)^(a*(a-1)/2) = 1`, get `jacobiSym 2 v = (-1)^(a*(a-1)/2)`
  have hjac2 : jacobiSym 2 v = (-1 : ℤ) ^ (a * (a - 1) / 2) := by
    have hsq : ((-1 : ℤ) ^ (a * (a - 1) / 2)) * ((-1 : ℤ) ^ (a * (a - 1) / 2)) = 1 := by
      rw [← pow_add, ← two_mul]; simp [pow_mul]
    calc jacobiSym 2 v = jacobiSym 2 v * (((-1 : ℤ) ^ (a * (a - 1) / 2)) *
            ((-1 : ℤ) ^ (a * (a - 1) / 2))) := by rw [hsq, mul_one]
      _ = (jacobiSym 2 v * (-1 : ℤ) ^ (a * (a - 1) / 2)) * (-1 : ℤ) ^ (a * (a - 1) / 2) := by ring
      _ = (-1 : ℤ) ^ (a * (a - 1) / 2) := by rw [hleg_prod, one_mul]
  -- Step 2: `v % 4` from `a % 2`, and `v % 8` from `jacobiSym 2 v = ZMod.χ₈ v`!
  have hv_mod4 : v % 4 = if a % 2 = 0 then 1 else 3 := by
    have hprod_z4 : (v : ZMod 4) = (-1 : ZMod 4) ^ a := by
      rw [hv_def]; unfold dprod; push_cast
      have hmem : ∀ p ∈ O, (p : ZMod 4) = if p % 4 = 3 then (-1 : ZMod 4) else 1 := by
        intro p hp
        have hp_odd : p % 2 = 1 := Nat.odd_iff.mp ((hO_prime p hp).1.odd_of_ne_two (hO_prime p hp).2)
        have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hmod with h1 | h3
        · simp [h1]
          have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
          rw [this, h1]; decide
        · simp [h3]
          have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
          rw [this, h3]; decide
      rw [Finset.prod_congr rfl hmem, Finset.prod_ite, Finset.prod_const,
          Finset.prod_const_one, mul_one]
    have hval := congrArg ZMod.val hprod_z4
    rw [ZMod.val_natCast] at hval
    rw [hval]
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hneg1sq : (-1 : ZMod 4) ^ 2 = 1 := by decide
    rcases ha2 with hev | hod
    · have : (-1 : ZMod 4) ^ a = 1 := by
        rw [show a = 2 * (a / 2) by omega, pow_mul, hneg1sq, one_pow]
      rw [this]; simp [hev]; decide
    · have : (-1 : ZMod 4) ^ a = -1 := by
        rw [show a = 2 * (a / 2) + 1 by omega, pow_succ, pow_mul, hneg1sq, one_pow, one_mul]
      have hne : a % 2 ≠ 0 := by omega
      rw [this]; simp [hne]
  have hchi8 : jacobiSym 2 v = ZMod.χ₈ v := jacobiSym.at_two hv_odd
  rw [hchi8, ZMod.χ₈_nat_eq_if_mod_eight] at hjac2
  -- Step 3: `csum U % 8 = 5`
  have hcsum8 : csum U % 8 = 5 := by
    rw [csum_union_eq hP hQ heq]
    have hd := solution_disjoint hP hQ heq
    have hsq2 : ∀ x : ℕ, x % 2 = 1 → (x * 2) ^ 2 % 8 = 4 := by
      intro x hx
      rw [show (x * 2) ^ 2 = 4 * x ^ 2 by ring, show (8 : ℕ) = 4 * 2 by rfl, Nat.mul_mod_mul_left]
      have : x ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hx]
      rw [this]
    have hsq1 : ∀ x : ℕ, x % 2 = 1 → x ^ 2 % 8 = 1 := by
      intro x hx
      have hm : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rcases hm with h | h | h | h <;> rw [Nat.pow_mod, h]
    rcases Finset.mem_union.mp h2 with h2P | h2Q
    · have h2Q : 2 ∉ Q := Finset.disjoint_left.mp hd h2P
      have hoddQ : dprod Q % 2 = 1 := Nat.odd_iff.mp (dprod_odd_of_two_notMem hQ h2Q)
      have hoddP' : dprod (P.erase 2) % 2 = 1 :=
        Nat.odd_iff.mp (dprod_odd_of_two_notMem (fun p hp => hP p (mem_of_mem_erase hp))
          (notMem_erase 2 P))
      have hP2 : dprod P = dprod (P.erase 2) * 2 := (dprod_erase_mul h2P).symm
      rw [hP2]
      have h1 := hsq2 (dprod (P.erase 2)) hoddP'
      have h2' := hsq1 (dprod Q) hoddQ
      omega
    · have h2P : 2 ∉ P := Finset.disjoint_right.mp hd h2Q
      have hoddP : dprod P % 2 = 1 := Nat.odd_iff.mp (dprod_odd_of_two_notMem hP h2P)
      have hoddQ' : dprod (Q.erase 2) % 2 = 1 :=
        Nat.odd_iff.mp (dprod_odd_of_two_notMem (fun q hq => hQ q (mem_of_mem_erase hq))
          (notMem_erase 2 Q))
      have hQ2 : dprod Q = dprod (Q.erase 2) * 2 := (dprod_erase_mul h2Q).symm
      rw [hQ2]
      have h1 := hsq2 (dprod (Q.erase 2)) hoddQ'
      have h2' := hsq1 (dprod P) hoddP
      omega
  -- Step 4: `csum U = 2 * csum O + v`, and `csum O ≡ v * (b + 3 * a) [MOD 4]`!
  have hcsum_split : csum U = 2 * csum O + v := by
    rw [hU_eq, csum_insert h2notO]
  have hcsumO_mod4 : (csum O : ZMod 4) = (v : ZMod 4) * ((b : ZMod 4) + 3 * (a : ZMod 4)) := by
    have hterm : ∀ p ∈ O, (dprod (O.erase p) : ZMod 4) = (v : ZMod 4) * (p : ZMod 4) := by
      intro p hp
      have hmul : (dprod (O.erase p) : ZMod 4) * (p : ZMod 4) = (v : ZMod 4) := by
        have hnat : dprod (O.erase p) * p = v := (dprod_erase_mul hp).trans hv_def.symm
        simpa [Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod 4)) hnat
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp ((hO_prime p hp).1.odd_of_ne_two (hO_prime p hp).2)
      have hp2 : (p : ZMod 4) * (p : ZMod 4) = 1 := by
        have hm : p % 4 = 1 ∨ p % 4 = 3 := by omega
        have hcast : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
        rcases hm with h1 | h3
        · rw [hcast, h1]; decide
        · rw [hcast, h3]; decide
      calc (dprod (O.erase p) : ZMod 4)
          = (dprod (O.erase p) : ZMod 4) * ((p : ZMod 4) * (p : ZMod 4)) := by rw [hp2, mul_one]
        _ = ((dprod (O.erase p) : ZMod 4) * (p : ZMod 4)) * (p : ZMod 4) := by ring
        _ = (v : ZMod 4) * (p : ZMod 4) := by rw [hmul]
    unfold csum
    change ((∑ p ∈ O, dprod (O.erase p) : ℕ) : ZMod 4) = _
    rw [Nat.cast_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hsum_split : ∑ p ∈ O, (p : ZMod 4) =
        ∑ p ∈ O, (if p % 4 = 1 then (1 : ZMod 4) else 3) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp ((hO_prime p hp).1.odd_of_ne_two (hO_prime p hp).2)
      have hm : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hcast : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
      rcases hm with h1 | h3
      · simp [h1]; rw [hcast, h1]; decide
      · simp [h3]; rw [hcast, h3]; decide
    rw [hsum_split, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hcompl : O.filter (fun p => ¬ p % 4 = 1) = O.filter (fun p => p % 4 = 3) := by
      ext p; simp only [mem_filter, and_congr_right_iff]
      intro hp
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp ((hO_prime p hp).1.odd_of_ne_two (hO_prime p hp).2)
      omega
    rw [hcompl, ← ha_def, ← hb_def]
    simp [nsmul_eq_mul, mul_comm]
  have hcsumO_nat : csum O % 4 = (v % 4 * (b % 4 + 3 * (a % 4))) % 4 := by
    have hval := congrArg ZMod.val hcsumO_mod4
    rw [ZMod.val_natCast] at hval
    have hval' : ((v : ZMod 4) * ((b : ZMod 4) + 3 * (a : ZMod 4))).val =
        (v % 4 * (b % 4 + 3 * (a % 4))) % 4 := by
      have : ((v : ZMod 4) * ((b : ZMod 4) + 3 * (a : ZMod 4))) =
          (((v % 4 * (b % 4 + 3 * (a % 4))) : ℕ) : ZMod 4) := by
        push_cast; simp [ZMod.natCast_mod]
      rw [this, ZMod.val_natCast]
    omega
  -- Step 5: Filter `U` for `p % 4 = 1` equals filter `O` for `p % 4 = 1` (since `2 % 4 = 2 ≠ 1`)
  have hb_eq : (U.filter (fun p => p % 4 = 1)).card = b := by
    rw [hb_def, hU_eq, Finset.filter_insert]; simp
  rw [hb_eq]
  -- Combine `hcsum8`, `hcsum_split`, `hcsumO_nat`, `hv_mod4`, and `hjac2` over the 4 cases of `a % 4`!
  have ha_cases : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hv_odd_mod : v % 2 = 1 := Nat.odd_iff.mp hv_odd
  have htri : (a * (a - 1) / 2) % 2 = if a % 4 = 0 ∨ a % 4 = 1 then 0 else 1 := by
    obtain ⟨k, hk⟩ : ∃ k, a = 4 * k + a % 4 := ⟨a / 4, (Nat.div_add_mod a 4).symm⟩
    rcases ha_cases with h | h | h | h
    · rw [h] at hk ⊢; simp only [true_or, ↓reduceIte]
      cases k with
      | zero => simp [hk]
      | succ m =>
        have h1 : a = 4 * m + 4 := by omega
        have h2 : a - 1 = 4 * m + 3 := by omega
        have hmul : a * (a - 1) = 4 * ((m + 1) * (4 * m + 3)) := by rw [h2, h1]; ring
        rw [hmul]; omega
    · rw [h] at hk ⊢; simp only [or_true, ↓reduceIte]
      have h1 : a = 4 * k + 1 := by omega
      have h2 : a - 1 = 4 * k := by omega
      have hmul : a * (a - 1) = 4 * (k * (4 * k + 1)) := by rw [h2, h1]; ring
      rw [hmul]; omega
    · rw [h] at hk ⊢; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte]
      have h1 : a = 4 * k + 2 := by omega
      have h2 : a - 1 = 4 * k + 1 := by omega
      have hmul : a * (a - 1) = 4 * (4 * k ^ 2 + 3 * k) + 2 := by rw [h2, h1]; ring
      rw [hmul]; omega
    · rw [h] at hk ⊢; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte]
      have h1 : a = 4 * k + 3 := by omega
      have h2 : a - 1 = 4 * k + 2 := by omega
      have hmul : a * (a - 1) = 4 * (4 * k ^ 2 + 5 * k + 1) + 2 := by rw [h2, h1]; ring
      rw [hmul]; omega
  have hpow : (-1 : ℤ) ^ (a * (a - 1) / 2) = if a % 4 = 0 ∨ a % 4 = 1 then 1 else -1 := by
    rcases ha_cases with h | h | h | h
    · simp only [h, true_or, ↓reduceIte]
      exact (Nat.even_iff.mpr (by rw [htri]; simp [h])).neg_one_pow
    · simp only [h, or_true, ↓reduceIte]
      exact (Nat.even_iff.mpr (by rw [htri]; simp [h])).neg_one_pow
    · simp only [h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte]
      exact (Nat.odd_iff.mpr (by rw [htri]; simp [h])).neg_one_pow
    · simp only [h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte]
      exact (Nat.odd_iff.mpr (by rw [htri]; simp [h])).neg_one_pow
  rw [hpow] at hjac2
  -- Extract `v % 8` in each of the 4 cases of `a % 4`, then `omega` solves `b % 4 = 2`!
  have ha2_eq : a % 2 = (a % 4) % 2 := by omega
  have hv4_eq : v % 4 = (v % 8) % 4 := by omega
  rw [ha2_eq, hv4_eq] at hv_mod4
  rw [hv4_eq] at hcsumO_nat
  rw [hv_odd_mod] at hjac2
  have hv8_cases : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
  rcases ha_cases with ha | ha | ha | ha <;>
    rcases hv8_cases with hv | hv | hv | hv <;>
    (rw [ha, hv] at hv_mod4 hcsumO_nat hjac2;
      first | (norm_num at hv_mod4; done) | (norm_num at hjac2; done) | omega)

end Erdos307

end
