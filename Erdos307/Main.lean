module

public import Erdos307.Basic
public import Erdos307.PrimeBounds
public import Erdos307.FourOddSide
public import Erdos307.TwoTail

/-!
# Erdős Problem #307 — Narrowed Pure-Kernel Lean 4 Results (`Erdos307.Main`)

All theorems in this library are proved in 100% pure-kernel Lean 4 (zero `sorry`, zero `admit`,
zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only)
against the exact `FormalConjectures/ErdosProblems/307.lean` equation:
`1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)`.

The full Erdős Problem #307 conjecture remains **open**.

## Headline Pure-Kernel Theorems (Narrowed Frontier Scope)
1. `Erdos307.erdos307_four_odd_side_ge_145` (and symmetric form `erdos307_four_odd_side_ge_145_symm`,
   via `Erdos307.FourOddSide`):
   Unconditional pure-kernel barrier for a 4-prime odd side (`P.card = 4`, `2 ∉ P`):
   - `145 ≤ (P ∪ Q).card`
   - `141 ≤ Q.card`
   - `3 * 10 ^ 335 ≤ ∏ q ∈ Q, q`
   - `4 * 10 ^ 335 ≤ ∏ p ∈ P, p`
   - `10 ^ 671 ≤ ∏ r ∈ P ∪ Q, r`
   Strictly improves Bonfioli v1.78.4 (`giant_b` in `lean/Erdos307/Giant.lean`, sorry-free Lean 4
   `≥ 132`; also cited by Sancar's even 4-prime note `68`) from `132` to `145` and Phillips C116
   refereed (`142`, non-Lean) from `142` to `145`, unconditionally kernel-certifies Phillips'
   uncertified conditional `145` in pure-kernel Lean 4, and exceeds Ye & Tao's general 4-prime
   Lean 4 theorem (`four_force_68`) by +77 primes in the odd 4-prime regime.
2. `Erdos307.erdos307_twoTail_mod4_exclusion`, `Erdos307.erdos307_twoTail_b1_mod4_ne_three`,
   `Erdos307.erdos307_first59_twoTail_impossible`, and `Erdos307.erdos307_mod4_law` (via
   `Erdos307.TwoTail` and `Erdos307.Basic`):
   Combines the global mod-4 law `((P ∪ Q).filter (· % 4 = 1)).card % 4 = 2` (for `2 ∈ P ∪ Q`,
   credited to Bonfioli `prop:onemodfour` / `OneModFour.lean` and Phillips C57) with a port of
   Yicheng Qiao's `norm_character` (`YichengQiao/erdos307-lean`, commit `658eb1e6`, which already
   handles both `k % 4 = 3` and `k % 4 = 1`), yielding the unified mod-4-law core exclusion
   `erdos307_twoTail_mod4_exclusion`, a 7-line height-independent exclusion of all `b1 % 4 = 3`
   prime cores (`erdos307_twoTail_b1_mod4_ne_three`), and a 3-line pure-kernel exclusion of
   `first59Primes` (`erdos307_first59_twoTail_impossible`) with zero big-integer Jacobi arithmetic.
3. `Erdos307.erdos307_barrier_59`:
   Reproduces the upstream `FormalConjectures` `erdos_307.barrier` (`59 ≤ #(P ∪ Q)` and
   `(4 * 10 ^ 112 : ℚ) ≤ (∏ p ∈ P, (p : ℚ)) ^ 2`, originally due to Bonfioli) strictly to supply
   a kernel-checked upstream bridge into `FormalConjectures/ErdosProblems/307.lean`.
   It is NOT claimed as a new general barrier (the general frontier is `61 ≤ #(P ∪ Q)` by Qiao
   and `max ≥ 617`, `min prod > 9.35e62`, `AB > 10^126` by Ye & Tao).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Erdos307
open Finset

/-- Symmetric statement of `erdos307_four_odd_side_ge_145` when `Q` is the 4-prime odd side. -/
theorem erdos307_four_odd_side_ge_145_symm_thm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h4 : Q.card = 4) (h2notQ : 2 ∉ Q)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    145 ≤ (P ∪ Q).card ∧ 141 ≤ P.card ∧
    (3 * 10 ^ 335 : ℕ) ≤ ∏ p ∈ P, p ∧
    (4 * 10 ^ 335 : ℕ) ≤ ∏ q ∈ Q, q ∧
    (10 ^ 671 : ℕ) ≤ ∏ r ∈ P ∪ Q, r := by
  have h := erdos307_four_odd_side_ge_145_thm hQ hP h4 h2notQ (by rw [mul_comm]; exact heq)
  simpa only [Finset.union_comm] using h

/-- Global mod-4 law with explicit `FormalConjectures/ErdosProblems/307.lean` signature
    (originally due to Bonfioli `prop:onemodfour` / `OneModFour.lean` and Phillips C57). -/
theorem erdos307_mod4_law_thm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (h2 : 2 ∈ P ∪ Q) :
    ((P ∪ Q).filter (fun p => p % 4 = 1)).card % 4 = 2 :=
  mod4_law_of_two_mem hP hQ heq h2

/-! ### Upstream Bridge Helper (`erdos_307.barrier`, Bonfioli's 59-prime barrier) -/

def P35 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

def P36 : List ℕ := P35 ++ [151]

def listProd (L : List ℕ) : ℕ := L.foldl (· * ·) 1

theorem listProd_spec (L : List ℕ) (hnd : L.Nodup) : dprod L.toFinset = listProd L := by
  have hfold : ∀ (xs : List ℕ) (acc : ℕ), xs.Nodup →
      xs.foldl (· * ·) acc = acc * dprod xs.toFinset := by
    intro xs
    induction xs with
    | nil => intro acc _; simp [dprod]
    | cons p ps ih =>
      intro acc hnd'
      obtain ⟨hp_not, hnd_ps⟩ := List.nodup_cons.mp hnd'
      rw [List.foldl_cons, ih (acc * p) hnd_ps, List.toFinset_cons,
          dprod_insert (by rwa [List.mem_toFinset])]
      ring
  have h := hfold L 1 hnd
  rw [one_mul] at h
  exact h.symm

theorem barrier59_lists_ok :
    (P35.Nodup ∧ P35.length = 35 ∧ (∀ p ∈ P35, 0 < p ∧ p ≤ 149) ∧
      checkCovers P35 149 [] = true ∧ ceilWeightSum (10 ^ 6) P35 ≤ 1886528) ∧
    (P36.Nodup ∧ P36.length = 36 ∧ (∀ p ∈ P36, 0 < p ∧ p ≤ 151) ∧
      checkCovers P36 151 [] = true ∧ 2 * 10 ^ 56 ≤ listProd P36) ∧
    (first59Primes.Nodup ∧ first59Primes.length = 59 ∧ (∀ p ∈ first59Primes, 0 < p ∧ p ≤ 277) ∧
      checkCovers first59Primes 277 [] = true ∧ 877 * 10 ^ 110 ≤ listProd first59Primes) := by
  decide

/-- Pure-kernel reproduction of Bonfioli's upstream `erdos_307.barrier` (`59 ≤ #(P ∪ Q)` and
    `4 * 10 ^ 112 ≤ (∏ P)^2`), included strictly to supply a kernel-checked bridge to
    `FormalConjectures/ErdosProblems/307.lean`. -/
theorem erdos307_barrier_59_thm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) (_hQne : Q.Nonempty)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    59 ≤ #(P ∪ Q) ∧ (4 * 10 ^ 112 : ℚ) ≤ (∏ p ∈ P, (p : ℚ)) ^ 2 := by
  have hU59 : 59 ≤ (P ∪ Q).card := FourOdd.union_card_ge_59 hP hQ heq
  obtain ⟨⟨h35_nd, h35_len, h35_bd, h35_cov, h35_mass⟩,
          ⟨h36_nd, h36_len, h36_bd, h36_cov, h36_prod⟩,
          ⟨h59_nd, h59_len, h59_bd, h59_cov, h59_prod⟩⟩ := barrier59_lists_ok
  have hP_sq_nat : 4 * 10 ^ 112 ≤ (∏ p ∈ P, p) ^ 2 := by
    change 4 * 10 ^ 112 ≤ dprod P ^ 2
    by_cases hcardP : 36 ≤ P.card
    · have hcov36 := coversUpTo_of_check h36_cov
      have h1 : dprod P36.toFinset ≤ dprod P := by
        refine dprod_ge_of_prefix (M := 151) (by omega) ?_ ?_ ?_
        · intro p hp; exact (h36_bd p (List.mem_toFinset.mp hp)).2
        · intro p hp hpnot
          by_contra hlt'; push Not at hlt'
          exact hpnot (List.mem_toFinset.mpr (hcov36 p (hP p hp) (by omega) (by simp)))
        · rw [List.toFinset_card_of_nodup h36_nd, h36_len]; exact hcardP
      rw [listProd_spec P36 h36_nd] at h1
      have hP2 : 2 * 10 ^ 56 ≤ dprod P := h36_prod.trans h1
      have hsq : (2 * 10 ^ 56) ^ 2 ≤ dprod P ^ 2 := Nat.pow_le_pow_left hP2 2
      have heq_pow : (2 * 10 ^ 56 : ℕ) ^ 2 = 4 * 10 ^ 112 := by
        calc (2 * 10 ^ 56) ^ 2 = 4 * (10 ^ 56 * 10 ^ 56) := by ring
          _ = 4 * 10 ^ (56 + 56) := by rw [← pow_add]
          _ = 4 * 10 ^ 112 := rfl
      rwa [heq_pow] at hsq
    · push Not at hcardP
      have hle35 : P.card ≤ 35 := by omega
      have hcov35 := coversUpTo_of_check h35_cov
      have hP_rec : recipSum P ≤ 1886528 / 10 ^ 6 := by
        have h1 : recipSum P ≤ recipSum P35.toFinset := by
          refine recipSum_le_of_prefix (M := 149) ?_ ?_ ?_ ?_
          · intro p hp; exact (h35_bd p (List.mem_toFinset.mp hp)).2
          · intro p hp; exact (h35_bd p (List.mem_toFinset.mp hp)).1
          · intro p hp hpnot
            by_contra hlt'; push Not at hlt'
            exact hpnot (List.mem_toFinset.mpr (hcov35 p (hP p hp) (by omega) (by simp)))
          · rw [List.toFinset_card_of_nodup h35_nd, h35_len]; exact hle35
        have h2 := recipSum_le_of_ceilWeight (W := 10 ^ 6) (by norm_num)
          (fun p hp => (h35_bd p hp).1) h35_nd
        have h3 : (ceilWeightSum 1000000 P35 : ℚ) ≤ 1886528 := by exact_mod_cast h35_mass
        push_cast at h2; linarith
      have hQ_rec : (10 ^ 6 / 1886528 : ℚ) ≤ recipSum Q := by
        have heq' : 1 = recipSum P * recipSum Q := heq
        have hQ0 : 0 ≤ recipSum Q := recipSum_nonneg Q
        nlinarith [heq', hP_rec]
      have hcov59 := coversUpTo_of_check h59_cov
      have hU_pr : IsPrimeSet (P ∪ Q) := fun r hr => (Finset.mem_union.mp hr).elim (hP r) (hQ r)
      have hdU : 877 * 10 ^ 110 ≤ dprod (P ∪ Q) := by
        have h1 : dprod first59Primes.toFinset ≤ dprod (P ∪ Q) := by
          refine dprod_ge_of_prefix (M := 277) (by omega) ?_ ?_ ?_
          · intro p hp; exact (h59_bd p (List.mem_toFinset.mp hp)).2
          · intro p hp hpnot
            by_contra hlt'; push Not at hlt'
            exact hpnot (List.mem_toFinset.mpr (hcov59 p (hU_pr p hp) (by omega) (by simp)))
          · rw [List.toFinset_card_of_nodup h59_nd, h59_len]; exact hU59
        rw [listProd_spec first59Primes h59_nd] at h1
        exact h59_prod.trans h1
      have hdisj := solution_disjoint hP hQ heq
      have hd_union : dprod (P ∪ Q) = dprod P * dprod Q := by
        unfold dprod; exact Finset.prod_union hdisj
      have hstr := (solution_structure hP hQ heq).2
      have hmulQ := dprod_mul_recipSum hQ
      have hsq : ((dprod P : ℚ) ^ 2) = (dprod (P ∪ Q) : ℚ) * recipSum Q := by
        rw [hd_union, Nat.cast_mul]
        have hP_eq : (dprod P : ℚ) = (dprod Q : ℚ) * recipSum Q := by
          rw [hmulQ]; exact_mod_cast hstr.symm
        calc (dprod P : ℚ) ^ 2 = (dprod P : ℚ) * (dprod P : ℚ) := by ring
          _ = (dprod P : ℚ) * ((dprod Q : ℚ) * recipSum Q) := by rw [hP_eq]
          _ = (dprod P : ℚ) * (dprod Q : ℚ) * recipSum Q := by ring
      have hdU_q : ((877 * 10 ^ 110 : ℕ) : ℚ) ≤ (dprod (P ∪ Q) : ℚ) := by exact_mod_cast hdU
      have hmul_ge : (10 ^ 6 : ℚ) * (dprod (P ∪ Q) : ℚ) ≤ (1886528 : ℚ) * (dprod P : ℚ) ^ 2 := by
        rw [hsq]
        have hd0 : (0 : ℚ) ≤ dprod (P ∪ Q) := Nat.cast_nonneg _
        have : (10 ^ 6 : ℚ) ≤ 1886528 * recipSum Q := by linarith
        nlinarith
      have hnum : (1886528 : ℚ) * ((4 * 10 ^ 112 : ℕ) : ℚ) ≤
          (10 ^ 6 : ℚ) * ((877 * 10 ^ 110 : ℕ) : ℚ) := by
        push_cast
        have h1' : (1886528 * 400 : ℚ) * (10 : ℚ) ^ 110 ≤
            (877 * 10 ^ 6 : ℚ) * (10 : ℚ) ^ 110 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          norm_num
        linarith [show (1886528 : ℚ) * (4 * (10 : ℚ) ^ 112) =
                       (1886528 * 400 : ℚ) * (10 : ℚ) ^ 110 by ring,
                  show (10 : ℚ) ^ 6 * (877 * (10 : ℚ) ^ 110) =
                       (877 * 10 ^ 6 : ℚ) * (10 : ℚ) ^ 110 by ring]
      have hsq_q : ((4 * 10 ^ 112 : ℕ) : ℚ) ≤ (dprod P : ℚ) ^ 2 := by linarith
      exact_mod_cast hsq_q
  refine ⟨hU59, ?_⟩
  have hq : ((4 * 10 ^ 112 : ℕ) : ℚ) ≤ (((∏ p ∈ P, p) ^ 2 : ℕ) : ℚ) := by exact_mod_cast hP_sq_nat
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using hq

end Erdos307

end
