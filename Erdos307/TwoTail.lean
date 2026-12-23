module

public import Erdos307.Basic

/-!
# Two-Tail + Mod-4 Law Core Exclusion (`Erdos307.TwoTail`)

Combines the global mod-4 law `((P ∪ Q).filter (· % 4 = 1)).card % 4 = 2` (for `2 ∈ P ∪ Q`,
credited to Bonfioli `prop:onemodfour` / `OneModFour.lean` and Phillips C57) with a port of
Yicheng Qiao's quadratic-reciprocity character `norm_character` at `L = d + k * u`
(`YichengQiao/erdos307-lean`, commit `658eb1e6`, which already covers both `k % 4 = 3` and
`k % 4 = 1`):

1. `twoTail_norm_character`: self-contained port of Qiao's `norm_character` for both `k % 4 = 3`
   and `k % 4 = 1`.
2. `erdos307_twoTail_mod4_exclusion`: combines `twoTail_norm_character` with the global mod-4 law
   into a unified core exclusion across both `k % 4 = 3` and `k % 4 = 1`.
3. `erdos307_twoTail_b1_mod4_ne_three`: 7-line height-independent exclusion of every core `S ∋ 2`
   with `(S.filter (· % 4 = 1)).card % 4 = 3`.
4. `erdos307_first59_twoTail_impossible`: 3-line pure-kernel exclusion of `first59Primes`
   without 113-digit Jacobi arithmetic.
-/

@[expose] public section

namespace Erdos307
open Finset

/-! ### Two-Tail + Mod-4 Law Core Exclusion (`k ≡ 3` and `k ≡ 1 mod 4`) -/

/-- Quadratic character extracted from `z^2 = k * u * v + d * (u + v)` at `L = d + k * u`
    (self-contained port of Qiao's `norm_character`, `YichengQiao/erdos307-lean` commit `658eb1e6`). -/
theorem twoTail_norm_character_thm {d k u v z : ℕ}
    (hd : Even d) (hk : Odd k) (hu : Odd u)
    (hdk : d.Coprime k) (hud : u.Coprime d)
    (hz : z ^ 2 = k * u * v + d * (u + v)) :
    (k % 4 = 3 → jacobiSym (d : ℤ) k = 1) ∧
    (k % 4 = 1 → jacobiSym (d : ℤ) k = ZMod.χ₄ (d + k * u : ℕ)) := by
  let L := d + k * u
  have hL : Odd L := hd.add_odd (hk.mul hu)
  have hkL : k.Coprime L := (Nat.coprime_add_mul_left_right k d u).mpr hdk.symm
  have huL : u.Coprime L := (Nat.coprime_add_mul_right_right u d k).mpr hud
  have hkL' : (-(k : ℤ)).gcd L = 1 := by simpa using hkL.gcd_eq_one
  have huL' : (u : ℤ).gcd L = 1 := by simpa using huL.gcd_eq_one
  have hz' : (z : ℤ) ^ 2 = (k : ℤ) * u * v + (d : ℤ) * (u + v) := by exact_mod_cast hz
  have hmod : (z : ℤ) ^ 2 ≡ -(k : ℤ) * (u : ℤ) ^ 2 [ZMOD L] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((u : ℤ) + v), ?_⟩
    dsimp [L]
    linear_combination -hz'
  have he := jacobiSym.mod_left' hmod
  rw [jacobiSym.pow_left, jacobiSym.mul_left, jacobiSym.sq_one' huL', mul_one] at he
  have hchar : jacobiSym (-(k : ℤ)) L = 1 := by
    rcases jacobiSym.eq_one_or_neg_one hkL' with h | h
    · exact h
    · nlinarith only [he, h, sq_nonneg (jacobiSym (z : ℤ) L)]
  have hr : (L : ℤ) ≡ (d : ℤ) [ZMOD k] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(u : ℤ), ?_⟩
    dsimp [L]; ring
  have hbase := jacobiSym.mod_left' hr
  constructor
  · intro h3
    rw [jacobiSym.neg _ hL, jacobiSym.quadratic_reciprocity hk hL] at hchar
    have hq3 : (-1 : ℤ) ^ (k / 2 * (L / 2)) = ZMod.χ₄ L := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      have hLodd : L % 2 = 1 := Nat.odd_iff.mp hL
      have hk2 : (k / 2) % 2 = 1 := by omega
      have hL4 : L % 4 = 1 ∨ L % 4 = 3 := by omega
      rcases hL4 with h | h
      · have hev : Even (k / 2 * (L / 2)) := Even.mul_left (Nat.even_iff.mpr (by omega)) _
        rw [hev.neg_one_pow]; simp [hLodd, h]
      · have hod : Odd (k / 2 * (L / 2)) := Odd.mul (Nat.odd_iff.mpr hk2) (Nat.odd_iff.mpr (by omega))
        rw [hod.neg_one_pow]; simp [hLodd, h]
    rw [hq3] at hchar
    have hchi_sq : ZMod.χ₄ L * ZMod.χ₄ L = 1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four, Nat.odd_iff.mp hL]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> norm_num
    have hmul : jacobiSym (L : ℤ) k = 1 := by
      have h1 : (ZMod.χ₄ L * ZMod.χ₄ L) * jacobiSym (L : ℤ) k = 1 := by
        rw [mul_assoc, hchar]
      rwa [hchi_sq, one_mul] at h1
    rwa [hbase] at hmul
  · intro h1
    rw [jacobiSym.neg _ hL, jacobiSym.quadratic_reciprocity_one_mod_four h1 hL, hbase] at hchar
    rw [ZMod.χ₄_nat_eq_if_mod_four, Nat.odd_iff.mp hL] at hchar ⊢
    split_ifs at hchar ⊢ <;> linarith

/-- Unified Two-Tail + Mod-4 Law Obstruction: combines `twoTail_norm_character` (port of Qiao's
    `norm_character`) with the global mod-4 law to constrain BOTH `k % 4 = 3` and `k % 4 = 1`
    cores `S` (containing `2`) with two arbitrary primes `u, v ∉ S`, at all heights. -/
theorem erdos307_twoTail_mod4_exclusion_thm {P Q S : Finset ℕ} {u v : ℕ}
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
                 (b1 % 2 = 1 → False)) := by
  have hall : ∀ p ∈ (S ∪ {u}) ∪ {v}, p.Prime := by
    intro p hp; rw [← hU] at hp; exact (mem_union.mp hp).elim (hP p) (hQ p)
  have hS : IsPrimeSet S := fun p hp => hall p (mem_union_left _ (mem_union_left _ hp))
  have hpu : u.Prime := hall u (by simp)
  have hpv : v.Prime := hall v (by simp)
  have hu_odd : Odd u := hpu.odd_of_ne_two fun e => hu (e ▸ h2)
  have hv_odd : Odd v := hpv.odd_of_ne_two fun e => hv (e ▸ h2)
  have hvc : v ∉ insert u S := by simp [hv, hne.symm]
  have hU_ins : P ∪ Q = insert v (insert u S) := by
    rw [hU]; ext p; simp; tauto
  have hps := plus_square hP hQ heq
  rw [hU_ins, csum_insert hvc, csum_insert hu, dprod_insert hvc, dprod_insert hu] at hps
  have hz : (dprod P + dprod Q) ^ 2 = (csum S + 2 * dprod S) * u * v + dprod S * (u + v) := by
    rw [← hps]; ring
  have hz_swap : (dprod P + dprod Q) ^ 2 = (csum S + 2 * dprod S) * v * u + dprod S * (v + u) := by
    linarith
  have hd_even : Even (dprod S) := even_iff_two_dvd.mpr (dvd_dprod h2)
  have hd_mod4 : dprod S % 4 = 2 := by
    have hsplit := dprod_erase_mul h2
    have hodd : Odd (dprod (S.erase 2)) :=
      dprod_odd_of_two_notMem (fun p hp => hS p (mem_of_mem_erase hp)) (notMem_erase 2 S)
    have h1 := Nat.odd_iff.mp hodd
    omega
  have hcsum_odd : Odd (csum S) := by
    have hsplit : csum S = 2 * csum (S.erase 2) + dprod (S.erase 2) := by
      have := csum_insert (notMem_erase 2 S)
      rwa [insert_erase h2] at this
    have hodd : Odd (dprod (S.erase 2)) :=
      dprod_odd_of_two_notMem (fun p hp => hS p (mem_of_mem_erase hp)) (notMem_erase 2 S)
    rw [hsplit]; exact (even_two_mul _).add_odd hodd
  have hk_odd : Odd (csum S + 2 * dprod S) := hcsum_odd.add_even (even_two_mul _)
  have hdk : (dprod S).Coprime (csum S + 2 * dprod S) := by
    have hc := coprime_dprod_csum hS
    simpa [add_comm] using (Nat.coprime_add_mul_right_right (dprod S) (csum S) 2).mpr hc
  have hud : u.Coprime (dprod S) :=
    Nat.coprime_prod_right_iff.mpr fun s hs => (Nat.coprime_primes hpu (hS s hs)).mpr fun e => hu (e ▸ hs)
  have hvd : v.Coprime (dprod S) :=
    Nat.coprime_prod_right_iff.mpr fun s hs => (Nat.coprime_primes hpv (hS s hs)).mpr fun e => hv (e ▸ hs)
  have hchar_u := twoTail_norm_character_thm hd_even hk_odd hu_odd hdk hud hz
  have hchar_v := twoTail_norm_character_thm hd_even hk_odd hv_odd hdk hvd hz_swap
  -- Global mod-4 law on `P ∪ Q = insert v (insert u S)`
  have h2U : 2 ∈ P ∪ Q := by rw [hU_ins]; simp [h2]
  have hmod4 := mod4_law_of_two_mem hP hQ heq h2U
  rw [hU_ins] at hmod4
  have hcard_filt : ((insert v (insert u S)).filter (fun p => p % 4 = 1)).card =
      (S.filter (fun p => p % 4 = 1)).card +
      (if u % 4 = 1 then 1 else 0) + (if v % 4 = 1 then 1 else 0) := by
    have hmem_v : v ∉ (insert u S).filter (fun p => p % 4 = 1) := by simp [hv, hne.symm]
    have hmem_u : u ∉ S.filter (fun p => p % 4 = 1) := by simp [hu]
    rw [Finset.filter_insert, Finset.filter_insert]
    by_cases hv1 : v % 4 = 1 <;> by_cases hu1 : u % 4 = 1 <;>
      simp only [hv1, hu1, ↓reduceIte]
    · rw [Finset.card_insert_of_notMem (by simp [hv, hne.symm]), Finset.card_insert_of_notMem hmem_u]
    · rw [Finset.card_insert_of_notMem (by simp [hv]), add_zero]
    · rw [Finset.card_insert_of_notMem hmem_u, add_zero]
    · simp
  rw [hcard_filt] at hmod4
  dsimp only
  refine ⟨hchar_u.1, fun hk1 => ?_⟩
  have hcu := hchar_u.2 hk1
  have hcv := hchar_v.2 hk1
  have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by have := Nat.odd_iff.mp hu_odd; omega
  have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by have := Nat.odd_iff.mp hv_odd; omega
  have hchi_eval : ∀ w : ℕ, (w % 4 = 1 ∨ w % 4 = 3) →
      ZMod.χ₄ (dprod S + (csum S + 2 * dprod S) * w : ℕ) = if w % 4 = 1 then -1 else 1 := by
    intro w hw
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    rcases hw with h1 | h3
    · have hm : (dprod S + (csum S + 2 * dprod S) * w) % 4 = 3 := by
        rw [Nat.add_mod, Nat.mul_mod, hd_mod4, hk1, h1]
      have ho : (dprod S + (csum S + 2 * dprod S) * w) % 2 = 1 := by omega
      simp [hm, ho, h1]
    · have hm : (dprod S + (csum S + 2 * dprod S) * w) % 4 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod, hd_mod4, hk1, h3]
      have ho : (dprod S + (csum S + 2 * dprod S) * w) % 2 = 1 := by omega
      simp [hm, ho, h3]
  rw [hchi_eval u hu4] at hcu
  rw [hchi_eval v hv4] at hcv
  rcases hu4 with hu1 | hu3 <;> rcases hv4 with hv1 | hv3
  · simp only [hu1, hv1, ↓reduceIte] at hcu hcv hmod4
    exact ⟨fun _ => hcu, fun h2' => by omega, fun hodd => by omega⟩
  · simp [hu1, hv3] at hcu hcv; omega
  · simp [hu3, hv1] at hcu hcv; omega
  · norm_num [hu3, hv3] at hcu hcv hmod4
    exact ⟨fun h0 => by omega, fun _ => hcu, fun hodd => by omega⟩

/-- **Universal Two-Tail Mod-4 Exclusion (`b1 % 4 = 3`):**
    If ANY finite prime core `S` contains `2` and has `(S.filter (· % 4 = 1)).card % 4 = 3`,
    then NO solution `(P, Q)` to Erdős Problem #307 can have `P ∪ Q = (S ∪ {u}) ∪ {v}`
    for ANY two primes `u, v ∉ S`, at ANY height!
    This 7-line structural theorem immediately eliminates every `b1 % 4 = 3` core
    (including `first59Primes = {p ≤ 277}`) with zero big-integer Jacobi evaluations. -/
theorem erdos307_twoTail_b1_mod4_ne_three_thm {P Q S : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hU : P ∪ Q = (S ∪ {u}) ∪ {v}) (h2 : 2 ∈ S)
    (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v)
    (hb3 : (S.filter (fun p => p % 4 = 1)).card % 4 = 3) : False := by
  have hU_ins : P ∪ Q = insert v (insert u S) := by rw [hU]; ext p; simp; tauto
  have h2U : 2 ∈ P ∪ Q := by rw [hU_ins]; simp [h2]
  have hmod4 := mod4_law_of_two_mem hP hQ heq h2U
  have hmem_u : u ∉ S.filter (fun p => p % 4 = 1) := by simp [hu]
  rw [hU_ins, Finset.filter_insert, Finset.filter_insert] at hmod4
  by_cases hv1 : v % 4 = 1 <;> by_cases hu1 : u % 4 = 1 <;>
    simp only [hv1, hu1, ↓reduceIte] at hmod4
  · rw [Finset.card_insert_of_notMem (by simp [hv, hne.symm]), Finset.card_insert_of_notMem hmem_u] at hmod4; omega
  · rw [Finset.card_insert_of_notMem (by simp [hv])] at hmod4; omega
  · rw [Finset.card_insert_of_notMem hmem_u] at hmod4; omega
  · omega

/-- Instant corollary subsuming Qiao's `First59.lean` in 3 lines without 113-digit Jacobi arithmetic. -/
def first59Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277]

theorem first59_mod4_three :
    2 ∈ first59Primes.toFinset ∧
    (first59Primes.toFinset.filter (fun p => p % 4 = 1)).card % 4 = 3 := by
  decide

theorem erdos307_first59_twoTail_impossible_thm {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hU : P ∪ Q = (first59Primes.toFinset ∪ {u}) ∪ {v})
    (hu : u ∉ first59Primes.toFinset) (hv : v ∉ first59Primes.toFinset) (hne : u ≠ v) : False :=
  erdos307_twoTail_b1_mod4_ne_three_thm hP hQ heq hU first59_mod4_three.1 hu hv hne first59_mod4_three.2

end Erdos307

end
