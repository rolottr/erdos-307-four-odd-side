module

public import Erdos307.Basic

/-!
# Reusable Monotonicity & Mass-Bound Utilities for Finite Sets of Primes

Provides pure-kernel utilities for bounding `recipSum S` and `dprod S` of an arbitrary
finite set of primes `S` against an explicit prefix `R` (e.g. the first `m` primes
avoiding a forbidden set `F`).
-/

@[expose] public section

namespace Erdos307
open Finset

/-- `CoversUpTo L B F` means every prime `p ≤ B` with `p ∉ F` belongs to `L`. -/
def CoversUpTo (L : List ℕ) (B : ℕ) (F : Finset ℕ) : Prop :=
  ∀ p, p.Prime → p ≤ B → p ∉ F → p ∈ L

/-- Decidable check for `CoversUpTo L B F`. -/
def checkCovers (L : List ℕ) (B : ℕ) (F : List ℕ) : Bool :=
  (List.range (B + 1)).all fun n =>
    !(decide (Nat.Prime n) && !(F.contains n)) || L.contains n

theorem coversUpTo_of_check {L : List ℕ} {B : ℕ} {F : List ℕ}
    (h : checkCovers L B F = true) : CoversUpTo L B F.toFinset := by
  intro p hp hle hnot
  have hmem : p ∈ List.range (B + 1) := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp h p hmem
  have hnotL : F.contains p = false := by
    by_contra hc
    have hct : F.contains p = true := by revert hc; cases F.contains p <;> simp
    exact hnot (List.mem_toFinset.mpr (List.contains_iff_mem.mp hct))
  have hdec : decide (Nat.Prime p) = true := decide_eq_true hp
  rw [hdec, hnotL] at h1
  simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or] at h1
  exact List.contains_iff_mem.mp h1

/-- If every element of `R` is in `(0, M]` and every element of `S \ R` is `≥ M`,
    and `S.card ≤ R.card`, then `recipSum S ≤ recipSum R`. -/
theorem recipSum_le_of_prefix {S R : Finset ℕ} {M : ℕ}
    (hRle : ∀ p ∈ R, p ≤ M) (hRpos : ∀ p ∈ R, 0 < p)
    (hSout : ∀ p ∈ S, p ∉ R → M ≤ p) (hcard : S.card ≤ R.card) :
    recipSum S ≤ recipSum R := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨r0, hr0⟩
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    simp [hS0, recipSum]
  have hMpos : (0 : ℚ) < M := by
    have : 0 < M := lt_of_lt_of_le (hRpos r0 hr0) (hRle r0 hr0)
    exact_mod_cast this
  have hdiff_card : (S \ R).card ≤ (R \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S R
    have h2 := Finset.card_sdiff_add_card_inter R S
    rw [Finset.inter_comm] at h2
    omega
  have hSsplit : recipSum S = recipSum (S \ R) + recipSum (S ∩ R) := by
    unfold recipSum
    rw [← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right)]
    congr 1; exact (Finset.sdiff_union_inter S R).symm
  have hRsplit : recipSum R = recipSum (R \ S) + recipSum (S ∩ R) := by
    unfold recipSum
    rw [Finset.inter_comm S R,
        ← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right)]
    congr 1; exact (Finset.sdiff_union_inter R S).symm
  have h1 : recipSum (S \ R) ≤ ((S \ R).card : ℚ) * (M : ℚ)⁻¹ := by
    unfold recipSum
    calc ∑ p ∈ S \ R, (p : ℚ)⁻¹
        ≤ ∑ _p ∈ S \ R, (M : ℚ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpS, hpR⟩ := Finset.mem_sdiff.mp hp
          exact inv_anti₀ hMpos (by exact_mod_cast hSout p hpS hpR)
      _ = ((S \ R).card : ℚ) * (M : ℚ)⁻¹ := by simp
  have h2 : ((R \ S).card : ℚ) * (M : ℚ)⁻¹ ≤ recipSum (R \ S) := by
    unfold recipSum
    calc ((R \ S).card : ℚ) * (M : ℚ)⁻¹
        = ∑ _p ∈ R \ S, (M : ℚ)⁻¹ := by simp
      _ ≤ ∑ p ∈ R \ S, (p : ℚ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpR : p ∈ R := (Finset.mem_sdiff.mp hp).1
          exact inv_anti₀ (by exact_mod_cast hRpos p hpR) (by exact_mod_cast hRle p hpR)
  have h3 : ((S \ R).card : ℚ) * (M : ℚ)⁻¹ ≤ ((R \ S).card : ℚ) * (M : ℚ)⁻¹ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff_card) (inv_nonneg.mpr hMpos.le)
  linarith

/-- If every element of `R` is `≤ M`, every element of `S \ R` is `≥ M` (with `1 ≤ M`),
    and `R.card ≤ S.card`, then `dprod R ≤ dprod S`. -/
theorem dprod_ge_of_prefix {S R : Finset ℕ} {M : ℕ}
    (hM1 : 1 ≤ M) (hRle : ∀ p ∈ R, p ≤ M)
    (hSout : ∀ p ∈ S, p ∉ R → M ≤ p) (hcard : R.card ≤ S.card) :
    dprod R ≤ dprod S := by
  have hdiff_card : (R \ S).card ≤ (S \ R).card := by
    have h1 := Finset.card_sdiff_add_card_inter S R
    have h2 := Finset.card_sdiff_add_card_inter R S
    rw [Finset.inter_comm] at h2
    omega
  have hSsplit : dprod S = dprod (S \ R) * dprod (S ∩ R) := by
    unfold dprod
    rw [← Finset.prod_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right)]
    congr 1; exact (Finset.sdiff_union_inter S R).symm
  have hRsplit : dprod R = dprod (R \ S) * dprod (S ∩ R) := by
    unfold dprod
    rw [Finset.inter_comm S R,
        ← Finset.prod_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right)]
    congr 1; exact (Finset.sdiff_union_inter R S).symm
  have h1 : dprod (R \ S) ≤ M ^ (R \ S).card := by
    unfold dprod
    calc ∏ p ∈ R \ S, p ≤ ∏ _p ∈ R \ S, M :=
          Finset.prod_le_prod fun p hp => hRle p (Finset.mem_sdiff.mp hp).1
      _ = M ^ (R \ S).card := by simp
  have h2 : M ^ (S \ R).card ≤ dprod (S \ R) := by
    unfold dprod
    calc M ^ (S \ R).card = ∏ _p ∈ S \ R, M := by simp
      _ ≤ ∏ p ∈ S \ R, p :=
          Finset.prod_le_prod fun p hp =>
            hSout p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
  have h3 : M ^ (R \ S).card ≤ M ^ (S \ R).card := Nat.pow_le_pow_right hM1 hdiff_card
  rw [hRsplit, hSsplit]
  exact Nat.mul_le_mul_right _ (h1.trans (h3.trans h2))

/-- Exact rational sum of a list of natural numbers' reciprocals, using integer scaling
    (or exact `Nat` numerator/denominator) for blazingly fast kernel checks. -/
def listRecipNumDen : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | p :: ps =>
    let (n, d) := listRecipNumDen ps
    let g := Nat.gcd (n * p + d) (d * p)
    ((n * p + d) / g, (d * p) / g)

/-- Ceiling-weight upper bound on `recipSum` of a list:
    `W * (∑ p ∈ L, (p:ℚ)⁻¹) ≤ ∑ p ∈ L, (W + p - 1) / p`. -/
def ceilWeightSum (W : ℕ) (L : List ℕ) : ℕ :=
  L.foldl (fun acc p => acc + (W + p - 1) / p) 0

theorem ceilWeight_spec {W p : ℕ} (hp : 0 < p) :
    (W : ℚ) * (p : ℚ)⁻¹ ≤ ((W + p - 1) / p : ℕ) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  have hnat : W ≤ ((W + p - 1) / p) * p := by
    have hdiv := Nat.div_add_mod (W + p - 1) p
    have hmod : (W + p - 1) % p < p := Nat.mod_lt _ hp
    have hcomm : p * ((W + p - 1) / p) = ((W + p - 1) / p) * p := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

theorem floorWeight_spec {W p : ℕ} (hp : 0 < p) :
    ((W / p : ℕ) : ℚ) ≤ (W : ℚ) * (p : ℚ)⁻¹ := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp
  rw [← div_eq_mul_inv, le_div_iff₀ hp0]
  have hnat : (W / p) * p ≤ W := Nat.div_mul_le_self W p
  exact_mod_cast hnat

theorem recipSum_le_of_ceilWeight {W : ℕ} {L : List ℕ} (_hW : 0 < W)
    (hpos : ∀ p ∈ L, 0 < p) (hnodup : L.Nodup) :
    (W : ℚ) * recipSum L.toFinset ≤ (ceilWeightSum W L : ℚ) := by
  have hfold : ∀ (init : ℕ) (xs : List ℕ),
      (∀ p ∈ xs, 0 < p) → xs.Nodup →
      (init : ℚ) + (W : ℚ) * recipSum xs.toFinset ≤
        ((xs.foldl (fun acc p => acc + (W + p - 1) / p) init : ℕ) : ℚ) := by
    intro init xs
    induction xs generalizing init with
    | nil => simp [recipSum]
    | cons p ps ih =>
      intro hps hnd
      obtain ⟨hp_not, hnd_ps⟩ := List.nodup_cons.mp hnd
      have hp0 : 0 < p := hps p (List.mem_cons_self ..)
      have hps0 : ∀ q ∈ ps, 0 < q := fun q hq => hps q (List.mem_cons_of_mem p hq)
      have hfin : (p :: ps).toFinset = insert p ps.toFinset := List.toFinset_cons
      have hp_not' : p ∉ ps.toFinset := by simpa using hp_not
      rw [hfin, recipSum_insert hp_not', mul_add, List.foldl_cons]
      have hstep := ceilWeight_spec (W := W) hp0
      have hih := ih (init + (W + p - 1) / p) hps0 hnd_ps
      push_cast at hih ⊢
      linarith
  simpa [ceilWeightSum] using hfold 0 L hpos hnodup

/-! ### Reusable `Finset` Decomposition Helpers -/

theorem recipSum_sdiff_add_inter (A B : Finset ℕ) :
    recipSum A = recipSum (A \ B) + recipSum (A ∩ B) := by
  unfold recipSum
  have hd : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  rw [← Finset.sum_union hd, Finset.sdiff_union_inter]

theorem dprod_sdiff_mul_inter (A B : Finset ℕ) :
    dprod A = dprod (A \ B) * dprod (A ∩ B) := by
  unfold dprod
  have hd : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  rw [← Finset.prod_union hd, Finset.sdiff_union_inter]

theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.filter_insert, Finset.filter_insert, Finset.card_insert_of_notMem has]
    by_cases hp : p a
    · have hna : a ∉ s.filter p := fun h => has (Finset.mem_filter.mp h).1
      simp only [hp, not_true_eq_false, ↓reduceIte, Finset.card_insert_of_notMem hna]
      omega
    · have hna : a ∉ s.filter (fun x => ¬ p x) := fun h => has (Finset.mem_filter.mp h).1
      simp only [hp, not_false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem hna]
      omega

/-! ### Kernel-Reducible Structural Modular Exponentiation & Legendre Evaluator -/

/-- Structural binary modular exponentiation (`base ^ exp % m`), 100% kernel-reducible in `decide`. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, m, acc =>
    if exp == 0 then acc
    else
      let acc' := if (exp &&& 1) == 1 then (acc * base) % m else acc
      powModAux fuel ((base * base) % m) (exp >>> 1) m acc'

def powMod (base exp m : ℕ) : ℕ :=
  powModAux 16 (base % m) exp m (1 % m)

/-- Kernel-reducible Legendre non-residue predicate (`jacobiSym a p = -1`) for odd primes `p < 2^16`. -/
def jacNegFast (a p : ℕ) : Bool :=
  powMod a (p / 2) p == p - 1

theorem and_one_eq_mod_two (n : ℕ) : (n &&& 1) = n % 2 := by
  have h1 : (1 : ℕ) = 2 ^ 1 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, pow_one]

theorem powModAux_spec : ∀ (fuel base exp m acc : ℕ),
    0 < m → acc % m = acc → exp < 2 ^ fuel →
    powModAux fuel base exp m acc = (acc * base ^ exp) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp m acc _ hacc hexp
    have he0 : exp = 0 := by simpa using hexp
    subst he0; simpa [powModAux] using hacc.symm
  | succ f ih =>
    intro base exp m acc hm hacc hexp
    simp only [powModAux]
    split_ifs with he0 hodd
    · have he : exp = 0 := beq_iff_eq.mp he0
      subst he; simpa using hacc.symm
    · have hmod1 : exp % 2 = 1 := by rw [← and_one_eq_mod_two]; exact beq_iff_eq.mp hodd
      have hsr : exp >>> 1 = exp / 2 := Nat.shiftRight_eq_div_pow exp 1
      have hlt : exp >>> 1 < 2 ^ f := by
        rw [hsr]
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hsq : (base * base % m) ^ (exp / 2) % m = (base ^ 2) ^ (exp / 2) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, sq]
      rw [ih _ _ m _ hm (Nat.mod_mod _ m) hlt, hsr]
      have hdecomp : exp = 2 * (exp / 2) + 1 := by omega
      rw [Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod]
      congr 1
      conv_rhs => rw [hdecomp, pow_add, pow_one, pow_mul]
      ring
    · have hmod0 : exp % 2 = 0 := by
        have hne : exp &&& 1 ≠ 1 := by intro h; exact hodd (beq_iff_eq.mpr h)
        rw [and_one_eq_mod_two] at hne; omega
      have hsr : exp >>> 1 = exp / 2 := Nat.shiftRight_eq_div_pow exp 1
      have hlt : exp >>> 1 < 2 ^ f := by
        rw [hsr]
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hsq : (base * base % m) ^ (exp / 2) % m = (base ^ 2) ^ (exp / 2) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, sq]
      rw [ih _ _ m _ hm hacc hlt, hsr]
      have hdecomp : exp = 2 * (exp / 2) := by omega
      rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
      congr 1
      conv_rhs => rw [hdecomp, pow_mul]

theorem powMod_spec {base exp m : ℕ} (hm : 0 < m) (hexp : exp < 2 ^ 16) :
    powMod base exp m = base ^ exp % m := by
  unfold powMod
  rw [powModAux_spec 16 (base % m) exp m (1 % m) hm (Nat.mod_mod 1 m) hexp]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

/-- Exact bridge: `jacNegFast a p = decide (jacobiSym (a : ℤ) p = -1)` for any odd prime `p < 2^16`. -/
theorem jacNegFast_eq_jacobiSym {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hplt : p < 2 ^ 16) :
    jacNegFast a p = decide (jacobiSym (a : ℤ) p = -1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow : powMod a (p / 2) p = a ^ (p / 2) % p := powMod_spec hp.pos (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hleg_eq : jacobiSym (a : ℤ) p = legendreSym p (a : ℤ) :=
    (jacobiSym.legendreSym.to_jacobiSym p (a : ℤ)).symm
  have hzeq : (jacobiSym (a : ℤ) p : ZMod p) = ((powMod a (p / 2) p : ℕ) : ZMod p) := by
    rw [hleg_eq, legendreSym.eq_pow, hpow]
    push_cast
    rw [ZMod.natCast_mod]
    push_cast; rfl
  have hval_rhs : (((powMod a (p / 2) p : ℕ) : ZMod p)).val = powMod a (p / 2) p :=
    ZMod.val_natCast_of_lt (by rw [hpow]; exact Nat.mod_lt _ hp.pos)
  have hval_neg1 : ((-1 : ZMod p)).val = p - 1 := by
    have h1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [← h1, ZMod.val_natCast_of_lt (by omega)]
  have hval_one : ((1 : ZMod p)).val = 1 := by
    have h1 : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [← h1, ZMod.val_natCast_of_lt (by omega)]
  have hval_eq := congrArg ZMod.val hzeq
  rw [hval_rhs] at hval_eq
  unfold jacNegFast
  by_cases hdvd : p ∣ a
  · have hzero : jacobiSym (a : ℤ) p = 0 := by
      rw [hleg_eq, legendreSym.eq_zero_iff]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) p).mpr (by exact_mod_cast hdvd)
    rw [hzero] at hval_eq ⊢
    simp only [Int.cast_zero, ZMod.val_zero] at hval_eq
    have hne : powMod a (p / 2) p ≠ p - 1 := by omega
    simp [hne]
  · have hcop : ((a : ℤ)).gcd p = 1 := by
      have : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hdvd).symm
      simpa using this.gcd_eq_one
    rcases jacobiSym.eq_one_or_neg_one hcop with h1 | hm1
    · rw [h1] at hval_eq ⊢
      simp only [Int.cast_one, hval_one] at hval_eq
      have hne : powMod a (p / 2) p ≠ p - 1 := by omega
      simp [hne]
    · rw [hm1] at hval_eq ⊢
      simp only [Int.cast_neg, Int.cast_one, hval_neg1] at hval_eq
      simp [hval_eq.symm]

end Erdos307

end
