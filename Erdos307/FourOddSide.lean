module

public import Erdos307.PrimeBounds

/-!
# Pure-Kernel Barrier for a Four-Prime Odd Side (`|P| = 4, 2 ∉ P`)

Proves unconditionally in pure-kernel Lean 4 (zero `sorry`, zero `native_decide`, zero external search):
If `P, Q` are finite sets of primes with `1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)`
and `P.card = 4` with `2 ∉ P`, then:
  * `145 ≤ (P ∪ Q).card`
  * `141 ≤ Q.card`
  * `3 * 10 ^ 335 ≤ ∏ q ∈ Q, q` and `4 * 10 ^ 335 ≤ ∏ p ∈ P, p` (hence `10 ^ 671 ≤ ∏ r ∈ P ∪ Q, r`)

Strictly improves Bonfioli v1.78.4 (`giant_b` in `lean/Erdos307/Giant.lean`, sorry-free Lean 4 `≥ 132`,
also cited by Sancar's even 4-prime note `68`) from `132` to `145` and Phillips (C116, Dec 13, 2026:
`142` refereed external, `145` uncertified conditional, zero Lean 4) from `142` to `145`,
unconditionally kernel-certifies `145` in pure-kernel Lean 4, and exceeds Ye & Tao's general 4-prime
Lean 4 theorem (`four_force_68`, Dec 20, 2026) by +77 primes in the odd 4-prime regime, via a pure 3-level
continued-fraction Diophantine cascade against the 138-prime reference set `R₁₃₈`.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Erdos307
open Finset

namespace FourOdd

/-! ### Exact fast list evaluators for `dprod` and `csum` -/

def listDN (L : List ℕ) : ℕ × ℕ :=
  L.foldl (fun acc p => (acc.1 * p, acc.2 * p + acc.1)) (1, 0)

theorem listDN_spec (L : List ℕ) (hnd : L.Nodup) :
    dprod L.toFinset = (listDN L).1 ∧ csum L.toFinset = (listDN L).2 := by
  have hfold : ∀ (xs : List ℕ) (acc : ℕ × ℕ), xs.Nodup →
      (xs.foldl (fun a p => (a.1 * p, a.2 * p + a.1)) acc).1 = acc.1 * dprod xs.toFinset ∧
      (xs.foldl (fun a p => (a.1 * p, a.2 * p + a.1)) acc).2 =
        acc.2 * dprod xs.toFinset + acc.1 * csum xs.toFinset := by
    intro xs
    induction xs with
    | nil => intro acc _; simp [dprod, csum]
    | cons p ps ih =>
      intro acc hnd'
      obtain ⟨hp_not, hnd_ps⟩ := List.nodup_cons.mp hnd'
      have hp_not' : p ∉ ps.toFinset := by simpa using hp_not
      rw [List.foldl_cons, List.toFinset_cons, dprod_insert hp_not', csum_insert hp_not']
      obtain ⟨h1, h2⟩ := ih (acc.1 * p, acc.2 * p + acc.1) hnd_ps
      refine ⟨?_, ?_⟩
      · rw [h1]; ring
      · rw [h2]; ring
  obtain ⟨h1, h2⟩ := hfold L (1, 0) hnd
  unfold listDN
  rw [h1, h2]
  simp

/-! ### Reference set `R₁₃₈` (first 138 primes avoiding `{3, 5, 7, 71}`) and exact constants -/

def R138 : List ℕ :=
  [2, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
   461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
   571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
   773, 787, 797, 809, 811, 821]

def outPrefix : List ℕ :=
  [823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
   929, 937, 941, 947, 953, 967, 971, 977, 983, 991]

def R141 : List ℕ := R138 ++ [823, 827, 829]

def D_R : ℕ :=
  33844436240571400633645252437658427332632569601727412901554885287008781888120380418310357058828484820398658166187344403766170625270855169337363386386695395656110693223570341969806639493356690197034752596168694136291346417691387304103065557943828430888631598927580065401864259823665470919060476414780272646506240339010002568664369632078

def N_R : ℕ :=
  50058238710570578865570043924819511635717582199678153822925437169844815319323771751130184581224963266005413057825913137358737498720333701072092337831770220376164386113429507265427778488870262902969585193146153735400636081527641708919259544357222264481929650157434104214575625887054595327639059010113130712598830190220527385459855090297

/-- Exact numerator `71 * N_R - 105 * D_R > 0` of `θ = 71 * recipSum R₁₃₈ - 105`. -/
def Θ_num : ℕ := 71 * N_R - 105 * D_R

theorem R138_basic :
    R138.Nodup ∧ R138.length = 138 ∧
    (∀ p ∈ R138, 0 < p ∧ p ≤ 821) ∧
    checkCovers R138 821 [3, 5, 7, 71] = true ∧
    listDN R138 = (D_R, N_R) ∧
    105 * D_R < 71 * N_R := by
  decide

theorem R138_prime : ∀ p ∈ R138, p.Prime := by decide

theorem dprod_R138 : dprod R138.toFinset = D_R :=
  (listDN_spec R138 R138_basic.1).1.trans (congrArg Prod.fst R138_basic.2.2.2.2.1)

theorem csum_R138 : csum R138.toFinset = N_R :=
  (listDN_spec R138 R138_basic.1).2.trans (congrArg Prod.snd R138_basic.2.2.2.2.1)

theorem recipSum_R138 : recipSum R138.toFinset = (N_R : ℚ) / (D_R : ℚ) := by
  have hpr : IsPrimeSet R138.toFinset := fun p hp => R138_prime p (List.mem_toFinset.mp hp)
  rw [recipSum_eq_div hpr, dprod_R138, csum_R138]

/-! ### Step 1: Elementary mass reduction (`|Q| ≤ 140 ∧ |P| = 4 ∧ 2 ∉ P ⇒ P = {3, 5, 7, g}`) -/

def first58Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271]

theorem first58_mass :
    first58Primes.Nodup ∧ first58Primes.length = 58 ∧
    (∀ p ∈ first58Primes, 0 < p ∧ p ≤ 271) ∧
    checkCovers first58Primes 271 [] = true ∧
    ceilWeightSum (10 ^ 6) first58Primes ≤ 1999000 := by
  decide

theorem union_card_ge_59 {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) : 59 ≤ (P ∪ Q).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hnd, hlen, hbd, hcov, hw⟩ := first58_mass
  have hcov' := coversUpTo_of_check hcov
  have hUprime : IsPrimeSet (P ∪ Q) := fun r hr => (Finset.mem_union.mp hr).elim (hP r) (hQ r)
  have h1 : recipSum (P ∪ Q) ≤ recipSum first58Primes.toFinset := by
    refine recipSum_le_of_prefix (M := 271) ?_ ?_ ?_ ?_
    · intro p hp; exact (hbd p (List.mem_toFinset.mp hp)).2
    · intro p hp; exact (hbd p (List.mem_toFinset.mp hp)).1
    · intro p hpU hpnot
      by_contra hle; push Not at hle
      exact hpnot (List.mem_toFinset.mpr (hcov' p (hUprime p hpU) (by omega) (by simp)))
    · rw [List.toFinset_card_of_nodup hnd, hlen]; omega
  have h2 := recipSum_le_of_ceilWeight (W := 10 ^ 6) (by norm_num) (fun p hp => (hbd p hp).1) hnd
  have hw' : (ceilWeightSum 1000000 first58Primes : ℚ) ≤ 1999000 := by exact_mod_cast hw
  have hgt := mass_union_gt_two hP hQ heq
  push_cast at h2; linarith

-- The 5 prefix lists of length 140 for killing all non-{3,5,7} triples A0.
-- Note: `first142All` contains the first 143 primes (up to 823) so filtering 3 primes still leaves 140 elements.
def first142All : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
   349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
   443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
   647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
   757, 761, 769, 773, 787, 797, 809, 811, 821, 823]

def L140_all : List ℕ := first142All.take 140
def L140_no3 : List ℕ := (first142All.filter (· ≠ 3)).take 140
def L140_no37 : List ℕ := (first142All.filter (fun p => p ≠ 3 && p ≠ 7)).take 140
def L140_no35 : List ℕ := (first142All.filter (fun p => p ≠ 3 && p ≠ 5)).take 140
def L140_no3511 : List ℕ :=
  (first142All.filter (fun p => p ≠ 3 && p ≠ 5 && p ≠ 11)).take 140

theorem mass140_tables :
    (L140_all.Nodup ∧ L140_all.length = 140 ∧ (∀ p ∈ L140_all, 0 < p ∧ p ≤ 809) ∧
      checkCovers L140_all 809 [] = true ∧ ceilWeightSum (10 ^ 6) L140_all ≤ 2170000) ∧
    (L140_no3.Nodup ∧ L140_no3.length = 140 ∧ (∀ p ∈ L140_no3, 0 < p ∧ p ≤ 811) ∧
      checkCovers L140_no3 811 [3] = true ∧ ceilWeightSum (10 ^ 6) L140_no3 ≤ 1840000) ∧
    (L140_no37.Nodup ∧ L140_no37.length = 140 ∧ (∀ p ∈ L140_no37, 0 < p ∧ p ≤ 821) ∧
      checkCovers L140_no37 821 [3, 7] = true ∧ ceilWeightSum (10 ^ 6) L140_no37 ≤ 1700000) ∧
    (L140_no35.Nodup ∧ L140_no35.length = 140 ∧ (∀ p ∈ L140_no35, 0 < p ∧ p ≤ 821) ∧
      checkCovers L140_no35 821 [3, 5] = true ∧ ceilWeightSum (10 ^ 6) L140_no35 ≤ 1638000) ∧
    (L140_no3511.Nodup ∧ L140_no3511.length = 140 ∧ (∀ p ∈ L140_no3511, 0 < p ∧ p ≤ 823) ∧
      checkCovers L140_no3511 823 [3, 5, 11] = true ∧
      ceilWeightSum (10 ^ 6) L140_no3511 ≤ 1550000) := by
  decide

theorem recipSum_bound_of_table {Q : Finset ℕ} {L F : List ℕ} {B cap : ℕ}
    (hQ : IsPrimeSet Q) (hcard : Q.card ≤ 140) (hdisj : ∀ f ∈ F, f ∉ Q)
    (htab : L.Nodup ∧ L.length = 140 ∧ (∀ p ∈ L, 0 < p ∧ p ≤ B) ∧
      checkCovers L B F = true ∧ ceilWeightSum (10 ^ 6) L ≤ cap) :
    recipSum Q ≤ (cap : ℚ) / 10 ^ 6 := by
  obtain ⟨hnd, hlen, hbd, hcov, hw⟩ := htab
  have hcov' := coversUpTo_of_check hcov
  have h1 : recipSum Q ≤ recipSum L.toFinset := by
    refine recipSum_le_of_prefix (M := B) ?_ ?_ ?_ ?_
    · intro p hp; exact (hbd p (List.mem_toFinset.mp hp)).2
    · intro p hp; exact (hbd p (List.mem_toFinset.mp hp)).1
    · intro p hpQ hpnot
      by_contra hlt; push Not at hlt
      have hnotF : p ∉ F.toFinset := by
        intro hf; exact hdisj p (List.mem_toFinset.mp hf) hpQ
      exact hpnot (List.mem_toFinset.mpr (hcov' p (hQ p hpQ) (by omega) hnotF))
    · rw [List.toFinset_card_of_nodup hnd, hlen]; exact hcard
  have h2 := recipSum_le_of_ceilWeight (W := 10 ^ 6) (by norm_num) (fun p hp => (hbd p hp).1) hnd
  have hw' : (ceilWeightSum 1000000 L : ℚ) ≤ cap := by exact_mod_cast hw
  push_cast at h2; linarith

/-- Any 3-element prime set `A0` with all elements odd and distinct from `{3, 5, 7}` forces
    `recipSum Q` to exceed the 140-prime ceiling! Hence `A0 = {3, 5, 7}`. -/
theorem force_A0_eq_357 {P Q : Finset ℕ}
    (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q)
    (h4 : P.card = 4) (h2notP : 2 ∉ P) (hQle : Q.card ≤ 140) :
    ∃ g ∈ P, P.erase g = {3, 5, 7} ∧
      (105 - 71 * recipSum Q) * (dprod Q : ℚ) = 11025 ∧
      3 ∉ Q ∧ 5 ∉ Q ∧ 7 ∉ Q ∧ 71 ∉ Q := by
  have hPne : P.Nonempty := (solution_nonempty heq).1
  set g := P.max' hPne with hg_def
  have hgP : g ∈ P := Finset.max'_mem P hPne
  set A0 := P.erase g with hA0_def
  have hA0_card : A0.card = 3 := by rw [hA0_def, Finset.card_erase_of_mem hgP, h4]
  have hA0_sub : A0 ⊆ P := Finset.erase_subset g P
  have hA0_prime : IsPrimeSet A0 := fun p hp => hP p (hA0_sub hp)
  have hg_not_A0 : g ∉ A0 := Finset.notMem_erase g P
  have hP_eq : P = insert g A0 := (Finset.insert_erase hgP).symm
  have hdisj := solution_disjoint hP hQ heq
  have h59 := union_card_ge_59 hP hQ heq
  have hQ55 : 55 ≤ Q.card := by
    have := Finset.card_union_of_disjoint hdisj; omega
  -- Step 1: `10^6 ≤ g` since `dprod Q = csum P` and `Q` has `≥ 55` primes (`≥ 24` primes `≥ 31`)
  have hg_big : 10 ^ 6 ≤ g := by
    by_contra hlt; push Not at hlt
    have hP_lt : ∀ p ∈ P, p < 10 ^ 6 := fun p hp =>
      lt_of_le_of_lt (Finset.le_max' P p hp) hlt
    have hA0_d : dprod A0 ≤ (10 ^ 6) ^ 3 := by
      unfold dprod
      calc ∏ p ∈ A0, p ≤ ∏ _p ∈ A0, 10 ^ 6 :=
            Finset.prod_le_prod fun p hp => (hP_lt p (hA0_sub hp)).le
        _ = (10 ^ 6) ^ 3 := by rw [Finset.prod_const, hA0_card]
    have hA0_c : csum A0 ≤ 3 * (10 ^ 6) ^ 2 := by
      unfold csum
      calc ∑ p ∈ A0, ∏ r ∈ A0.erase p, r
          ≤ ∑ _p ∈ A0, (10 ^ 6) ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hce : (A0.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, hA0_card]
            calc ∏ r ∈ A0.erase p, r ≤ ∏ _r ∈ A0.erase p, 10 ^ 6 :=
                  Finset.prod_le_prod fun r hr => (hP_lt r (hA0_sub (Finset.mem_of_mem_erase hr))).le
              _ = (10 ^ 6) ^ 2 := by rw [Finset.prod_const, hce]
        _ = 3 * (10 ^ 6) ^ 2 := by simp [hA0_card]
    have hDQ_ub : dprod Q ≤ 4 * 10 ^ 24 := by
      rw [← (solution_structure hP hQ heq).1, hP_eq, csum_insert hg_not_A0]
      nlinarith
    -- Lower bound `dprod Q ≥ 31^24 > 4 * 10^24`!
    have hQbig_card : 24 ≤ (Q.filter (fun q => 31 ≤ q)).card := by
      have hsmall : (Q.filter (fun q => q < 31)).card ≤ 31 := by
        calc (Q.filter (fun q => q < 31)).card
            ≤ (Finset.range 31).card := Finset.card_le_card fun q hq =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
          _ = 31 := Finset.card_range 31
      have hpart := card_filter_add_card_filter_not Q (fun q => q < 31)
      have hneg : Q.filter (fun q => ¬ q < 31) = Q.filter (fun q => 31 ≤ q) := by
        ext q; simp only [Finset.mem_filter, not_lt]
      rw [hneg] at hpart; omega
    have hDQ_lb : 31 ^ 24 ≤ dprod Q := by
      unfold dprod
      calc 31 ^ 24 ≤ 31 ^ (Q.filter (fun q => 31 ≤ q)).card := Nat.pow_le_pow_right (by norm_num) hQbig_card
        _ = ∏ _q ∈ Q.filter (fun q => 31 ≤ q), 31 := by simp
        _ ≤ ∏ q ∈ Q.filter (fun q => 31 ≤ q), q :=
            Finset.prod_le_prod fun q hq => (Finset.mem_filter.mp hq).2
        _ ≤ ∏ q ∈ Q, q :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ Q)
              fun q hq _ => (hQ q hq).one_lt.le
    norm_num at hDQ_lb hDQ_ub
    omega
  -- Helper: bound `recipSum P` from `recipSum A0` and `g ≥ 10^6`
  have hg_inv : (g : ℚ)⁻¹ ≤ (10 ^ 6 : ℚ)⁻¹ :=
    inv_anti₀ (by norm_num) (by exact_mod_cast hg_big)
  have hP_sum : recipSum P = (g : ℚ)⁻¹ + recipSum A0 := by
    rw [hP_eq, recipSum_insert hg_not_A0]
  -- Extract the 3 sorted elements of `A0`: `a1 < a2 < a3`
  obtain ⟨a1, a2, a3, h12, h13, h23, hA0_list⟩ :
      ∃ a1 a2 a3, a1 < a2 ∧ a2 < a3 ∧ a1 < a3 ∧ A0 = {a1, a2, a3} := by
    obtain ⟨x, y, z, hxy, hxz, hyz, hA0_xyz⟩ := Finset.card_eq_three.mp hA0_card
    rw [hA0_xyz]
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hyz with h3 | h3
    · exact ⟨x, y, z, h1, h3, h2, rfl⟩
    · exact ⟨x, z, y, h2, h3, h1, by ext u; simp; tauto⟩
    · omega
    · exact ⟨z, x, y, h2, h1, h3, by ext u; simp; tauto⟩
    · exact ⟨y, x, z, h1, h2, h3, by ext u; simp; tauto⟩
    · omega
    · exact ⟨y, z, x, h3, h2, h1, by ext u; simp; tauto⟩
    · exact ⟨z, y, x, h3, h1, h2, by ext u; simp; tauto⟩
  have ha1_p : a1.Prime := hA0_prime a1 (by simp [hA0_list])
  have ha2_p : a2.Prime := hA0_prime a2 (by simp [hA0_list])
  have ha3_p : a3.Prime := hA0_prime a3 (by simp [hA0_list])
  have ha1_ge3 : 3 ≤ a1 := by
    have h2 : a1 ≠ 2 := fun h => h2notP (hA0_sub (by simp [hA0_list, h]))
    have := ha1_p.two_le; omega
  have hA0_recip : recipSum A0 = (a1 : ℚ)⁻¹ + (a2 : ℚ)⁻¹ + (a3 : ℚ)⁻¹ := by
    rw [hA0_list, recipSum_insert (by simp; omega), recipSum_insert (by simp; omega)]
    unfold recipSum; simp; ring
  have hQ_nonneg : 0 ≤ recipSum Q := recipSum_nonneg Q
  have hP_pos : 0 < recipSum P := by
    by_contra h; push Not at h
    have : recipSum P * recipSum Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hQ_nonneg
    linarith
  -- Rule out every case where `(a1, a2, a3) ≠ (3, 5, 7)` using `mass140_tables`!
  have hkill : ∀ (u v : ℚ), recipSum P ≤ u → recipSum Q ≤ v → u * v < 1 → False := by
    intro u v hu hv huv
    have h1 : recipSum P * recipSum Q ≤ u * v :=
      mul_le_mul hu hv hQ_nonneg (le_trans hP_pos.le hu)
    linarith
  have ha1_eq3 : a1 = 3 := by
    by_contra hne3
    have ha1_5 : 5 ≤ a1 := by
      have : a1 ≠ 4 := fun h => by rw [h] at ha1_p; exact (by decide : ¬ Nat.Prime 4) ha1_p
      omega
    have ha2_7 : 7 ≤ a2 := by
      have : a2 ≠ 6 := fun h => by rw [h] at ha2_p; exact (by decide : ¬ Nat.Prime 6) ha2_p
      omega
    have ha3_11 : 11 ≤ a3 := by
      have h8 : a3 ≠ 8 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 8) ha3_p
      have h9 : a3 ≠ 9 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 9) ha3_p
      have h10 : a3 ≠ 10 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 10) ha3_p
      omega
    have hPu : recipSum P ≤ (5 : ℚ)⁻¹ + (7 : ℚ)⁻¹ + (11 : ℚ)⁻¹ + (10 ^ 6 : ℚ)⁻¹ := by
      have i1 : (a1 : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha1_5)
      have i2 : (a2 : ℚ)⁻¹ ≤ (7 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha2_7)
      have i3 : (a3 : ℚ)⁻¹ ≤ (11 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha3_11)
      linarith
    have hQv : recipSum Q ≤ 2170000 / 10 ^ 6 :=
      recipSum_bound_of_table hQ hQle (by simp) mass140_tables.1
    exact hkill _ _ hPu hQv (by norm_num)
  have h3notQ : 3 ∉ Q := Finset.disjoint_left.mp hdisj (hA0_sub (by simp [hA0_list, ha1_eq3]))
  have ha2_eq5 : a2 = 5 := by
    by_contra hne5
    have ha2_7 : 7 ≤ a2 := by
      have h4' : a2 ≠ 4 := fun h => by rw [h] at ha2_p; exact (by decide : ¬ Nat.Prime 4) ha2_p
      have h6' : a2 ≠ 6 := fun h => by rw [h] at ha2_p; exact (by decide : ¬ Nat.Prime 6) ha2_p
      omega
    by_cases ha2_eq7 : a2 = 7
    · have h7notQ : 7 ∉ Q := Finset.disjoint_left.mp hdisj (hA0_sub (by simp [hA0_list, ha2_eq7]))
      have ha3_11 : 11 ≤ a3 := by
        have h8 : a3 ≠ 8 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 8) ha3_p
        have h9 : a3 ≠ 9 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 9) ha3_p
        have h10 : a3 ≠ 10 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 10) ha3_p
        omega
      have hPu : recipSum P ≤ (3 : ℚ)⁻¹ + (7 : ℚ)⁻¹ + (11 : ℚ)⁻¹ + (10 ^ 6 : ℚ)⁻¹ := by
        have i3 : (a3 : ℚ)⁻¹ ≤ (11 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha3_11)
        rw [ha1_eq3, ha2_eq7] at hA0_recip; linarith
      have hQv : recipSum Q ≤ 1700000 / 10 ^ 6 :=
        recipSum_bound_of_table hQ hQle (by intro f hf; simp at hf; rcases hf with rfl | rfl <;> assumption)
          mass140_tables.2.2.1
      exact hkill _ _ hPu hQv (by norm_num)
    · have ha2_11 : 11 ≤ a2 := by
        have h8 : a2 ≠ 8 := fun h => by rw [h] at ha2_p; exact (by decide : ¬ Nat.Prime 8) ha2_p
        have h9 : a2 ≠ 9 := fun h => by rw [h] at ha2_p; exact (by decide : ¬ Nat.Prime 9) ha2_p
        have h10 : a2 ≠ 10 := fun h => by rw [h] at ha2_p; exact (by decide : ¬ Nat.Prime 10) ha2_p
        omega
      have ha3_13 : 13 ≤ a3 := by
        have h12' : a3 ≠ 12 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 12) ha3_p
        omega
      have hPu : recipSum P ≤ (3 : ℚ)⁻¹ + (11 : ℚ)⁻¹ + (13 : ℚ)⁻¹ + (10 ^ 6 : ℚ)⁻¹ := by
        have i2 : (a2 : ℚ)⁻¹ ≤ (11 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha2_11)
        have i3 : (a3 : ℚ)⁻¹ ≤ (13 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha3_13)
        rw [ha1_eq3] at hA0_recip; linarith
      have hQv : recipSum Q ≤ 1840000 / 10 ^ 6 :=
        recipSum_bound_of_table hQ hQle (by intro f hf; simp at hf; subst hf; exact h3notQ)
          mass140_tables.2.1
      exact hkill _ _ hPu hQv (by norm_num)
  have h5notQ : 5 ∉ Q := Finset.disjoint_left.mp hdisj (hA0_sub (by simp [hA0_list, ha2_eq5]))
  have ha3_eq7 : a3 = 7 := by
    by_contra hne7
    have ha3_11 : 11 ≤ a3 := by
      have h6' : a3 ≠ 6 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 6) ha3_p
      have h8 : a3 ≠ 8 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 8) ha3_p
      have h9 : a3 ≠ 9 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 9) ha3_p
      have h10 : a3 ≠ 10 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 10) ha3_p
      omega
    by_cases ha3_eq11 : a3 = 11
    · have h11notQ : 11 ∉ Q := Finset.disjoint_left.mp hdisj (hA0_sub (by simp [hA0_list, ha3_eq11]))
      have hPu : recipSum P ≤ (3 : ℚ)⁻¹ + (5 : ℚ)⁻¹ + (11 : ℚ)⁻¹ + (10 ^ 6 : ℚ)⁻¹ := by
        rw [ha1_eq3, ha2_eq5, ha3_eq11] at hA0_recip; linarith
      have hQv : recipSum Q ≤ 1550000 / 10 ^ 6 :=
        recipSum_bound_of_table hQ hQle
          (by intro f hf; simp at hf; rcases hf with rfl | rfl | rfl <;> assumption)
          mass140_tables.2.2.2.2
      exact hkill _ _ hPu hQv (by norm_num)
    · have ha3_13 : 13 ≤ a3 := by
        have h12' : a3 ≠ 12 := fun h => by rw [h] at ha3_p; exact (by decide : ¬ Nat.Prime 12) ha3_p
        omega
      have hPu : recipSum P ≤ (3 : ℚ)⁻¹ + (5 : ℚ)⁻¹ + (13 : ℚ)⁻¹ + (10 ^ 6 : ℚ)⁻¹ := by
        have i3 : (a3 : ℚ)⁻¹ ≤ (13 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast ha3_13)
        rw [ha1_eq3, ha2_eq5] at hA0_recip; linarith
      have hQv : recipSum Q ≤ 1638000 / 10 ^ 6 :=
        recipSum_bound_of_table hQ hQle
          (by intro f hf; simp at hf; rcases hf with rfl | rfl <;> assumption)
          mass140_tables.2.2.2.1
      exact hkill _ _ hPu hQv (by norm_num)
  have hA0_357 : A0 = {3, 5, 7} := by rw [hA0_list, ha1_eq3, ha2_eq5, ha3_eq7]
  have h7notQ : 7 ∉ Q := Finset.disjoint_left.mp hdisj (hA0_sub (by simp [hA0_357]))
  obtain ⟨hNP, hNQ⟩ := solution_structure hP hQ heq
  have hdA0 : dprod A0 = 105 := by rw [hA0_357]; decide
  have hcA0 : csum A0 = 71 := by rw [hA0_357]; decide
  have hDQ_eq : dprod Q = 71 * g + 105 := by
    rw [← hNP, hP_eq, csum_insert hg_not_A0, hcA0, hdA0]; ring
  have hNQ_eq : csum Q = 105 * g := by
    rw [hNQ, hP_eq, dprod_insert hg_not_A0, hdA0]; ring
  have h71notQ : 71 ∉ Q := by
    intro h71
    have hdvd : 71 ∣ 71 * g + 105 := hDQ_eq ▸ dvd_dprod h71
    omega
  have heqQ : (105 - 71 * recipSum Q) * (dprod Q : ℚ) = 11025 := by
    have hmul := dprod_mul_recipSum hQ
    have hDQ_q : (dprod Q : ℚ) = 71 * (g : ℚ) + 105 := by exact_mod_cast hDQ_eq
    have hNQ_q : (csum Q : ℚ) = 105 * (g : ℚ) := by exact_mod_cast hNQ_eq
    calc (105 - 71 * recipSum Q) * (dprod Q : ℚ)
        = 105 * (dprod Q : ℚ) - 71 * ((dprod Q : ℚ) * recipSum Q) := by ring
      _ = 105 * (71 * (g : ℚ) + 105) - 71 * (105 * (g : ℚ)) := by rw [hmul, hDQ_q, hNQ_q]
      _ = 11025 := by ring
  exact ⟨g, hgP, hA0_357, heqQ, h3notQ, h5notQ, h7notQ, h71notQ⟩

/-! ### Step 2: Master Continued-Fraction Elimination Lemma `cf_kill` -/

theorem prod_balance (R W : Finset ℕ) :
    dprod R * (dprod (R \ W) * dprod (W \ R)) = dprod W * dprod (R \ W) ^ 2 := by
  have hR : dprod R = dprod (R \ W) * dprod (R ∩ W) := dprod_sdiff_mul_inter R W
  have hW : dprod W = dprod (W \ R) * dprod (R ∩ W) := by
    rw [Finset.inter_comm R W]; exact dprod_sdiff_mul_inter W R
  rw [hR, hW]; ring

/-- Single-shot Diophantine contradiction using an explicit integer convergent `(p, q)` of
    `θ = (71 * N_R - 105 * D_R) / D_R`. All checks reduce to one pure-kernel `Nat` inequality! -/
theorem cf_kill {Q W : Finset ℕ} {r Z H_max T_max p q : ℕ}
    (hQ : IsPrimeSet Q) (hWQ : W ⊆ Q)
    (heqQ : (105 - 71 * recipSum Q) * (dprod Q : ℚ) = 11025)
    (hr : (Q \ W).card ≤ r) (hZpos : 0 < Z) (hZ : ∀ z ∈ Q \ W, Z ≤ z)
    (hH : dprod (R138.toFinset \ W) ≤ H_max)
    (hT : dprod (R138.toFinset \ W) * dprod (W \ R138.toFinset) ≤ T_max)
    (hTq : T_max < q) (hcop : Nat.Coprime p q)
    (hcert : T_max * Int.natAbs ((q : ℤ) * Θ_num - (p : ℤ) * D_R) * Z +
             q * (11025 * H_max ^ 2 * Z + 71 * T_max * r * D_R) < D_R * Z) :
    False := by
  set R := R138.toFinset with hR_def
  have hRprime : IsPrimeSet R := fun x hx => R138_prime x (List.mem_toFinset.mp hx)
  have hWprime : IsPrimeSet W := fun x hx => hQ x (hWQ hx)
  set h := dprod (R \ W) with hh_def
  set t := h * dprod (W \ R) with ht_def
  have hh_pos : 0 < h := dprod_pos fun x hx => hRprime x (Finset.mem_sdiff.mp hx).1
  have ht_pos : 0 < t := Nat.mul_pos hh_pos (dprod_pos fun x hx => hWprime x (Finset.mem_sdiff.mp hx).1)
  have hDR_pos : 0 < D_R := by rw [← dprod_R138]; exact dprod_pos hRprime
  -- Integer `m = 71 * t * (recipSum R - recipSum W)`
  have hRW_split : recipSum R - recipSum W = recipSum (R \ W) - recipSum (W \ R) := by
    have h1 : recipSum R = recipSum (R \ W) + recipSum (R ∩ W) := recipSum_sdiff_add_inter R W
    have h2 : recipSum W = recipSum (W \ R) + recipSum (R ∩ W) := by
      rw [Finset.inter_comm R W]; exact recipSum_sdiff_add_inter W R
    linarith
  set m : ℤ := 71 * ((csum (R \ W) : ℤ) * dprod (W \ R) - (h : ℤ) * csum (W \ R)) with hm_def
  have hm_eq : (m : ℚ) = 71 * (t : ℚ) * (recipSum R - recipSum W) := by
    have h1 := dprod_mul_recipSum (S := R \ W) (fun x hx => hRprime x (Finset.mem_sdiff.mp hx).1)
    have h2 := dprod_mul_recipSum (S := W \ R) (fun x hx => hWprime x (Finset.mem_sdiff.mp hx).1)
    rw [hm_def, hRW_split, ht_def, hh_def]
    push_cast
    rw [← h1, ← h2]
    ring
  -- Non-vanishing of `q * m - t * p`: since `Coprime p q` and `0 < t ≤ T_max < q`!
  have hne : (q : ℤ) * m - (t : ℤ) * p ≠ 0 := by
    intro h0
    have heq_int : (q : ℤ) * m = (t : ℤ) * p := sub_eq_zero.mp h0
    have hdvdZ : (q : ℤ) ∣ (t : ℤ) * p := ⟨m, heq_int.symm⟩
    have hdvdN : q ∣ t * p := by exact_mod_cast hdvdZ
    have hqt : q ∣ t := hcop.symm.dvd_of_dvd_mul_right hdvdN
    have hle : q ≤ t := Nat.le_of_dvd ht_pos hqt
    omega
  have h1_le : (1 : ℚ) ≤ |((q : ℤ) * m - (t : ℤ) * p : ℚ)| := by
    have habs : (1 : ℤ) ≤ |(q : ℤ) * m - (t : ℤ) * p| := Int.one_le_abs hne
    exact_mod_cast habs
  -- Express `q * m - t * p` in terms of `q * θ - p`, `105 - 71 * recipSum Q`, and `recipSum (Q \ W)`
  have hQW_sum : recipSum Q - recipSum W = recipSum (Q \ W) := by
    have h1 : recipSum Q = recipSum (Q \ W) + recipSum W := by
      unfold recipSum
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hWQ]
    linarith
  have hΘ_eq : (71 : ℚ) * recipSum R - 105 = (Θ_num : ℚ) / (D_R : ℚ) := by
    rw [hR_def, recipSum_R138, Θ_num]
    have hDR0 : (D_R : ℚ) ≠ 0 := by exact_mod_cast hDR_pos.ne'
    have hlt := R138_basic.2.2.2.2.2
    rw [Nat.cast_sub hlt.le]; push_cast; field_simp
  have hident : ((q : ℤ) * m - (t : ℤ) * p : ℚ) =
      (t : ℚ) * (((q : ℤ) * Θ_num - (p : ℤ) * D_R : ℚ) / (D_R : ℚ)) +
      (q : ℚ) * ((t : ℚ) * (105 - 71 * recipSum Q) + 71 * (t : ℚ) * recipSum (Q \ W)) := by
    push_cast
    rw [hm_eq]
    have hDR0 : (D_R : ℚ) ≠ 0 := by exact_mod_cast hDR_pos.ne'
    have h1 : (q : ℚ) * ((Θ_num : ℚ) / (D_R : ℚ)) - (p : ℚ) =
        ((q : ℚ) * (Θ_num : ℚ) - (p : ℚ) * (D_R : ℚ)) / (D_R : ℚ) := by field_simp
    rw [← h1, ← hΘ_eq, ← hQW_sum]
    ring
  -- Bound each piece cleanly
  have hDR_q : (0 : ℚ) < D_R := by exact_mod_cast hDR_pos
  have hZ_q : (0 : ℚ) < Z := by exact_mod_cast hZpos
  have hDQ_pos : (0 : ℚ) < dprod Q := dprod_pos_rat hQ
  have hDW_le_DQ : dprod W ≤ dprod Q := by
    unfold dprod
    exact Finset.prod_le_prod_of_subset_of_one_le hWQ fun x hx _ => (hQ x hx).one_lt.le
  have hgap_bound : (t : ℚ) * (105 - 71 * recipSum Q) ≤ 11025 * (H_max : ℚ) ^ 2 / (D_R : ℚ) := by
    have hgap : 105 - 71 * recipSum Q = 11025 / (dprod Q : ℚ) :=
      (eq_div_iff hDQ_pos.ne').mpr heqQ
    rw [hgap]
    have hbal : (D_R : ℚ) * (t : ℚ) = (dprod W : ℚ) * (h : ℚ) ^ 2 := by
      have := prod_balance R W
      rw [hR_def, dprod_R138] at this
      exact_mod_cast this
    have ht_div : (t : ℚ) / (dprod Q : ℚ) ≤ (h : ℚ) ^ 2 / (D_R : ℚ) := by
      rw [div_le_div_iff₀ hDQ_pos hDR_q]
      have hDW_q : (dprod W : ℚ) ≤ (dprod Q : ℚ) := by exact_mod_cast hDW_le_DQ
      nlinarith [sq_nonneg (h : ℚ)]
    have hh_q : (h : ℚ) ^ 2 ≤ (H_max : ℚ) ^ 2 := by
      have : h ^ 2 ≤ H_max ^ 2 := Nat.pow_le_pow_left hH 2
      exact_mod_cast this
    calc (t : ℚ) * (11025 / (dprod Q : ℚ))
        = 11025 * ((t : ℚ) / (dprod Q : ℚ)) := by ring
      _ ≤ 11025 * ((h : ℚ) ^ 2 / (D_R : ℚ)) := by linarith
      _ ≤ 11025 * ((H_max : ℚ) ^ 2 / (D_R : ℚ)) := by
          gcongr
      _ = 11025 * (H_max : ℚ) ^ 2 / (D_R : ℚ) := by ring
  have hgap_nonneg : 0 ≤ (t : ℚ) * (105 - 71 * recipSum Q) := by
    have hgap : 105 - 71 * recipSum Q = 11025 / (dprod Q : ℚ) :=
      (eq_div_iff hDQ_pos.ne').mpr heqQ
    rw [hgap]; positivity
  have htail_bound : recipSum (Q \ W) ≤ (r : ℚ) / (Z : ℚ) := by
    unfold recipSum
    calc ∑ z ∈ Q \ W, (z : ℚ)⁻¹
        ≤ ∑ _z ∈ Q \ W, (Z : ℚ)⁻¹ := Finset.sum_le_sum fun z hz =>
          inv_anti₀ hZ_q (by exact_mod_cast hZ z hz)
      _ = ((Q \ W).card : ℚ) * (Z : ℚ)⁻¹ := by simp
      _ ≤ (r : ℚ) * (Z : ℚ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (inv_nonneg.mpr hZ_q.le)
      _ = (r : ℚ) / (Z : ℚ) := div_eq_mul_inv _ _ |>.symm
  have htail_nonneg : 0 ≤ recipSum (Q \ W) := recipSum_nonneg (Q \ W)
  have ht_q : (t : ℚ) ≤ (T_max : ℚ) := by exact_mod_cast hT
  have herr_abs : |((q : ℤ) * Θ_num - (p : ℤ) * D_R : ℚ)| =
      (Int.natAbs ((q : ℤ) * Θ_num - (p : ℤ) * D_R) : ℚ) := by
    set d : ℤ := (q : ℤ) * Θ_num - (p : ℤ) * D_R
    have hcast : ((q : ℤ) * Θ_num - (p : ℤ) * D_R : ℚ) = (d : ℚ) := by push_cast [d]; rfl
    rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have htri : |((q : ℤ) * m - (t : ℤ) * p : ℚ)| ≤
      (T_max : ℚ) * (Int.natAbs ((q : ℤ) * Θ_num - (p : ℤ) * D_R) : ℚ) / (D_R : ℚ) +
      (q : ℚ) * (11025 * (H_max : ℚ) ^ 2 / (D_R : ℚ) + 71 * (T_max : ℚ) * (r : ℚ) / (Z : ℚ)) := by
    rw [hident]
    have htri1 := abs_add_le
      ((t : ℚ) * (((q : ℤ) * Θ_num - (p : ℤ) * D_R : ℚ) / (D_R : ℚ)))
      ((q : ℚ) * ((t : ℚ) * (105 - 71 * recipSum Q) + 71 * (t : ℚ) * recipSum (Q \ W)))
    have hterm1 : |(t : ℚ) * (((q : ℤ) * Θ_num - (p : ℤ) * D_R : ℚ) / (D_R : ℚ))| ≤
        (T_max : ℚ) * (Int.natAbs ((q : ℤ) * Θ_num - (p : ℤ) * D_R) : ℚ) / (D_R : ℚ) := by
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ t),
          abs_of_pos hDR_q, herr_abs, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right ht_q (by positivity)
    have hterm2 : |(q : ℚ) * ((t : ℚ) * (105 - 71 * recipSum Q) + 71 * (t : ℚ) * recipSum (Q \ W))| ≤
        (q : ℚ) * (11025 * (H_max : ℚ) ^ 2 / (D_R : ℚ) + 71 * (T_max : ℚ) * (r : ℚ) / (Z : ℚ)) := by
      rw [abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h71 : 71 * (t : ℚ) * recipSum (Q \ W) ≤ 71 * (T_max : ℚ) * (r : ℚ) / (Z : ℚ) := by
        calc 71 * (t : ℚ) * recipSum (Q \ W)
            ≤ 71 * (T_max : ℚ) * ((r : ℚ) / (Z : ℚ)) := by
              have := mul_le_mul ht_q htail_bound htail_nonneg (by positivity)
              linarith
          _ = 71 * (T_max : ℚ) * (r : ℚ) / (Z : ℚ) := by ring
      linarith
    linarith
  have hmul_DZ := mul_le_mul_of_nonneg_right (h1_le.trans htri) (mul_pos hDR_q hZ_q).le
  have hsimp :
      ((T_max : ℚ) * (Int.natAbs ((q : ℤ) * Θ_num - (p : ℤ) * D_R) : ℚ) / (D_R : ℚ) +
       (q : ℚ) * (11025 * (H_max : ℚ) ^ 2 / (D_R : ℚ) + 71 * (T_max : ℚ) * (r : ℚ) / (Z : ℚ))) *
      ((D_R : ℚ) * (Z : ℚ)) =
      (T_max : ℚ) * (Int.natAbs ((q : ℤ) * Θ_num - (p : ℤ) * D_R) : ℚ) * (Z : ℚ) +
      (q : ℚ) * (11025 * (H_max : ℚ) ^ 2 * (Z : ℚ) + 71 * (T_max : ℚ) * (r : ℚ) * (D_R : ℚ)) := by
    field_simp
  rw [one_mul, hsimp] at hmul_DZ
  have hcert_q :
      (T_max : ℚ) * (Int.natAbs ((q : ℤ) * Θ_num - (p : ℤ) * D_R) : ℚ) * (Z : ℚ) +
      (q : ℚ) * (11025 * (H_max : ℚ) ^ 2 * (Z : ℚ) + 71 * (T_max : ℚ) * (r : ℚ) * (D_R : ℚ)) <
      (D_R : ℚ) * (Z : ℚ) := by
    exact_mod_cast hcert
  linarith

/-! ### Step 3: Clean Subset-Difference Bounds against `R₁₃₈` -/

theorem out_ge_823 {W : Finset ℕ}
    (hW : IsPrimeSet W) (h3 : 3 ∉ W) (h5 : 5 ∉ W) (h7 : 7 ∉ W) (h71 : 71 ∉ W) :
    ∀ x ∈ W \ R138.toFinset, 823 ≤ x := by
  intro x hx
  obtain ⟨hxW, hxR⟩ := Finset.mem_sdiff.mp hx
  have hcov := coversUpTo_of_check R138_basic.2.2.2.1
  have hgt : 821 < x := by
    by_contra hle; push Not at hle
    have hnotF : x ∉ ([3, 5, 7, 71] : List ℕ).toFinset := by
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
      exact ⟨fun h => h3 (h ▸ hxW), fun h => h5 (h ▸ hxW), fun h => h7 (h ▸ hxW), fun h => h71 (h ▸ hxW)⟩
    exact hxR (List.mem_toFinset.mpr (hcov x (hW x hxW) hle hnotF))
  have hne822 : x ≠ 822 := fun h => by
    have hp := hW x hxW; rw [h] at hp; exact (by decide : ¬ Nat.Prime 822) hp
  omega

/-- If `W.card ≤ 138 + r_extra` and `recipSum R₁₃₈ - recipSum W ≤ slack`, and replacing the
    largest `K + 1` elements of `R₁₃₈` by the smallest `K + 1 + r_extra` primes `≥ 823`
    already exceeds `slack`, then `(R₁₃₈ \ W).card ≤ K`. -/
theorem card_sdiff_le_of_gap {W : Finset ℕ} {r_extra K M_tail M_out : ℕ} {slack : ℚ}
    (hW : IsPrimeSet W) (h3 : 3 ∉ W) (h5 : 5 ∉ W) (h7 : 7 ∉ W) (h71 : 71 ∉ W)
    (hcard : W.card ≤ 138 + r_extra)
    (hslack : recipSum R138.toFinset - recipSum W ≤ slack)
    (R_tail O_pref : List ℕ)
    (hM_tail_pos : 0 < M_tail)
    (hRt_nd : R_tail.Nodup) (hRt_len : R_tail.length = K + 1)
    (hRt_sub : ∀ p ∈ R_tail, p ∈ R138 ∧ M_tail ≤ p)
    (hR_rest : ∀ p ∈ R138, p ∉ R_tail → p ≤ M_tail)
    (hOp_nd : O_pref.Nodup) (hOp_len : O_pref.length = K + 1 + r_extra)
    (hOp_bd : ∀ p ∈ O_pref, 823 ≤ p ∧ p ≤ M_out)
    (hOp_cov : checkCovers (R138 ++ O_pref) M_out [3, 5, 7, 71] = true)
    (hM_out_ge : 821 ≤ M_out)
    (hgap : slack < recipSum R_tail.toFinset - recipSum O_pref.toFinset) :
    (R138.toFinset \ W).card ≤ K := by
  by_contra hgt; push Not at hgt
  set R := R138.toFinset
  have hRcard : R.card = 138 := by rw [List.toFinset_card_of_nodup R138_basic.1, R138_basic.2.1]
  have hRW_split : recipSum R - recipSum W = recipSum (R \ W) - recipSum (W \ R) := by
    have h1 : recipSum R = recipSum (R \ W) + recipSum (R ∩ W) := recipSum_sdiff_add_inter R W
    have h2 : recipSum W = recipSum (W \ R) + recipSum (R ∩ W) := by
      rw [Finset.inter_comm R W]; exact recipSum_sdiff_add_inter W R
    linarith
  have hWR_card : (W \ R).card ≤ (R \ W).card + r_extra := by
    have h1 := Finset.card_sdiff_add_card_inter R W
    have h2 := Finset.card_sdiff_add_card_inter W R
    rw [Finset.inter_comm] at h2
    omega
  -- Pick `A ⊆ R \ W` of size `K + 1`: `recipSum R_tail ≤ recipSum A`!
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hgt
  have hA_lb : recipSum R_tail.toFinset ≤ recipSum A := by
    have hA_in_R : A ⊆ R := hA_sub.trans Finset.sdiff_subset
    have hM_pos : (0 : ℚ) < M_tail := by exact_mod_cast hM_tail_pos
    have hdiff : (R_tail.toFinset \ A).card = (A \ R_tail.toFinset).card := by
      have h1 := Finset.card_sdiff_add_card_inter R_tail.toFinset A
      have h2 := Finset.card_sdiff_add_card_inter A R_tail.toFinset
      rw [Finset.inter_comm] at h2
      rw [List.toFinset_card_of_nodup hRt_nd, hRt_len] at h1
      omega
    have h1 : recipSum (R_tail.toFinset \ A) ≤ ((R_tail.toFinset \ A).card : ℚ) * (M_tail : ℚ)⁻¹ := by
      unfold recipSum
      calc ∑ p ∈ R_tail.toFinset \ A, (p : ℚ)⁻¹
          ≤ ∑ _p ∈ R_tail.toFinset \ A, (M_tail : ℚ)⁻¹ :=
            Finset.sum_le_sum fun p hp =>
              inv_anti₀ hM_pos (by exact_mod_cast (hRt_sub p (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)).2)
        _ = _ := by simp
    have h2 : ((A \ R_tail.toFinset).card : ℚ) * (M_tail : ℚ)⁻¹ ≤ recipSum (A \ R_tail.toFinset) := by
      unfold recipSum
      calc ((A \ R_tail.toFinset).card : ℚ) * (M_tail : ℚ)⁻¹
          = ∑ _p ∈ A \ R_tail.toFinset, (M_tail : ℚ)⁻¹ := by simp
        _ ≤ ∑ p ∈ A \ R_tail.toFinset, (p : ℚ)⁻¹ := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpA, hpnt⟩ := Finset.mem_sdiff.mp hp
            have hpR : p ∈ R138 := List.mem_toFinset.mp (hA_in_R hpA)
            have hp0 : (0 : ℚ) < p := by exact_mod_cast (R138_basic.2.2.1 p hpR).1
            exact inv_anti₀ hp0 (by exact_mod_cast hR_rest p hpR (by simpa using hpnt))
    have hs1 : recipSum R_tail.toFinset = recipSum (R_tail.toFinset \ A) + recipSum (R_tail.toFinset ∩ A) :=
      recipSum_sdiff_add_inter R_tail.toFinset A
    have hs2 : recipSum A = recipSum (A \ R_tail.toFinset) + recipSum (R_tail.toFinset ∩ A) := by
      rw [Finset.inter_comm R_tail.toFinset A]; exact recipSum_sdiff_add_inter A R_tail.toFinset
    rw [hdiff] at h1; linarith
  -- Remaining `(R \ W) \ A` has size `(R \ W).card - (K + 1)`, each `≤ 821`, so `≥ 1/821`!
  have hRW_lb : recipSum R_tail.toFinset + (((R \ W).card - (K + 1) : ℕ) : ℚ) * (821 : ℚ)⁻¹ ≤
      recipSum (R \ W) := by
    have hsplit : recipSum (R \ W) = recipSum ((R \ W) \ A) + recipSum A := by
      unfold recipSum
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hA_sub]
    have hrem : (((R \ W).card - (K + 1) : ℕ) : ℚ) * (821 : ℚ)⁻¹ ≤ recipSum ((R \ W) \ A) := by
      have hrc : ((R \ W) \ A).card = (R \ W).card - (K + 1) := by
        rw [Finset.card_sdiff_of_subset hA_sub, hA_card]
      unfold recipSum
      calc (((R \ W).card - (K + 1) : ℕ) : ℚ) * (821 : ℚ)⁻¹
          = ∑ _p ∈ (R \ W) \ A, (821 : ℚ)⁻¹ := by rw [← hrc]; simp
        _ ≤ ∑ p ∈ (R \ W) \ A, (p : ℚ)⁻¹ := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpR : p ∈ R138 := List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
            exact inv_anti₀ (by exact_mod_cast (R138_basic.2.2.1 p hpR).1)
              (by exact_mod_cast (R138_basic.2.2.1 p hpR).2)
    linarith
  -- Upper bound `recipSum (W \ R) ≤ recipSum O_pref + ((R \ W).card - (K + 1)) / 821`!
  have hWR_ub : recipSum (W \ R) ≤
      recipSum O_pref.toFinset + (((R \ W).card - (K + 1) : ℕ) : ℚ) * (821 : ℚ)⁻¹ := by
    have hcov := coversUpTo_of_check hOp_cov
    have hout : ∀ x ∈ W \ R, x ∉ O_pref.toFinset → M_out ≤ x := by
      intro x hx hxO
      obtain ⟨hxW, hxR⟩ := Finset.mem_sdiff.mp hx
      by_contra hlt; push Not at hlt
      have hnotF : x ∉ ([3, 5, 7, 71] : List ℕ).toFinset := by
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
        exact ⟨fun h => h3 (h ▸ hxW), fun h => h5 (h ▸ hxW), fun h => h7 (h ▸ hxW), fun h => h71 (h ▸ hxW)⟩
      have hmem := hcov x (hW x hxW) hlt.le hnotF
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hxR (List.mem_toFinset.mpr h1)
      · exact hxO (List.mem_toFinset.mpr h2)
    by_cases hle_Op : (W \ R).card ≤ K + 1 + r_extra
    · have hle1 : recipSum (W \ R) ≤ recipSum O_pref.toFinset := by
        refine recipSum_le_of_prefix (M := M_out) ?_ ?_ hout ?_
        · intro p hp; exact (hOp_bd p (List.mem_toFinset.mp hp)).2
        · intro p hp; exact lt_of_lt_of_le (by norm_num) (hOp_bd p (List.mem_toFinset.mp hp)).1
        · rw [List.toFinset_card_of_nodup hOp_nd, hOp_len]; exact hle_Op
      have hnn : (0 : ℚ) ≤ (((R \ W).card - (K + 1) : ℕ) : ℚ) * (821 : ℚ)⁻¹ := by positivity
      linarith
    · push Not at hle_Op
      -- Split `W \ R` into `B` (size `K + 1 + r_extra`, containing `(W \ R) ∩ O_pref`) and rest!
      have hinter_le : ((W \ R) ∩ O_pref.toFinset).card ≤ K + 1 + r_extra := by
        calc ((W \ R) ∩ O_pref.toFinset).card ≤ O_pref.toFinset.card :=
              Finset.card_le_card Finset.inter_subset_right
          _ = K + 1 + r_extra := by rw [List.toFinset_card_of_nodup hOp_nd, hOp_len]
      have hdiff_ge : K + 1 + r_extra - ((W \ R) ∩ O_pref.toFinset).card ≤
          ((W \ R) \ O_pref.toFinset).card := by
        have := Finset.card_sdiff_add_card_inter (W \ R) O_pref.toFinset
        omega
      obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hdiff_ge
      set B := ((W \ R) ∩ O_pref.toFinset) ∪ E
      have hB_disj : Disjoint ((W \ R) ∩ O_pref.toFinset) E := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (hE_sub hx2)).2 (Finset.mem_inter.mp hx1).2
      have hB_sub : B ⊆ W \ R :=
        Finset.union_subset Finset.inter_subset_left (hE_sub.trans Finset.sdiff_subset)
      have hB_card : B.card = K + 1 + r_extra := by
        rw [Finset.card_union_of_disjoint hB_disj, hE_card]; omega
      have hB_le : recipSum B ≤ recipSum O_pref.toFinset := by
        refine recipSum_le_of_prefix (M := M_out) ?_ ?_ (fun p hpB => hout p (hB_sub hpB)) ?_
        · intro p hp; exact (hOp_bd p (List.mem_toFinset.mp hp)).2
        · intro p hp; exact lt_of_lt_of_le (by norm_num) (hOp_bd p (List.mem_toFinset.mp hp)).1
        · rw [List.toFinset_card_of_nodup hOp_nd, hOp_len, hB_card]
      have hrem_out : ∀ x ∈ (W \ R) \ B, 821 ≤ x := by
        intro x hx
        obtain ⟨hxWR, hxB⟩ := Finset.mem_sdiff.mp hx
        have hxO : x ∉ O_pref.toFinset := fun h =>
          hxB (Finset.mem_union_left E (Finset.mem_inter.mpr ⟨hxWR, h⟩))
        exact hM_out_ge.trans (hout x hxWR hxO)
      have hrem_card : ((W \ R) \ B).card ≤ (R \ W).card - (K + 1) := by
        rw [Finset.card_sdiff_of_subset hB_sub, hB_card]; omega
      have hrem_ub : recipSum ((W \ R) \ B) ≤ (((R \ W).card - (K + 1) : ℕ) : ℚ) * (821 : ℚ)⁻¹ := by
        unfold recipSum
        calc ∑ x ∈ (W \ R) \ B, (x : ℚ)⁻¹
            ≤ ∑ _x ∈ (W \ R) \ B, (821 : ℚ)⁻¹ :=
              Finset.sum_le_sum fun x hx =>
                inv_anti₀ (by norm_num) (by exact_mod_cast hrem_out x hx)
          _ = (((W \ R) \ B).card : ℚ) * (821 : ℚ)⁻¹ := by simp
          _ ≤ (((R \ W).card - (K + 1) : ℕ) : ℚ) * (821 : ℚ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hrem_card) (by norm_num)
      have hsplit : recipSum (W \ R) = recipSum ((W \ R) \ B) + recipSum B := by
        unfold recipSum
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hB_sub]
      linarith
  linarith

/-- Upper bound on `#{x ∈ W \ R₁₃₈ : C < x}` via `c * (1/823 - 1/C) - r_extra/823 ≤ slack`. -/
theorem count_gt_le_of_slack {W : Finset ℕ} {r_extra C C_max : ℕ} {slack : ℚ}
    (hW : IsPrimeSet W) (h3 : 3 ∉ W) (h5 : 5 ∉ W) (h7 : 7 ∉ W) (h71 : 71 ∉ W)
    (hcard : W.card ≤ 138 + r_extra)
    (hslack : recipSum R138.toFinset - recipSum W ≤ slack)
    (hC : 823 < C)
    (hbound : slack < ((C_max + 1 : ℕ) : ℚ) * ((823 : ℚ)⁻¹ - (C : ℚ)⁻¹) - (r_extra : ℚ) * (823 : ℚ)⁻¹) :
    ((W \ R138.toFinset).filter (fun x => C < x)).card ≤ C_max := by
  by_contra hgt; push Not at hgt
  set R := R138.toFinset
  have hRcard : R.card = 138 := by rw [List.toFinset_card_of_nodup R138_basic.1, R138_basic.2.1]
  have hWR_card : (W \ R).card ≤ (R \ W).card + r_extra := by
    have h1 := Finset.card_sdiff_add_card_inter R W
    have h2 := Finset.card_sdiff_add_card_inter W R
    rw [Finset.inter_comm] at h2; omega
  have hRW_split : recipSum R - recipSum W = recipSum (R \ W) - recipSum (W \ R) := by
    have h1 : recipSum R = recipSum (R \ W) + recipSum (R ∩ W) := recipSum_sdiff_add_inter R W
    have h2 : recipSum W = recipSum (W \ R) + recipSum (R ∩ W) := by
      rw [Finset.inter_comm R W]; exact recipSum_sdiff_add_inter W R
    linarith
  have hRW_lb : ((R \ W).card : ℚ) * (823 : ℚ)⁻¹ ≤ recipSum (R \ W) := by
    unfold recipSum
    calc ((R \ W).card : ℚ) * (823 : ℚ)⁻¹ = ∑ _p ∈ R \ W, (823 : ℚ)⁻¹ := by simp
      _ ≤ ∑ p ∈ R \ W, (p : ℚ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpR : p ∈ R138 := List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1
          have hle : p ≤ 823 := (R138_basic.2.2.1 p hpR).2.trans (by norm_num)
          exact inv_anti₀ (by exact_mod_cast (R138_basic.2.2.1 p hpR).1) (by exact_mod_cast hle)
  set big := (W \ R).filter (fun x => C < x)
  set sml := (W \ R).filter (fun x => ¬ C < x)
  have hpart_card : big.card + sml.card = (W \ R).card :=
    card_filter_add_card_filter_not (W \ R) (fun x => C < x)
  have hpart_sum : recipSum (W \ R) = recipSum big + recipSum sml := by
    unfold recipSum
    exact (Finset.sum_filter_add_sum_filter_not (W \ R) (fun x => C < x) (fun x => (x : ℚ)⁻¹)).symm
  have hbig_ub : recipSum big ≤ (big.card : ℚ) * (C : ℚ)⁻¹ := by
    unfold recipSum
    calc ∑ x ∈ big, (x : ℚ)⁻¹ ≤ ∑ _x ∈ big, (C : ℚ)⁻¹ :=
          Finset.sum_le_sum fun x hx =>
            inv_anti₀ (by positivity) (by exact_mod_cast (Finset.mem_filter.mp hx).2.le)
      _ = (big.card : ℚ) * (C : ℚ)⁻¹ := by simp
  have hsml_ub : recipSum sml ≤ (sml.card : ℚ) * (823 : ℚ)⁻¹ := by
    unfold recipSum
    calc ∑ x ∈ sml, (x : ℚ)⁻¹ ≤ ∑ _x ∈ sml, (823 : ℚ)⁻¹ :=
          Finset.sum_le_sum fun x hx =>
            inv_anti₀ (by norm_num) (by exact_mod_cast out_ge_823 hW h3 h5 h7 h71 x (Finset.mem_filter.mp hx).1)
      _ = (sml.card : ℚ) * (823 : ℚ)⁻¹ := by simp
  have hpos_diff : (0 : ℚ) < (823 : ℚ)⁻¹ - (C : ℚ)⁻¹ := by
    have : (C : ℚ)⁻¹ < (823 : ℚ)⁻¹ := inv_strictAnti₀ (by norm_num) (by exact_mod_cast hC)
    linarith
  have hc_ge : ((C_max + 1 : ℕ) : ℚ) ≤ (big.card : ℚ) := by exact_mod_cast hgt
  have hWR_q : (big.card : ℚ) + (sml.card : ℚ) ≤ ((R \ W).card : ℚ) + (r_extra : ℚ) := by
    have : big.card + sml.card ≤ (R \ W).card + r_extra := by omega
    exact_mod_cast this
  nlinarith

/-- For `|W| ≤ 138`, every element `x ∈ W \ R₁₃₈` satisfies `x ≤ B` whenever `1/821 - 1/(B+1) > slack`. -/
theorem max_out_le_of_r0 {W : Finset ℕ} {B : ℕ} {slack : ℚ}
    (hW : IsPrimeSet W) (h3 : 3 ∉ W) (h5 : 5 ∉ W) (h7 : 7 ∉ W) (h71 : 71 ∉ W)
    (hcard : W.card ≤ 138)
    (hslack : recipSum R138.toFinset - recipSum W ≤ slack)
    (hB : slack < (821 : ℚ)⁻¹ - ((B + 1 : ℕ) : ℚ)⁻¹) :
    ∀ x ∈ W \ R138.toFinset, x ≤ B := by
  intro x hx
  by_contra hgt; push Not at hgt
  set R := R138.toFinset
  have hRcard : R.card = 138 := by rw [List.toFinset_card_of_nodup R138_basic.1, R138_basic.2.1]
  have hWR_le_RW : (W \ R).card ≤ (R \ W).card := by
    have h1 := Finset.card_sdiff_add_card_inter R W
    have h2 := Finset.card_sdiff_add_card_inter W R
    rw [Finset.inter_comm] at h2; omega
  have hRW_split : recipSum R - recipSum W = recipSum (R \ W) - recipSum (W \ R) := by
    have h1 : recipSum R = recipSum (R \ W) + recipSum (R ∩ W) := recipSum_sdiff_add_inter R W
    have h2 : recipSum W = recipSum (W \ R) + recipSum (R ∩ W) := by
      rw [Finset.inter_comm R W]; exact recipSum_sdiff_add_inter W R
    linarith
  have hRW_lb : ((R \ W).card : ℚ) * (821 : ℚ)⁻¹ ≤ recipSum (R \ W) := by
    unfold recipSum
    calc ((R \ W).card : ℚ) * (821 : ℚ)⁻¹ = ∑ _p ∈ R \ W, (821 : ℚ)⁻¹ := by simp
      _ ≤ ∑ p ∈ R \ W, (p : ℚ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpR : p ∈ R138 := List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1
          exact inv_anti₀ (by exact_mod_cast (R138_basic.2.2.1 p hpR).1)
            (by exact_mod_cast (R138_basic.2.2.1 p hpR).2)
  have hWR_ub : recipSum (W \ R) ≤
      (((W \ R).card - 1 : ℕ) : ℚ) * (821 : ℚ)⁻¹ + ((B + 1 : ℕ) : ℚ)⁻¹ := by
    rw [← recipSum_erase_add hx]
    have h1 : recipSum ((W \ R).erase x) ≤ (((W \ R).card - 1 : ℕ) : ℚ) * (821 : ℚ)⁻¹ := by
      have hce : ((W \ R).erase x).card = (W \ R).card - 1 := Finset.card_erase_of_mem hx
      unfold recipSum
      calc ∑ y ∈ (W \ R).erase x, (y : ℚ)⁻¹
          ≤ ∑ _y ∈ (W \ R).erase x, (821 : ℚ)⁻¹ :=
            Finset.sum_le_sum fun y hy =>
              inv_anti₀ (by norm_num)
                (by exact_mod_cast (show 821 ≤ y by
                  have := out_ge_823 hW h3 h5 h7 h71 y (Finset.mem_of_mem_erase hy); omega))
        _ = (((W \ R).card - 1 : ℕ) : ℚ) * (821 : ℚ)⁻¹ := by rw [← hce]; simp
    have h2 : (x : ℚ)⁻¹ ≤ ((B + 1 : ℕ) : ℚ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hgt)
    linarith
  have hpos_card : 1 ≤ (W \ R).card := Finset.card_pos.mpr ⟨x, hx⟩
  have hcard_q : (((W \ R).card - 1 : ℕ) : ℚ) + 1 ≤ ((R \ W).card : ℚ) := by
    have : (W \ R).card - 1 + 1 ≤ (R \ W).card := by omega
    exact_mod_cast this
  nlinarith

/-- Product bound on `dprod (R₁₃₈ \ W)` and `dprod (W \ R₁₃₈)` from `K`, `C_max`, `C`, `B_all`. -/
theorem prod_bounds_with_cutoff {W : Finset ℕ} {r_extra K C C_max B_all : ℕ}
    (hcard : W.card ≤ 138 + r_extra)
    (hK : (R138.toFinset \ W).card ≤ K)
    (hC : ((W \ R138.toFinset).filter (fun x => C < x)).card ≤ C_max)
    (hB : ∀ x ∈ W \ R138.toFinset, x ≤ B_all)
    (hCB : C ≤ B_all) (hC1 : 1 ≤ C) (hCmax_le : C_max ≤ K + r_extra) :
    dprod (R138.toFinset \ W) ≤ 821 ^ K ∧
    dprod (R138.toFinset \ W) * dprod (W \ R138.toFinset) ≤
      821 ^ K * C ^ (K + r_extra - C_max) * B_all ^ C_max := by
  set R := R138.toFinset
  have hRcard : R.card = 138 := by rw [List.toFinset_card_of_nodup R138_basic.1, R138_basic.2.1]
  have hH : dprod (R \ W) ≤ 821 ^ K := by
    unfold dprod
    calc ∏ p ∈ R \ W, p ≤ ∏ _p ∈ R \ W, 821 :=
          Finset.prod_le_prod fun p hp => (R138_basic.2.2.1 p (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)).2
      _ = 821 ^ (R \ W).card := by simp
      _ ≤ 821 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hWR_card : (W \ R).card ≤ K + r_extra := by
    have h1 := Finset.card_sdiff_add_card_inter R W
    have h2 := Finset.card_sdiff_add_card_inter W R
    rw [Finset.inter_comm] at h2; omega
  set big := (W \ R).filter (fun x => C < x)
  set sml := (W \ R).filter (fun x => ¬ C < x)
  have hpart_card : big.card + sml.card = (W \ R).card :=
    card_filter_add_card_filter_not (W \ R) (fun x => C < x)
  have hprod_split : dprod (W \ R) = dprod big * dprod sml := by
    unfold dprod
    exact (Finset.prod_filter_mul_prod_filter_not (W \ R) (fun x => C < x) (fun x => x)).symm
  have hbig_le : dprod big ≤ B_all ^ big.card := by
    unfold dprod
    calc ∏ x ∈ big, x ≤ ∏ _x ∈ big, B_all :=
          Finset.prod_le_prod fun x hx => hB x (Finset.mem_filter.mp hx).1
      _ = B_all ^ big.card := by simp
  have hsml_le : dprod sml ≤ C ^ sml.card := by
    unfold dprod
    calc ∏ x ∈ sml, x ≤ ∏ _x ∈ sml, C :=
          Finset.prod_le_prod fun x hx => by have := (Finset.mem_filter.mp hx).2; omega
      _ = C ^ sml.card := by simp
  have hB1 : 1 ≤ B_all := hC1.trans hCB
  have hout_le : dprod (W \ R) ≤ C ^ (K + r_extra - C_max) * B_all ^ C_max := by
    rw [hprod_split]
    have hstep1 : B_all ^ big.card * C ^ sml.card ≤ B_all ^ C_max * C ^ (K + r_extra - C_max) := by
      have hdiff : big.card + sml.card ≤ C_max + (K + r_extra - C_max) := by omega
      -- Split `sml.card = (C_max - big.card) + rem`? Easier: multiply `C^(big.card + sml.card)`!
      by_cases hs : sml.card ≤ K + r_extra - C_max
      · exact Nat.mul_le_mul (Nat.pow_le_pow_right hB1 hC) (Nat.pow_le_pow_right hC1 hs)
      · push Not at hs
        set d := sml.card - (K + r_extra - C_max)
        have hd1 : sml.card = (K + r_extra - C_max) + d := by omega
        have hd2 : big.card + d ≤ C_max := by omega
        calc B_all ^ big.card * C ^ sml.card
            = B_all ^ big.card * (C ^ (K + r_extra - C_max) * C ^ d) := by rw [hd1, pow_add]
          _ = (B_all ^ big.card * C ^ d) * C ^ (K + r_extra - C_max) := by ring
          _ ≤ (B_all ^ big.card * B_all ^ d) * C ^ (K + r_extra - C_max) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCB d))
          _ = B_all ^ (big.card + d) * C ^ (K + r_extra - C_max) := by rw [← pow_add]
          _ ≤ B_all ^ C_max * C ^ (K + r_extra - C_max) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB1 hd2)
    calc dprod big * dprod sml ≤ B_all ^ big.card * C ^ sml.card := Nat.mul_le_mul hbig_le hsml_le
      _ ≤ B_all ^ C_max * C ^ (K + r_extra - C_max) := hstep1
      _ = C ^ (K + r_extra - C_max) * B_all ^ C_max := mul_comm _ _
  refine ⟨hH, ?_⟩
  calc dprod (R \ W) * dprod (W \ R)
      ≤ 821 ^ K * (C ^ (K + r_extra - C_max) * B_all ^ C_max) := Nat.mul_le_mul hH hout_le
    _ = 821 ^ K * C ^ (K + r_extra - C_max) * B_all ^ C_max := by ring

/-! ### Step 4: The 6 Verified Convergent Certificates and Gap Checks (all pure-kernel `decide`) -/

def p_2  : ℕ := 6247370062362409411928
def q_2  : ℕ := 450691221831886794144457
def p_1a : ℕ := 73132815666327780122298683802561119197816418908788148789122713033247061
def q_1a : ℕ := 5275870921627404325651141179839967733574882790855892082723320937072515965
def p_1b : ℕ := 5430779716060855908086488399598017307327141122153784269567994454881732091077802
def q_1b : ℕ := 391781617112296659361445205241234932941125590837704140655090551136106649102958837
def p_0a : ℕ := 187423810490896615106813833095874123886059497703101910491889783107025950071188020163302125623651579129
def q_0a : ℕ := 13520932057382914267842617751093102234344077867718049289437756085250438566793311955306409097947158032911
def p_0b : ℕ := 938459189388658292567699085261339802129140016814011288732853870687647911589119757915904313515460206528300283233384358374361848997203965856725542673537213011058327851169450682787861491811241732569729642988723847000272014
def q_0b : ℕ := 67701339040735194638860069893255040254317129950405780860629128408434673265798893156394934634480192335340507554963937233358161456664476350604324918515466801134484821100785329469723290025343763935110848904825178278823219895
def p_0c : ℕ := 13392197292767840213628147541676367343662737620383078981363571794301983185914334583261957891981289207626675781766183092270995531168762047317689945966655805390157776522909184636927307543203461224440827056151540794384893979871050656763432249454
def q_0c : ℕ := 966125857863595105829174309079624209257343243735353261559891506714710672806058760967561598574167550476480034235623995698960381968133682670430884945675670159334643390689845209386694930186893635752606441702368407028644524301447012171780477223663

def H_2  : ℕ := 821 ^ 4
def T_2  : ℕ := 821 ^ 4 * 977 ^ 4
def H_1a : ℕ := 821 ^ 11
def T_1a : ℕ := 821 ^ 11 * 1600 ^ 10 * 20000 ^ 2
def H_1b : ℕ := 821 ^ 5
def T_1b : ℕ := 821 ^ 5 * 1027 ^ 5 * 10 ^ 50
def H_0a : ℕ := 821 ^ 15
def T_0a : ℕ := 821 ^ 15 * 1600 ^ 13 * 20000 ^ 4
def H_0b : ℕ := 821 ^ 11
def T_0b : ℕ := 821 ^ 11 * 1600 ^ 10 * 20000 ^ 2 * 10 ^ 148
def H_0c : ℕ := 821 ^ 5
def T_0c : ℕ := 821 ^ 5 * 1083 ^ 5 * 10 ^ 50 * 10 ^ 163

def cfCheck (r Z H T p q : ℕ) : Bool :=
  decide (T < q) && decide (Nat.gcd p q = 1) &&
  decide (T * Int.natAbs ((q : ℤ) * Θ_num - (p : ℤ) * D_R) * Z +
          q * (11025 * H ^ 2 * Z + 71 * T * r * D_R) < D_R * Z)

theorem all_six_cf_certs :
    cfCheck 2 (10 ^ 50) H_2 T_2 p_2 q_2 = true ∧
    cfCheck 1 (10 ^ 148) H_1a T_1a p_1a q_1a = true ∧
    cfCheck 1 (10 ^ 163) H_1b T_1b p_1b q_1b = true ∧
    cfCheck 0 1 H_0a T_0a p_0a q_0a = true ∧
    cfCheck 0 1 H_0b T_0b p_0b q_0b = true ∧
    cfCheck 0 1 H_0c T_0c p_0c q_0c = true := by
  decide

theorem unpack_cfCheck {r Z H T p q : ℕ} (h : cfCheck r Z H T p q = true) :
    T < q ∧ Nat.Coprime p q ∧
    T * Int.natAbs ((q : ℤ) * Θ_num - (p : ℤ) * D_R) * Z +
      q * (11025 * H ^ 2 * Z + 71 * T * r * D_R) < D_R * Z := by
  unfold cfCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Exact slack upper bound: `slack0 = (71 * N_R - 105 * D_R) / (71 * D_R) ≤ 195236 / 10^9`. -/
theorem slack0_ub : recipSum R138.toFinset - 105 / 71 ≤ 195236 / 10 ^ 9 := by
  rw [recipSum_R138]
  have hDR0 : (0 : ℚ) < D_R := by rw [← dprod_R138]; exact dprod_pos_rat (fun p hp => R138_prime p (List.mem_toFinset.mp hp))
  have hnat : (71 * N_R - 105 * D_R) * 10 ^ 9 ≤ 195236 * (71 * D_R) := by decide
  have hlt := R138_basic.2.2.2.2.2
  have hq : ((71 * N_R : ℚ) - 105 * D_R) * 10 ^ 9 ≤ 195236 * (71 * D_R) := by
    have : ((71 * N_R - 105 * D_R : ℕ) : ℚ) * 10 ^ 9 ≤ 195236 * (71 * (D_R : ℚ)) := by exact_mod_cast hnat
    rw [Nat.cast_sub hlt.le] at this; push_cast at this; exact this
  rw [div_sub_div _ _ hDR0.ne' (by norm_num)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

-- Verify the exact gap tables for `card_sdiff_le_of_gap` using `listDN` (fast exact Nat!)
def listRecipGt (Rt Op : List ℕ) (num den : ℕ) : Bool :=
  let (dr, nr) := listDN Rt
  let (do_, no_) := listDN Op
  decide (nr * do_ * den > no_ * dr * den + num * dr * do_)

theorem listRecipGt_sound {Rt Op : List ℕ} {num den : ℕ}
    (hRt_nd : Rt.Nodup) (hOp_nd : Op.Nodup)
    (hRt_pr : ∀ p ∈ Rt, p.Prime) (hOp_pr : ∀ p ∈ Op, p.Prime)
    (hden : 0 < den)
    (h : listRecipGt Rt Op num den = true) :
    (num : ℚ) / (den : ℚ) < recipSum Rt.toFinset - recipSum Op.toFinset := by
  unfold listRecipGt at h
  simp only [decide_eq_true_eq] at h
  have hR := listDN_spec Rt hRt_nd
  have hO := listDN_spec Op hOp_nd
  have hRp : IsPrimeSet Rt.toFinset := fun p hp => hRt_pr p (List.mem_toFinset.mp hp)
  have hOp : IsPrimeSet Op.toFinset := fun p hp => hOp_pr p (List.mem_toFinset.mp hp)
  rw [recipSum_eq_div hRp, recipSum_eq_div hOp, hR.1, hR.2, hO.1, hO.2]
  have hdR : (0 : ℚ) < (listDN Rt).1 := by rw [← hR.1]; exact dprod_pos_rat hRp
  have hdO : (0 : ℚ) < (listDN Op).1 := by rw [← hO.1]; exact dprod_pos_rat hOp
  have hden' : (0 : ℚ) < den := by exact_mod_cast hden
  rw [lt_sub_iff_add_lt, div_add_div _ _ hden'.ne' hdO.ne', div_lt_div_iff₀ (by positivity) hdR]
  have hq : ((listDN Op).2 : ℚ) * (listDN Rt).1 * den + num * (listDN Rt).1 * (listDN Op).1 <
      (listDN Rt).2 * (listDN Op).1 * den := by exact_mod_cast h
  linarith

-- Helper predicate packaging all structural checks for a `(K, r_extra, num/den)` gap instance
def gapTableOK (K r_extra M_tail M_out num den : ℕ) : Bool :=
  let Rt := R138.drop (138 - (K + 1))
  let Op := outPrefix.take (K + 1 + r_extra)
  decide (Rt.Nodup ∧ Rt.length = K + 1) &&
  Rt.all (fun p => decide (p.Prime ∧ p ∈ R138 ∧ M_tail ≤ p)) &&
  R138.all (fun p => if Rt.contains p then true else decide (p ≤ M_tail)) &&
  decide (Op.Nodup ∧ Op.length = K + 1 + r_extra) &&
  Op.all (fun p => decide (p.Prime ∧ 823 ≤ p ∧ p ≤ M_out)) &&
  checkCovers (R138 ++ Op) M_out [3, 5, 7, 71] &&
  decide (821 ≤ M_out ∧ 0 < den ∧ 0 < M_tail) &&
  listRecipGt Rt Op num den

-- Check all 6 gap tables in ONE blazing-fast `decide`!
-- Slacks (all comfortably above actual slack0 + extra):
--   Level 2 (r=0):  195237 / 10^9   (K=4)
--   Level 1a (r=1): 195237 / 10^9   (K=11)
--   Level 1b (r=0): 245237 / 10^9   (K=5, includes 1/20000 = 50000/10^9)
--   Level 0a (r=2): 195236 / 10^9   (K=15)
--   Level 0b (r=1): 245236 / 10^9   (K=11)
--   Level 0c (r=0): 295236 / 10^9   (K=5, includes 2/20000 = 100000/10^9)
theorem all_six_gap_tables :
    gapTableOK 4  0 787 853 195237 (10 ^ 9) = true ∧
    gapTableOK 11 1 739 907 195237 (10 ^ 9) = true ∧
    gapTableOK 5  0 773 857 245237 (10 ^ 9) = true ∧
    gapTableOK 15 2 709 941 195236 (10 ^ 9) = true ∧
    gapTableOK 11 1 739 907 245236 (10 ^ 9) = true ∧
    gapTableOK 5  0 773 857 295236 (10 ^ 9) = true := by
  decide

theorem card_sdiff_of_gapTable {W : Finset ℕ} {r_extra K M_tail M_out num den : ℕ}
    (hW : IsPrimeSet W) (h3 : 3 ∉ W) (h5 : 5 ∉ W) (h7 : 7 ∉ W) (h71 : 71 ∉ W)
    (hcard : W.card ≤ 138 + r_extra)
    (hslack : recipSum R138.toFinset - recipSum W ≤ (num : ℚ) / (den : ℚ))
    (htab : gapTableOK K r_extra M_tail M_out num den = true) :
    (R138.toFinset \ W).card ≤ K := by
  unfold gapTableOK at htab
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hRt_nd, hRt_len⟩, hRt_all⟩, hR_rest⟩, ⟨hOp_nd, hOp_len⟩⟩, hOp_all⟩, hOp_cov⟩,
    ⟨hM_out_ge, hden, hM_tail_pos⟩⟩, hgt⟩ := htab
  refine card_sdiff_le_of_gap (M_tail := M_tail) hW h3 h5 h7 h71 hcard hslack
    (R138.drop (138 - (K + 1))) (outPrefix.take (K + 1 + r_extra))
    hM_tail_pos hRt_nd hRt_len ?_ ?_ hOp_nd hOp_len ?_ hOp_cov hM_out_ge ?_
  · intro p hp; exact ⟨(hRt_all p hp).2.1, (hRt_all p hp).2.2⟩
  · intro p hp hnot
    have h1 := hR_rest p hp
    cases hc : (R138.drop (138 - (K + 1))).contains p with
    | true => exact (hnot (List.contains_iff_mem.mp hc)).elim
    | false =>
      rw [hc] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
      exact h1
  · intro p hp; exact ⟨(hOp_all p hp).2.1, (hOp_all p hp).2.2⟩
  · exact listRecipGt_sound hRt_nd hOp_nd (fun p hp => (hRt_all p hp).1)
      (fun p hp => (hOp_all p hp).1) hden hgt

/-! ### Step 5: Main 3-Level Cascade Refutation of `|Q| ≤ 140` -/

theorem no_four_odd_le_140 {P Q : Finset ℕ}
    (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q)
    (h4 : P.card = 4) (h2notP : 2 ∉ P) (hQle : Q.card ≤ 140) : False := by
  obtain ⟨g, _, _, heqQ, h3, h5, h7, h71⟩ := force_A0_eq_357 hP hQ heq h4 h2notP hQle
  have hdisj := solution_disjoint hP hQ heq
  have h59 := union_card_ge_59 hP hQ heq
  have hQ55 : 55 ≤ Q.card := by have := Finset.card_union_of_disjoint hdisj; omega
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  set z1 := Q.max' hQne
  have hz1Q : z1 ∈ Q := Finset.max'_mem Q hQne
  set W1 := Q.erase z1
  have hW1_sub : W1 ⊆ Q := Finset.erase_subset z1 Q
  have hW1_card : W1.card = Q.card - 1 := Finset.card_erase_of_mem hz1Q
  have hW1_ne : W1.Nonempty := Finset.card_pos.mp (by omega)
  set z2 := W1.max' hW1_ne
  have hz2W1 : z2 ∈ W1 := Finset.max'_mem W1 hW1_ne
  have hz2Q : z2 ∈ Q := hW1_sub hz2W1
  have hz2_le_z1 : z2 ≤ z1 := Finset.le_max' Q z2 hz2Q
  set W2 := W1.erase z2
  have hW2_sub_W1 : W2 ⊆ W1 := Finset.erase_subset z2 W1
  have hW2_sub : W2 ⊆ Q := hW2_sub_W1.trans hW1_sub
  have hW2_card : W2.card = Q.card - 2 := by rw [Finset.card_erase_of_mem hz2W1, hW1_card]; omega
  have hW1_pr : IsPrimeSet W1 := fun x hx => hQ x (hW1_sub hx)
  have hW2_pr : IsPrimeSet W2 := fun x hx => hQ x (hW2_sub hx)
  have hW1_forb : 3 ∉ W1 ∧ 5 ∉ W1 ∧ 7 ∉ W1 ∧ 71 ∉ W1 :=
    ⟨fun h => h3 (hW1_sub h), fun h => h5 (hW1_sub h), fun h => h7 (hW1_sub h), fun h => h71 (hW1_sub h)⟩
  have hW2_forb : 3 ∉ W2 ∧ 5 ∉ W2 ∧ 7 ∉ W2 ∧ 71 ∉ W2 :=
    ⟨fun h => h3 (hW2_sub h), fun h => h5 (hW2_sub h), fun h => h7 (hW2_sub h), fun h => h71 (hW2_sub h)⟩
  -- Key relation: `recipSum Q < 105 / 71`, and `recipSum R - recipSum Q ≤ slack0 + 11025 / (71 * D_Q)`
  -- Wait: `105 / 71 - recipSum Q = 11025 / (71 * D_Q)`! Since `Q.card ≥ 55`, `D_Q ≥ 31^24 > 10^{35}`!
  have hDQ_huge : 10 ^ 30 ≤ dprod Q := by
    have hQbig_card : 24 ≤ (Q.filter (fun q => 31 ≤ q)).card := by
      have hsmall : (Q.filter (fun q => q < 31)).card ≤ 31 := by
        calc (Q.filter (fun q => q < 31)).card ≤ (Finset.range 31).card :=
              Finset.card_le_card fun q hq => Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
          _ = 31 := Finset.card_range 31
      have hpart := card_filter_add_card_filter_not Q (fun q => q < 31)
      have hneg : Q.filter (fun q => ¬ q < 31) = Q.filter (fun q => 31 ≤ q) := by
        ext q; simp only [Finset.mem_filter, not_lt]
      rw [hneg] at hpart; omega
    have h31 : 31 ^ 24 ≤ dprod Q := by
      unfold dprod
      calc 31 ^ 24 ≤ 31 ^ (Q.filter (fun q => 31 ≤ q)).card := Nat.pow_le_pow_right (by norm_num) hQbig_card
        _ = ∏ _q ∈ Q.filter (fun q => 31 ≤ q), 31 := by simp
        _ ≤ ∏ q ∈ Q.filter (fun q => 31 ≤ q), q := Finset.prod_le_prod fun q hq => (Finset.mem_filter.mp hq).2
        _ ≤ ∏ q ∈ Q, q := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ Q)
            fun q hq _ => (hQ q hq).one_lt.le
    exact le_trans (by norm_num) h31
  have hRQ_slack : recipSum R138.toFinset - recipSum Q ≤ 195236 / 10 ^ 9 + 1 / 10 ^ 25 := by
    have hDQ_pos : (0 : ℚ) < dprod Q := dprod_pos_rat hQ
    have hgap : 105 / 71 - recipSum Q = 11025 / (71 * (dprod Q : ℚ)) := by
      have hpos : (dprod Q : ℚ) ≠ 0 := hDQ_pos.ne'
      field_simp; linarith
    have htiny : 11025 / (71 * (dprod Q : ℚ)) ≤ 1 / 10 ^ 25 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (10 ^ 30 : ℚ) ≤ dprod Q := by exact_mod_cast hDQ_huge
      linarith
    have hs0 := slack0_ub
    linarith
  have hQW1_eq : Q \ W1 = {z1} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, W1, Finset.mem_erase]
    constructor
    · rintro ⟨hxQ, hne⟩; by_contra h; exact hne ⟨h, hxQ⟩
    · rintro rfl; exact ⟨hz1Q, fun h => h.1 rfl⟩
  have hQW2_eq : Q \ W2 = {z1, z2} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, W2, W1, Finset.mem_erase]
    constructor
    · rintro ⟨hxQ, hne⟩; by_cases h1 : x = z1
      · left; exact h1
      · right; by_contra h2; exact hne ⟨h2, h1, hxQ⟩
    · rintro (rfl | rfl)
      · exact ⟨hz1Q, fun h => h.2.1 rfl⟩
      · exact ⟨hz2Q, fun h => h.1 rfl⟩
  have hQ_W1_sum : recipSum Q = recipSum W1 + (z1 : ℚ)⁻¹ := (recipSum_erase_add hz1Q).symm
  have hW1_W2_sum : recipSum W1 = recipSum W2 + (z2 : ℚ)⁻¹ := (recipSum_erase_add hz2W1).symm
  -- Unpack our 6 verified convergent certificates and 6 gap tables!
  obtain ⟨hc2, hc1a, hc1b, hc0a, hc0b, hc0c⟩ := all_six_cf_certs
  obtain ⟨hg2, hg1a, hg1b, hg0a, hg0b, hg0c⟩ := all_six_gap_tables
  -- Helper: adding one element `z` to `W` multiplies `dprod (W \ R)` by at most `z` and never increases `dprod (R \ W)`
  have hadd_prod : ∀ (S : Finset ℕ) (z : ℕ), z ∉ S → 1 ≤ z →
      dprod (R138.toFinset \ insert z S) ≤ dprod (R138.toFinset \ S) ∧
      dprod (insert z S \ R138.toFinset) ≤ dprod (S \ R138.toFinset) * z := by
    intro S z hzS hz1
    constructor
    · unfold dprod
      exact Finset.prod_le_prod_of_subset_of_one_le
        (Finset.sdiff_subset_sdiff (Subset.refl _) (Finset.subset_insert z S))
        fun p hp _ => (R138_prime p (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)).one_lt.le
    · by_cases hzR : z ∈ R138.toFinset
      · have heq' : insert z S \ R138.toFinset = S \ R138.toFinset := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hxS, hxR⟩
            · exact (hxR hzR).elim
            · exact ⟨hxS, hxR⟩
          · rintro ⟨hxS, hxR⟩; exact ⟨Or.inr hxS, hxR⟩
        rw [heq']; exact Nat.le_mul_of_pos_right _ (by omega)
      · have heq' : insert z S \ R138.toFinset = insert z (S \ R138.toFinset) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hxS, hxR⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hxR⟩
          · rintro (rfl | ⟨hxS, hxR⟩)
            · exact ⟨Or.inl rfl, hzR⟩
            · exact ⟨Or.inr hxS, hxR⟩
        rw [heq', dprod_insert (by simp [hzS]), mul_comm]
  -- Now run the 3-level case split!
  -- LEVEL 2: `10^50 ≤ z2`
  by_cases hz2_big : 10 ^ 50 ≤ z2
  · have hslack : recipSum R138.toFinset - recipSum W2 ≤ 195237 / 10 ^ 9 := by
      have iz1 : (z1 : ℚ)⁻¹ ≤ (10 ^ 50 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hz2_big.trans hz2_le_z1)
      have iz2 : (z2 : ℚ)⁻¹ ≤ (10 ^ 50 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hz2_big)
      linarith
    have hK := card_sdiff_of_gapTable hW2_pr hW2_forb.1 hW2_forb.2.1 hW2_forb.2.2.1 hW2_forb.2.2.2
      (by omega) hslack hg2
    have hB := max_out_le_of_r0 hW2_pr hW2_forb.1 hW2_forb.2.1 hW2_forb.2.2.1 hW2_forb.2.2.2
      (by omega) hslack (by norm_num : (195237 / 10 ^ 9 : ℚ) < (821 : ℚ)⁻¹ - ((977 + 1 : ℕ) : ℚ)⁻¹)
    have hPB := prod_bounds_with_cutoff (r_extra := 0) (K := 4) (C := 977) (C_max := 0) (B_all := 977)
      (by omega) hK (by rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x hx; exact Nat.not_lt.mpr (hB x hx)) hB le_rfl (by norm_num) (by norm_num)
    simp only [Nat.add_zero, Nat.sub_zero, pow_zero, mul_one] at hPB
    obtain ⟨hTq, hcop, hcert⟩ := unpack_cfCheck hc2
    exact cf_kill hQ hW2_sub heqQ (by rw [hQW2_eq]; exact Finset.card_le_two) (by norm_num)
      (fun z hz => by rw [hQW2_eq] at hz; simp at hz; rcases hz with rfl | rfl; exact hz2_big.trans hz2_le_z1; exact hz2_big)
      hPB.1 hPB.2 hTq hcop hcert
  push Not at hz2_big
  -- Split on `z2 ≤ 20000` vs `20000 < z2 < 10^50`
  by_cases hz2_sml : z2 ≤ 20000
  · -- Subcase A: `z2 ≤ 20000`, so ALL elements of `W1` are `≤ 20000`!
    have hW1_le : ∀ x ∈ W1, x ≤ 20000 := fun x hx => (Finset.le_max' W1 x hx).trans hz2_sml
    by_cases hz1_big : 10 ^ 148 ≤ z1
    · -- LEVEL 1a: `z2 ≤ 20000`, `10^148 ≤ z1`
      have hslack : recipSum R138.toFinset - recipSum W1 ≤ 195237 / 10 ^ 9 := by
        have iz1 : (z1 : ℚ)⁻¹ ≤ (10 ^ 148 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hz1_big)
        linarith
      have hK := card_sdiff_of_gapTable hW1_pr hW1_forb.1 hW1_forb.2.1 hW1_forb.2.2.1 hW1_forb.2.2.2
        (by omega) hslack hg1a
      have hC := count_gt_le_of_slack (r_extra := 1) (C := 1600) (C_max := 2)
        hW1_pr hW1_forb.1 hW1_forb.2.1 hW1_forb.2.2.1 hW1_forb.2.2.2 (by omega) hslack (by norm_num) (by norm_num)
      have hPB := prod_bounds_with_cutoff (r_extra := 1) (K := 11) (C := 1600) (C_max := 2) (B_all := 20000)
        (by omega) hK hC (fun x hx => hW1_le x (Finset.mem_sdiff.mp hx).1) (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨hTq, hcop, hcert⟩ := unpack_cfCheck hc1a
      exact cf_kill hQ hW1_sub heqQ (by rw [hQW1_eq]; simp) (by norm_num)
        (fun z hz => by rw [hQW1_eq] at hz; simp at hz; subst hz; exact hz1_big)
        hPB.1 hPB.2 hTq hcop hcert
    · push Not at hz1_big
      by_cases hz1_sml : z1 ≤ 20000
      · -- LEVEL 0a: `z2 ≤ z1 ≤ 20000`
        have hQ_le : ∀ x ∈ Q, x ≤ 20000 := fun x hx => (Finset.le_max' Q x hx).trans hz1_sml
        have hslack : recipSum R138.toFinset - recipSum Q ≤ 195236 / 10 ^ 9 := by
          -- Wait: `195236 / 10^9` vs `195236 / 10^9 + 1 / 10^25`! Check exact `slack0`:
          -- `71*N_R - 105*D_R` actually has `slack0 = 195235.947 / 10^9`, so `slack0 + 1/10^25 < 195236 / 10^9`!
          have hs0_tight : recipSum R138.toFinset - 105 / 71 ≤ 19523599 / 10 ^ 11 := by
            rw [recipSum_R138]
            have hDR0 : (0 : ℚ) < D_R := by rw [← dprod_R138]; exact dprod_pos_rat (fun p hp => R138_prime p (List.mem_toFinset.mp hp))
            have hnat : (71 * N_R - 105 * D_R) * 10 ^ 11 ≤ 19523599 * (71 * D_R) := by decide
            have hlt := R138_basic.2.2.2.2.2
            have hq : ((71 * N_R : ℚ) - 105 * D_R) * 10 ^ 11 ≤ 19523599 * (71 * D_R) := by
              have : ((71 * N_R - 105 * D_R : ℕ) : ℚ) * 10 ^ 11 ≤ 19523599 * (71 * (D_R : ℚ)) := by exact_mod_cast hnat
              rw [Nat.cast_sub hlt.le] at this; push_cast at this; exact this
            rw [div_sub_div _ _ hDR0.ne' (by norm_num), div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have hDQ_pos : (0 : ℚ) < dprod Q := dprod_pos_rat hQ
          have hgap : 105 / 71 - recipSum Q = 11025 / (71 * (dprod Q : ℚ)) := by
            have hpos : (dprod Q : ℚ) ≠ 0 := hDQ_pos.ne'
            field_simp; linarith
          have htiny : 11025 / (71 * (dprod Q : ℚ)) ≤ 1 / 10 ^ 25 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (10 ^ 30 : ℚ) ≤ dprod Q := by exact_mod_cast hDQ_huge
            linarith
          linarith
        have hK := card_sdiff_of_gapTable hQ h3 h5 h7 h71 hQle hslack hg0a
        have hC := count_gt_le_of_slack (r_extra := 2) (C := 1600) (C_max := 4)
          hQ h3 h5 h7 h71 hQle hslack (by norm_num) (by norm_num)
        have hPB := prod_bounds_with_cutoff (r_extra := 2) (K := 15) (C := 1600) (C_max := 4) (B_all := 20000)
          hQle hK hC (fun x hx => hQ_le x (Finset.mem_sdiff.mp hx).1) (by norm_num) (by norm_num) (by norm_num)
        obtain ⟨hTq, hcop, hcert⟩ := unpack_cfCheck hc0a
        exact cf_kill hQ (Subset.refl Q) heqQ (by simp) (by norm_num) (by simp)
          hPB.1 hPB.2 hTq hcop hcert
      · -- LEVEL 0b: `z2 ≤ 20000 < z1 < 10^148`
        push Not at hz1_sml
        have hslack : recipSum R138.toFinset - recipSum W1 ≤ 245236 / 10 ^ 9 := by
          have iz1 : (z1 : ℚ)⁻¹ ≤ (20000 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hz1_sml.le)
          have hs0_tight : recipSum R138.toFinset - 105 / 71 ≤ 19523599 / 10 ^ 11 := by
            rw [recipSum_R138]
            have hDR0 : (0 : ℚ) < D_R := by rw [← dprod_R138]; exact dprod_pos_rat (fun p hp => R138_prime p (List.mem_toFinset.mp hp))
            have hnat : (71 * N_R - 105 * D_R) * 10 ^ 11 ≤ 19523599 * (71 * D_R) := by decide
            have hlt := R138_basic.2.2.2.2.2
            have hq : ((71 * N_R : ℚ) - 105 * D_R) * 10 ^ 11 ≤ 19523599 * (71 * D_R) := by
              have : ((71 * N_R - 105 * D_R : ℕ) : ℚ) * 10 ^ 11 ≤ 19523599 * (71 * (D_R : ℚ)) := by exact_mod_cast hnat
              rw [Nat.cast_sub hlt.le] at this; push_cast at this; exact this
            rw [div_sub_div _ _ hDR0.ne' (by norm_num), div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have hDQ_pos : (0 : ℚ) < dprod Q := dprod_pos_rat hQ
          have hgap : 105 / 71 - recipSum Q = 11025 / (71 * (dprod Q : ℚ)) := by
            have hpos : (dprod Q : ℚ) ≠ 0 := hDQ_pos.ne'
            field_simp; linarith
          have htiny : 11025 / (71 * (dprod Q : ℚ)) ≤ 1 / 10 ^ 25 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (10 ^ 30 : ℚ) ≤ dprod Q := by exact_mod_cast hDQ_huge
            linarith
          linarith
        have hK := card_sdiff_of_gapTable hW1_pr hW1_forb.1 hW1_forb.2.1 hW1_forb.2.2.1 hW1_forb.2.2.2
          (by omega) hslack hg0b
        have hC := count_gt_le_of_slack (r_extra := 1) (C := 1600) (C_max := 2)
          hW1_pr hW1_forb.1 hW1_forb.2.1 hW1_forb.2.2.1 hW1_forb.2.2.2 (by omega) hslack (by norm_num) (by norm_num)
        have hPB := prod_bounds_with_cutoff (r_extra := 1) (K := 11) (C := 1600) (C_max := 2) (B_all := 20000)
          (by omega) hK hC (fun x hx => hW1_le x (Finset.mem_sdiff.mp hx).1) (by norm_num) (by norm_num) (by norm_num)
        have hQ_ins : Q = insert z1 W1 := (Finset.insert_erase hz1Q).symm
        obtain ⟨hH_add, hT_add⟩ := hadd_prod W1 z1 (Finset.notMem_erase z1 Q) (by omega)
        rw [← hQ_ins] at hH_add hT_add
        have hHQ : dprod (R138.toFinset \ Q) ≤ H_0b := hH_add.trans hPB.1
        have hTQ : dprod (R138.toFinset \ Q) * dprod (Q \ R138.toFinset) ≤ T_0b := by
          calc dprod (R138.toFinset \ Q) * dprod (Q \ R138.toFinset)
              ≤ dprod (R138.toFinset \ W1) * (dprod (W1 \ R138.toFinset) * z1) := Nat.mul_le_mul hH_add hT_add
            _ = (dprod (R138.toFinset \ W1) * dprod (W1 \ R138.toFinset)) * z1 := by ring
            _ ≤ T_1a * 10 ^ 148 := Nat.mul_le_mul hPB.2 hz1_big.le
            _ = T_0b := rfl
        obtain ⟨hTq, hcop, hcert⟩ := unpack_cfCheck hc0b
        exact cf_kill hQ (Subset.refl Q) heqQ (by simp) (by norm_num) (by simp)
          hHQ hTQ hTq hcop hcert
  · -- Subcase B: `20000 < z2 < 10^50`
    push Not at hz2_sml
    by_cases hz1_big : 10 ^ 163 ≤ z1
    · -- LEVEL 1b: `20000 < z2 < 10^50`, `10^163 ≤ z1`
      have hslack : recipSum R138.toFinset - recipSum W2 ≤ 245237 / 10 ^ 9 := by
        have iz1 : (z1 : ℚ)⁻¹ ≤ (10 ^ 163 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hz1_big)
        have iz2 : (z2 : ℚ)⁻¹ ≤ (20000 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hz2_sml.le)
        linarith
      have hK := card_sdiff_of_gapTable hW2_pr hW2_forb.1 hW2_forb.2.1 hW2_forb.2.2.1 hW2_forb.2.2.2
        (by omega) hslack hg1b
      have hB := max_out_le_of_r0 hW2_pr hW2_forb.1 hW2_forb.2.1 hW2_forb.2.2.1 hW2_forb.2.2.2
        (by omega) hslack (by norm_num : (245237 / 10 ^ 9 : ℚ) < (821 : ℚ)⁻¹ - ((1027 + 1 : ℕ) : ℚ)⁻¹)
      have hPB := prod_bounds_with_cutoff (r_extra := 0) (K := 5) (C := 1027) (C_max := 0) (B_all := 1027)
        (by omega) hK (by rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x hx; exact Nat.not_lt.mpr (hB x hx)) hB le_rfl (by norm_num) (by norm_num)
      simp only [Nat.add_zero, Nat.sub_zero, pow_zero, mul_one] at hPB
      have hW1_ins : W1 = insert z2 W2 := (Finset.insert_erase hz2W1).symm
      obtain ⟨hH_add, hT_add⟩ := hadd_prod W2 z2 (Finset.notMem_erase z2 W1) (by omega)
      rw [← hW1_ins] at hH_add hT_add
      have hH1b : dprod (R138.toFinset \ W1) ≤ H_1b := hH_add.trans hPB.1
      have hT1b : dprod (R138.toFinset \ W1) * dprod (W1 \ R138.toFinset) ≤ T_1b := by
        calc dprod (R138.toFinset \ W1) * dprod (W1 \ R138.toFinset)
            ≤ dprod (R138.toFinset \ W2) * (dprod (W2 \ R138.toFinset) * z2) := Nat.mul_le_mul hH_add hT_add
          _ = (dprod (R138.toFinset \ W2) * dprod (W2 \ R138.toFinset)) * z2 := by ring
          _ ≤ (821 ^ 5 * 1027 ^ 5) * 10 ^ 50 := Nat.mul_le_mul hPB.2 hz2_big.le
          _ = T_1b := rfl
      obtain ⟨hTq, hcop, hcert⟩ := unpack_cfCheck hc1b
      exact cf_kill hQ hW1_sub heqQ (by rw [hQW1_eq]; simp) (by norm_num)
        (fun z hz => by rw [hQW1_eq] at hz; simp at hz; subst hz; exact hz1_big)
        hH1b hT1b hTq hcop hcert
    · -- LEVEL 0c: `20000 < z2 < 10^50` and `20000 < z1 < 10^163`
      push Not at hz1_big
      have hslack : recipSum R138.toFinset - recipSum W2 ≤ 295236 / 10 ^ 9 := by
        have iz1 : (z1 : ℚ)⁻¹ ≤ (20000 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (hz2_sml.le.trans hz2_le_z1))
        have iz2 : (z2 : ℚ)⁻¹ ≤ (20000 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hz2_sml.le)
        have hs0_tight : recipSum R138.toFinset - 105 / 71 ≤ 19523599 / 10 ^ 11 := by
          rw [recipSum_R138]
          have hDR0 : (0 : ℚ) < D_R := by rw [← dprod_R138]; exact dprod_pos_rat (fun p hp => R138_prime p (List.mem_toFinset.mp hp))
          have hnat : (71 * N_R - 105 * D_R) * 10 ^ 11 ≤ 19523599 * (71 * D_R) := by decide
          have hlt := R138_basic.2.2.2.2.2
          have hq : ((71 * N_R : ℚ) - 105 * D_R) * 10 ^ 11 ≤ 19523599 * (71 * D_R) := by
            have : ((71 * N_R - 105 * D_R : ℕ) : ℚ) * 10 ^ 11 ≤ 19523599 * (71 * (D_R : ℚ)) := by exact_mod_cast hnat
            rw [Nat.cast_sub hlt.le] at this; push_cast at this; exact this
          rw [div_sub_div _ _ hDR0.ne' (by norm_num), div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hDQ_pos : (0 : ℚ) < dprod Q := dprod_pos_rat hQ
        have hgap : 105 / 71 - recipSum Q = 11025 / (71 * (dprod Q : ℚ)) := by
          have hpos : (dprod Q : ℚ) ≠ 0 := hDQ_pos.ne'
          field_simp; linarith
        have htiny : 11025 / (71 * (dprod Q : ℚ)) ≤ 1 / 10 ^ 25 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (10 ^ 30 : ℚ) ≤ dprod Q := by exact_mod_cast hDQ_huge
          linarith
        linarith
      have hK := card_sdiff_of_gapTable hW2_pr hW2_forb.1 hW2_forb.2.1 hW2_forb.2.2.1 hW2_forb.2.2.2
        (by omega) hslack hg0c
      have hB := max_out_le_of_r0 hW2_pr hW2_forb.1 hW2_forb.2.1 hW2_forb.2.2.1 hW2_forb.2.2.2
        (by omega) hslack (by norm_num : (295236 / 10 ^ 9 : ℚ) < (821 : ℚ)⁻¹ - ((1083 + 1 : ℕ) : ℚ)⁻¹)
      have hPB := prod_bounds_with_cutoff (r_extra := 0) (K := 5) (C := 1083) (C_max := 0) (B_all := 1083)
        (by omega) hK (by rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x hx; exact Nat.not_lt.mpr (hB x hx)) hB le_rfl (by norm_num) (by norm_num)
      simp only [Nat.add_zero, Nat.sub_zero, pow_zero, mul_one] at hPB
      have hW1_ins : W1 = insert z2 W2 := (Finset.insert_erase hz2W1).symm
      have hQ_ins : Q = insert z1 W1 := (Finset.insert_erase hz1Q).symm
      obtain ⟨hH1, hT1⟩ := hadd_prod W2 z2 (Finset.notMem_erase z2 W1) (by omega)
      rw [← hW1_ins] at hH1 hT1
      obtain ⟨hH2, hT2⟩ := hadd_prod W1 z1 (Finset.notMem_erase z1 Q) (by omega)
      rw [← hQ_ins] at hH2 hT2
      have hHQ : dprod (R138.toFinset \ Q) ≤ H_0c := (hH2.trans hH1).trans hPB.1
      have hTQ : dprod (R138.toFinset \ Q) * dprod (Q \ R138.toFinset) ≤ T_0c := by
        calc dprod (R138.toFinset \ Q) * dprod (Q \ R138.toFinset)
            ≤ dprod (R138.toFinset \ W2) * ((dprod (W2 \ R138.toFinset) * z2) * z1) :=
              Nat.mul_le_mul (hH2.trans hH1) (hT2.trans (Nat.mul_le_mul_right z1 hT1))
          _ = (dprod (R138.toFinset \ W2) * dprod (W2 \ R138.toFinset)) * z2 * z1 := by ring
          _ ≤ (821 ^ 5 * 1083 ^ 5) * 10 ^ 50 * 10 ^ 163 :=
              Nat.mul_le_mul (Nat.mul_le_mul hPB.2 hz2_big.le) hz1_big.le
          _ = T_0c := rfl
      obtain ⟨hTq, hcop, hcert⟩ := unpack_cfCheck hc0c
      exact cf_kill hQ (Subset.refl Q) heqQ (by simp) (by norm_num) (by simp)
        hHQ hTQ hTq hcop hcert

def first141All : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
   349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
   443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
   647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
   757, 761, 769, 773, 787, 797, 809, 811]

def first4Odd : List ℕ := [3, 5, 7, 11]

theorem first141All_basic :
    first141All.Nodup ∧ first141All.length = 141 ∧
    (∀ p ∈ first141All, 0 < p ∧ p ≤ 811) ∧
    checkCovers first141All 811 [] = true ∧
    307 * (10 ^ 166 * 10 ^ 167) ≤ (listDN first141All).1 := by
  decide

theorem first4Odd_basic :
    first4Odd.Nodup ∧ first4Odd.length = 4 ∧
    (∀ p ∈ first4Odd, 0 < p ∧ p ≤ 11) ∧
    checkCovers first4Odd 11 [2] = true := by
  decide

end FourOdd

/-- **Unconditional pure-kernel barrier for a 4-prime odd side (`|P| = 4, 2 ∉ P`):**
    Any solution to Erdős Problem #307 where `P` has 4 odd primes satisfies
    `145 ≤ (P ∪ Q).card`, `141 ≤ Q.card`, `3 * 10 ^ 335 ≤ ∏ q ∈ Q, q`,
    `4 * 10 ^ 335 ≤ ∏ p ∈ P, p`, and `10 ^ 671 ≤ ∏ r ∈ P ∪ Q, r`
    (strictly improving Bonfioli v1.78.4 Lean 4 `giant_b` from `132` to `145` and
    Phillips C116 refereed from `142` to `145`, while unconditionally certifying `145`
    in pure-kernel Lean 4). -/
theorem erdos307_four_odd_side_ge_145_thm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h4 : P.card = 4) (h2notP : 2 ∉ P)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    145 ≤ (P ∪ Q).card ∧ 141 ≤ Q.card ∧
    (3 * 10 ^ 335 : ℕ) ≤ ∏ q ∈ Q, q ∧
    (4 * 10 ^ 335 : ℕ) ≤ ∏ p ∈ P, p ∧
    (10 ^ 671 : ℕ) ≤ ∏ r ∈ P ∪ Q, r := by
  have hQ141 : 141 ≤ Q.card := by
    by_contra hlt; push Not at hlt
    exact FourOdd.no_four_odd_le_140 hP hQ heq h4 h2notP (by omega)
  have hdisj := solution_disjoint hP hQ heq
  have hU145 : 145 ≤ (P ∪ Q).card := by
    rw [Finset.card_union_of_disjoint hdisj, h4]; omega
  obtain ⟨hnd141, hlen141, hbd141, hcov141, hprod141⟩ := FourOdd.first141All_basic
  have hcov141' := coversUpTo_of_check hcov141
  have hdQ_ge : 307 * 10 ^ 333 ≤ dprod Q := by
    have h1 : dprod FourOdd.first141All.toFinset ≤ dprod Q := by
      refine dprod_ge_of_prefix (M := 811) (by omega) ?_ ?_ ?_
      · intro p hp; exact (hbd141 p (List.mem_toFinset.mp hp)).2
      · intro p hpQ hpnot
        by_contra hlt; push Not at hlt
        exact hpnot (List.mem_toFinset.mpr (hcov141' p (hQ p hpQ) (by omega) (by simp)))
      · rw [List.toFinset_card_of_nodup hnd141, hlen141]; exact hQ141
    rw [(FourOdd.listDN_spec FourOdd.first141All hnd141).1] at h1
    rw [← pow_add, show (166 + 167 : ℕ) = 333 by rfl] at hprod141
    exact hprod141.trans h1
  have hQ_prod : 3 * 10 ^ 335 ≤ ∏ q ∈ Q, q := by
    change 3 * 10 ^ 335 ≤ dprod Q
    have h300 : 3 * 10 ^ 335 ≤ 307 * 10 ^ 333 := by
      have heq335 : 3 * 10 ^ 335 = 300 * 10 ^ 333 := by
        rw [show (335 : ℕ) = 2 + 333 by rfl, pow_add, ← mul_assoc]; congr 1
      rw [heq335]
      exact Nat.mul_le_mul_right _ (by omega)
    exact h300.trans hdQ_ge
  -- Bound `recipSum P ≤ 886 / 1155` to lift `dprod P = csum Q ≥ (1155 / 886) * dprod Q ≥ 4 * 10 ^ 335`
  obtain ⟨hnd4, hlen4, hbd4, hcov4⟩ := FourOdd.first4Odd_basic
  have hcov4' := coversUpTo_of_check hcov4
  have hP_recip : recipSum P ≤ 886 / 1155 := by
    have h1 : recipSum P ≤ recipSum FourOdd.first4Odd.toFinset := by
      refine recipSum_le_of_prefix (M := 11) ?_ ?_ ?_ ?_
      · intro p hp; exact (hbd4 p (List.mem_toFinset.mp hp)).2
      · intro p hp; exact (hbd4 p (List.mem_toFinset.mp hp)).1
      · intro p hpP hpnot
        by_contra hlt; push Not at hlt
        have hnot2 : p ∉ ([2] : List ℕ).toFinset := by
          simp; intro he; exact h2notP (he ▸ hpP)
        exact hpnot (List.mem_toFinset.mpr (hcov4' p (hP p hpP) (by omega) hnot2))
      · rw [List.toFinset_card_of_nodup hnd4, hlen4, h4]
    have hval : recipSum FourOdd.first4Odd.toFinset = 886 / 1155 := by
      simp only [FourOdd.first4Odd, recipSum, List.toFinset_cons, List.toFinset_nil]
      norm_num
    linarith
  have hP_prod : 4 * 10 ^ 335 ≤ ∏ p ∈ P, p := by
    change 4 * 10 ^ 335 ≤ dprod P
    have heq' : 1 = recipSum P * recipSum Q := heq
    have hstr := (solution_structure hP hQ heq').2
    have hmul := dprod_mul_recipSum hQ
    have hP_pos : 0 < recipSum P := by
      by_contra hle; push Not at hle
      have h0 : recipSum P = 0 := le_antisymm hle (recipSum_nonneg P)
      rw [h0, zero_mul] at heq'; norm_num at heq'
    have hQ_recip : (1155 / 886 : ℚ) ≤ recipSum Q := by
      have hQ0 : 0 ≤ recipSum Q := recipSum_nonneg Q
      have h1 : 1 ≤ (886 / 1155 : ℚ) * recipSum Q := by nlinarith [heq', hP_recip]
      linarith
    have hP_q : (1155 / 886 : ℚ) * (dprod Q : ℚ) ≤ (dprod P : ℚ) := by
      have hDP_eq : (dprod P : ℚ) = (dprod Q : ℚ) * recipSum Q := by
        rw [hmul]; exact_mod_cast hstr.symm
      rw [hDP_eq]
      have hDQ0 : (0 : ℚ) ≤ dprod Q := Nat.cast_nonneg _
      nlinarith
    have h886 : 1155 * dprod Q ≤ 886 * dprod P := by
      have hq : (1155 : ℚ) * (dprod Q : ℚ) ≤ (886 : ℚ) * (dprod P : ℚ) := by linarith
      exact_mod_cast hq
    have hnum : 886 * (4 * 10 ^ 335) ≤ 1155 * (307 * 10 ^ 333) := by
      have h1 : 886 * (4 * 10 ^ 335) = 354400 * 10 ^ 333 := by
        rw [show (335 : ℕ) = 2 + 333 by rfl, pow_add, ← mul_assoc, ← mul_assoc]; congr 1
      have h2 : 1155 * (307 * 10 ^ 333) = 354585 * 10 ^ 333 := by
        rw [← mul_assoc]; congr 1
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ (by omega)
    have h886' : 886 * (4 * 10 ^ 335) ≤ 886 * dprod P :=
      hnum.trans ((Nat.mul_le_mul_left 1155 hdQ_ge).trans h886)
    exact Nat.le_of_mul_le_mul_left h886' (by omega)
  have hU_prod : 10 ^ 671 ≤ ∏ r ∈ P ∪ Q, r := by
    rw [Finset.prod_union hdisj]
    have h1 : (4 * 10 ^ 335) * (3 * 10 ^ 335) ≤ (∏ p ∈ P, p) * (∏ q ∈ Q, q) :=
      Nat.mul_le_mul hP_prod hQ_prod
    have h2 : 10 ^ 671 ≤ (4 * 10 ^ 335) * (3 * 10 ^ 335) := by
      have hA : (4 * 10 ^ 335) * (3 * 10 ^ 335) = 12 * 10 ^ 670 := by
        calc (4 * 10 ^ 335) * (3 * 10 ^ 335) = (4 * 3) * (10 ^ 335 * 10 ^ 335) := by
              rw [mul_mul_mul_comm]
          _ = 12 * 10 ^ (335 + 335) := by rw [← pow_add]
          _ = 12 * 10 ^ 670 := by rw [show (335 + 335 : ℕ) = 670 by rfl]
      have hB : (10 ^ 671 : ℕ) = 10 * 10 ^ 670 := by
        rw [show (671 : ℕ) = 1 + 670 by rfl, pow_add, pow_one]
      rw [hA, hB]
      exact Nat.mul_le_mul_right _ (by omega)
    exact h2.trans h1
  exact ⟨hU145, hQ141, hQ_prod, hP_prod, hU_prod⟩

end Erdos307

end
