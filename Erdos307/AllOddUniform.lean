module

public import Erdos307.OddSides
public import Erdos307.AllOddUniformTables

/-!
# Uniform All-Odd Theorem for Sides of Every Odd Cardinality (Erdős #307)

Proves unconditionally in pure-kernel Lean 4 (zero `sorry`, zero `native_decide`) that for an
**all-odd** prime solution (`1 = recipSum P * recipSum Q` and `2 ∉ P ∪ Q`) with `dprod P < dprod Q`:

* `P.card` is odd and `11 ≤ P.card` — the smaller-number side has **at least eleven** prime factors
  (Kovič 2012, Proposition 17: at least nine);
* `1412 ≤ |P ∪ Q|` and `1412 - P.card ≤ Q.card`, `3 ^ (1412 - P.card) ≤ dprod Q`.

Since an odd-cardinality side avoiding `2` forces an all-odd solution (`two_notMem_of_odd_card`), this
is a statement about **every** odd cardinality `k` of a `2`-free side (`odd_side_uniform_thm`): for
all odd `k` at once, such a side forces `2 ∉ Q`, `Odd Q.card`, `|P ∪ Q| ≥ 1412`, and the
smaller-number side of the solution has `≥ 11` primes; in particular a nine-prime `2`-free side is
always the larger-number side (`nine_side_thm`).

**Method.** Write `A = dprod P`, `B = dprod Q`, `s = recipSum P`.  By `solution_structure`, `csum P = B`
and `csum Q = A`, so `s = B / A > 1` when `A < B`.

1. *Parity.* `A`, `B` are odd, so `csum P % 2 = P.card % 2 = 1`: both sides have odd cardinality.
2. *Mass floor.* `recipSum (P ∪ Q) = s + 1 / s ≥ 2` while `recipSum (P ∪ Q) ≤ S_odd(1411) < 2` if
   `|P ∪ Q| ≤ 1411`; so `|P ∪ Q| ≥ 1412` (the pure-mass floor of Bonfioli and Phillips C56).
3. *Kovič's threshold.* `P.erase p` has at most 8 odd primes, so `recipSum (P.erase p) ≤ M_8 < 1`;
   with `recipSum (P.erase p) = s - 1 / p > 1 - 1 / p` this needs `9 ≤ P.card`.
4. *The new step.* If `P.card = 9`, then `P.erase p` has exactly 8 primes and
   `1 - 1 / p < recipSum (P.erase p) ≤ M_8 = mkN8 / mkD8`, i.e. `p * (mkD8 - mkN8) < mkD8`, so every
   prime of `P` is `≤ 957`.  Hence `B = csum P ≤ 9 * 957 ^ 8`.  But step 2 gives `|Q| ≥ 1412 - 9 = 1403`,
   so `B = dprod Q ≥ 3 ^ 1403 > 9 * 957 ^ 8`: a contradiction.  So `P.card` is odd, `≥ 9` and `≠ 9`.

The finite data are kernel-checked in `Erdos307/AllOddUniformTables.lean`.  The counting does **not**
exclude `P.card = 11`: ten odd primes already have mass `> 1`, so the eleventh prime is unbounded
(`witness_k11_unbounded`).
-/

@[expose] public section

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Erdos307
open Finset
open FourOdd
open OddSides

namespace AllOddUniform

/-! ### AM-GM -/

/-- `2 ≤ s + 1 / s` for `0 < s`. -/
theorem two_le_add_one_div {s : ℚ} (hs : 0 < s) : 2 ≤ s + 1 / s := by
  have h : (0 : ℚ) ≤ (s - 1) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
  have h2 : (s - 1) ^ 2 / s = s + 1 / s - 2 := by
    field_simp
    ring
  linarith

/-! ### Parity -/

/-- In an all-odd solution both sides have odd cardinality. -/
theorem odd_cards_of_two_notMem {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2P : 2 ∉ P) (h2Q : 2 ∉ Q) :
    Odd P.card ∧ Odd Q.card := by
  obtain ⟨h1, h2⟩ := solution_structure hP hQ heq
  have hQo : Odd (dprod Q) := dprod_odd_of_two_notMem hQ h2Q
  have hPo : Odd (dprod P) := dprod_odd_of_two_notMem hP h2P
  have a : csum P % 2 = 1 := by rw [h1]; exact Nat.odd_iff.mp hQo
  have b : csum Q % 2 = 1 := by rw [h2]; exact Nat.odd_iff.mp hPo
  have ha : P.card % 2 = 1 := by rw [← csum_mod_two_of_odd hPo]; exact a
  have hb : Q.card % 2 = 1 := by rw [← csum_mod_two_of_odd hQo]; exact b
  exact ⟨Nat.odd_iff.mpr ha, Nat.odd_iff.mpr hb⟩

/-! ### The mass floor `1412` -/

/-- Every element of `R1411` is prime. -/
theorem R1411_all_prime : ∀ p ∈ R1411, p.Prime :=
  primes_of_isPrimeBy (fun p hp => (R1411_bound p hp).2) R1411_prime trial_chain trial_covers
    (by omega)

/-- `R1411` contains every odd prime `≤ 11783`. -/
theorem R1411_covers : ∀ p, p ≤ 11783 → p.Prime → p % 2 = 1 → p ∈ R1411 :=
  covers_of_cert R1411_d0 R1411_cover (by omega)

/-- Pure mass: an all-odd solution has more than 1411 primes in its union. -/
theorem not_card_le_1411 {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2P : 2 ∉ P) (h2Q : 2 ∉ Q) : ¬ (P ∪ Q).card ≤ 1411 := by
  intro hcard
  have hUprime : IsPrimeSet (P ∪ Q) := fun r hr => (Finset.mem_union.mp hr).elim (hP r) (hQ r)
  have hF : ∀ p ∈ P ∪ Q, p % 2 = 1 := fun p hp =>
    (Finset.mem_union.mp hp).elim (odd_of_mem hP h2P p) (odd_of_mem hQ h2Q p)
  have h1 : recipSum (P ∪ Q) ≤ (N1411 : ℚ) / D1411 := by
    have hle : recipSum (P ∪ Q) ≤ recipSum R1411.toFinset :=
      recipSum_le_of_cover hUprime hF (nodup_of_strictInc R1411_inc.1) R1411_bound R1411_covers
        (le_trans hcard R1411_inc.2.le)
    rw [recipSum_listDN R1411_all_prime (nodup_of_strictInc R1411_inc.1) R1411_mass.1] at hle
    exact hle
  have hU : recipSum (P ∪ Q) = recipSum P + recipSum Q :=
    recipSum_union (solution_disjoint hP hQ heq)
  obtain ⟨hp, hpP⟩ := (solution_nonempty heq).1
  have hPpos : 0 < recipSum P := by
    unfold recipSum
    refine Finset.sum_pos (fun p hpp => ?_) ⟨hp, hpP⟩
    have := (hP p hpp).pos
    positivity
  have hQeq : recipSum Q = 1 / recipSum P := by
    rw [eq_div_iff hPpos.ne', mul_comm]
    exact heq.symm
  have hge : 2 ≤ recipSum (P ∪ Q) := by
    rw [hU, hQeq]
    exact two_le_add_one_div hPpos
  have hD : (0 : ℚ) < D1411 := by
    have h : 0 < D1411 := by decide +kernel
    exact_mod_cast h
  have hlt : (N1411 : ℚ) / D1411 < 2 := (div_lt_iff₀ hD).2 (by exact_mod_cast R1411_mass.2)
  linarith

/-! ### Kovič's threshold: a `2`-free side of mass `> 1` has at least 9 primes -/

/-- A `2`-free set of at most 8 primes has reciprocal mass at most `M_8`. -/
theorem recipSum_le_M8 {P : Finset ℕ} (hP : IsPrimeSet P) (h2 : 2 ∉ P) (h8 : P.card ≤ 8) :
    recipSum P ≤ (mkN8 : ℚ) / mkD8 :=
  recipSum_le_of_K hP h2 h8 K8_nodup K8_table.2.1 K8_prime K8_table.2.2.1 K8_covers
    K8_table.2.2.2.2.2.2.1

/-- A `2`-free set of at most 8 primes has mass `< 1`. -/
theorem recipSum_lt_one_of_card_le_eight {P : Finset ℕ} (hP : IsPrimeSet P) (h2 : 2 ∉ P)
    (h8 : P.card ≤ 8) : recipSum P < 1 := by
  have hD : (0 : ℚ) < mkD8 := by
    have h : 0 < mkD8 := by decide +kernel
    exact_mod_cast h
  have hlt : (mkN8 : ℚ) / mkD8 < 1 := (div_lt_one hD).2 (by exact_mod_cast K8_table.2.2.2.2.2.2.2.1)
  exact (recipSum_le_M8 hP h2 h8).trans_lt hlt

/-- Kovič (2012), Proposition 17: a `2`-free set of mass `> 1` has at least 9 primes. -/
theorem nine_le_of_mass_gt {P : Finset ℕ} (hP : IsPrimeSet P) (h2 : 2 ∉ P) (hgt : 1 < recipSum P) :
    9 ≤ P.card := by
  by_contra h
  have hlt := recipSum_lt_one_of_card_le_eight hP h2 (by omega)
  linarith

/-! ### The new step: a 9-prime `2`-free side of mass `> 1` has all primes `≤ 957` -/

/-- If `P` has 9 `2`-free primes and mass `> 1`, every prime of `P` is at most `957`. -/
theorem prime_le_957 {P : Finset ℕ} (hP : IsPrimeSet P) (h2 : 2 ∉ P) (h9 : P.card = 9)
    (hgt : 1 < recipSum P) : ∀ p ∈ P, p ≤ 957 := by
  intro p hp
  have hE : (P.erase p).card = 8 := by rw [Finset.card_erase_of_mem hp, h9]
  have hmass : recipSum (P.erase p) ≤ (mkN8 : ℚ) / mkD8 :=
    recipSum_le_of_K (fun q hq => hP q (mem_of_mem_erase hq)) (fun hq => h2 (mem_of_mem_erase hq))
      (le_of_eq hE) K8_nodup K8_table.2.1 K8_prime K8_table.2.2.1 K8_covers K8_table.2.2.2.2.2.2.1
  have hsub : recipSum (P.erase p) + (p : ℚ)⁻¹ = recipSum P := recipSum_erase_add hp
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (hP p hp).pos
  have hD : (0 : ℚ) < mkD8 := by
    have h : 0 < mkD8 := by decide +kernel
    exact_mod_cast h
  have key : (1 : ℚ) - (p : ℚ)⁻¹ < (mkN8 : ℚ) / mkD8 := by linarith
  have hmul := mul_lt_mul_of_pos_right key (mul_pos hp0 hD)
  have hs1 : ((1 : ℚ) - (p : ℚ)⁻¹) * ((p : ℚ) * (mkD8 : ℚ)) = ((p : ℚ) - 1) * (mkD8 : ℚ) := by
    field_simp
  have hs2 : ((mkN8 : ℚ) / (mkD8 : ℚ)) * ((p : ℚ) * (mkD8 : ℚ)) = (p : ℚ) * (mkN8 : ℚ) := by
    field_simp
  rw [hs1, hs2] at hmul
  have hle : mkN8 ≤ mkD8 := K8_table.2.2.2.2.2.2.2.1.le
  have hq : ((p * mkD8 : ℕ) : ℚ) < ((p * mkN8 + mkD8 : ℕ) : ℚ) := by
    push_cast
    nlinarith [hmul]
  have hn : p * mkD8 < p * mkN8 + mkD8 := by exact_mod_cast hq
  have hn' : p * (mkD8 - mkN8) < mkD8 := by
    rw [Nat.mul_sub p mkD8 mkN8]
    have hD0 : 0 < mkD8 := by decide +kernel
    omega
  by_contra h957
  have h958 : 958 ≤ p := by omega
  have hle2 : mkD8 ≤ p * (mkD8 - mkN8) :=
    K8_table.2.2.2.2.2.2.2.2.2.trans (Nat.mul_le_mul_right _ h958)
  omega

/-- A 9-element set of numbers `≤ 957` has `csum` at most `9 * 957 ^ 8`. -/
theorem csum_le_of_card_nine {P : Finset ℕ} (h9 : P.card = 9) (hb : ∀ p ∈ P, p ≤ 957) :
    csum P ≤ 9 * 957 ^ 8 := by
  have hterm : ∀ p ∈ P, ∏ r ∈ P.erase p, r ≤ 957 ^ 8 := by
    intro p hp
    calc ∏ r ∈ P.erase p, r ≤ ∏ _r ∈ P.erase p, 957 :=
          Finset.prod_le_prod fun r hr => hb r (mem_of_mem_erase hr)
      _ = 957 ^ (P.erase p).card := Finset.prod_const _
      _ = 957 ^ 8 := by rw [Finset.card_erase_of_mem hp, h9]
  have hsum : csum P ≤ ∑ _p ∈ P, 957 ^ 8 := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul, h9] at hsum
  exact hsum

/-- A `2`-free set of primes has product at least `3 ^ |S|`. -/
theorem three_pow_le_dprod {S : Finset ℕ} (hS : IsPrimeSet S) (h2 : 2 ∉ S) :
    3 ^ S.card ≤ dprod S := by
  have h3 : ∀ p ∈ S, 3 ≤ p := by
    intro p hp
    have hodd : p % 2 = 1 := odd_of_mem hS h2 p hp
    have h2le := (hS p hp).two_le
    omega
  unfold dprod
  calc 3 ^ S.card = ∏ _p ∈ S, 3 := by simp
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod h3

/-- The smaller-number side of an all-odd solution does not have exactly 9 primes. -/
theorem not_nine_smaller {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2P : 2 ∉ P) (h2Q : 2 ∉ Q)
    (hlt : dprod P < dprod Q) (h9 : P.card = 9) : False := by
  have hgt : 1 < recipSum P := by
    rw [recipSum_eq_div hP, (solution_structure hP hQ heq).1, lt_div_iff₀ (dprod_pos_rat hP), one_mul]
    exact_mod_cast hlt
  have hb := prime_le_957 hP h2P h9 hgt
  have hcof : csum P ≤ 9 * 957 ^ 8 := csum_le_of_card_nine h9 hb
  have hcard := not_card_le_1411 hP hQ heq h2P h2Q
  have hcardU : (P ∪ Q).card = P.card + Q.card :=
    Finset.card_union_of_disjoint (solution_disjoint hP hQ heq)
  have hQc : 1403 ≤ Q.card := by omega
  -- the exponent is passed through a variable so that the elaborator never evaluates `3 ^ 1403`
  obtain ⟨n, hn⟩ : ∃ n, 1403 = n := ⟨1403, rfl⟩
  rw [hn] at hQc
  have h1 : 3 ^ n ≤ dprod Q := (Nat.pow_le_pow_right (by decide : 0 < 3) hQc).trans
    (three_pow_le_dprod hQ h2Q)
  rw [← hn] at h1
  have hstr : csum P = dprod Q := (solution_structure hP hQ heq).1
  have hle2 : 9 * 957 ^ 8 < dprod Q := lt_of_lt_of_le cofactor_lt h1
  have hchain : csum P < dprod Q := lt_of_le_of_lt hcof hle2
  rw [hstr] at hchain
  exact absurd hchain (lt_irrefl _)

/-! ### Main theorems -/

/-- **Uniform all-odd theorem, smaller-number side.** If `(P, Q)` is an all-odd prime solution with
`dprod P < dprod Q`, then `P` has odd cardinality `≥ 11`, `|P ∪ Q| ≥ 1412`,
`1412 - P.card ≤ Q.card` and `3 ^ (1412 - P.card) ≤ dprod Q`. -/
theorem smaller_side_thm {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2P : 2 ∉ P) (h2Q : 2 ∉ Q) (hlt : dprod P < dprod Q) :
    Odd P.card ∧ 11 ≤ P.card ∧ 1412 ≤ (P ∪ Q).card ∧ 1412 - P.card ≤ Q.card ∧
      3 ^ (1412 - P.card) ≤ dprod Q := by
  have hgt : 1 < recipSum P := by
    rw [recipSum_eq_div hP, (solution_structure hP hQ heq).1, lt_div_iff₀ (dprod_pos_rat hP), one_mul]
    exact_mod_cast hlt
  have h9 : 9 ≤ P.card := nine_le_of_mass_gt hP h2P hgt
  have hodd := (odd_cards_of_two_notMem hP hQ heq h2P h2Q).1
  have hne : P.card ≠ 9 := fun h => not_nine_smaller hP hQ heq h2P h2Q hlt h
  have hmod : P.card % 2 = 1 := Nat.odd_iff.mp hodd
  have h11 : 11 ≤ P.card := by omega
  have hcard := not_card_le_1411 hP hQ heq h2P h2Q
  have hcardU : (P ∪ Q).card = P.card + Q.card :=
    Finset.card_union_of_disjoint (solution_disjoint hP hQ heq)
  have hQc : 1412 - P.card ≤ Q.card := by omega
  exact ⟨hodd, h11, by omega, hQc,
    (Nat.pow_le_pow_right (by decide : 0 < 3) hQc).trans (three_pow_le_dprod hQ h2Q)⟩

/-- Symmetric version of `smaller_side_thm`. -/
theorem smaller_side_symm_thm {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h2P : 2 ∉ P) (h2Q : 2 ∉ Q) (hlt : dprod Q < dprod P) :
    Odd Q.card ∧ 11 ≤ Q.card ∧ 1412 ≤ (P ∪ Q).card ∧ 1412 - Q.card ≤ P.card ∧
      3 ^ (1412 - Q.card) ≤ dprod P := by
  have heq' : 1 = recipSum Q * recipSum P := by rw [mul_comm]; exact heq
  obtain ⟨a, b, c, d, e⟩ := smaller_side_thm hQ hP heq' h2Q h2P hlt
  rw [union_comm] at c
  exact ⟨a, b, c, d, e⟩

/-- **A nine-prime `2`-free side is the larger-number side.** -/
theorem nine_side_thm {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h9 : P.card = 9) (h2 : 2 ∉ P) :
    2 ∉ Q ∧ dprod Q < dprod P ∧ 1403 ≤ Q.card := by
  have h2Q : 2 ∉ Q := two_notMem_of_odd_card hP hQ heq (by rw [h9]; exact Nat.odd_iff.mpr rfl)
  have hne : dprod P ≠ dprod Q := dprod_ne_dprod hP hQ heq
  have hlt : dprod Q < dprod P := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_nine_smaller hP hQ heq h2 h2Q h h9).elim
    · exact h
  obtain ⟨_, _, _, hQc, _⟩ := smaller_side_symm_thm hP hQ heq h2 h2Q hlt
  exact ⟨h2Q, hlt, by omega⟩

/-! ### Uniform statement for sides of every odd cardinality -/

/-- **Uniform theorem for every odd cardinality `k`.** If the side `P` has odd cardinality and avoids
`2` (so the solution is all-odd), then `Q` has odd cardinality, `|P ∪ Q| ≥ 1412`, and the
smaller-number side of the solution has at least 11 primes. -/
theorem odd_side_uniform_thm {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (hodd : Odd P.card) (h2 : 2 ∉ P) :
    2 ∉ Q ∧ Odd Q.card ∧ 1412 ≤ (P ∪ Q).card ∧
      (dprod P < dprod Q → 11 ≤ P.card ∧ 1412 - P.card ≤ Q.card ∧
        3 ^ (1412 - P.card) ≤ dprod Q) ∧
      (dprod Q < dprod P → 11 ≤ Q.card ∧ 1412 - Q.card ≤ P.card ∧
        3 ^ (1412 - Q.card) ≤ dprod P) := by
  have h2Q : 2 ∉ Q := two_notMem_of_odd_card hP hQ heq hodd
  obtain ⟨hPo, hQo⟩ := odd_cards_of_two_notMem hP hQ heq h2 h2Q
  have hcard := not_card_le_1411 hP hQ heq h2 h2Q
  refine ⟨h2Q, hQo, by omega, ?_, ?_⟩
  · intro hlt
    obtain ⟨_, h11, _, hQc, hpow⟩ := smaller_side_thm hP hQ heq h2 h2Q hlt
    exact ⟨h11, hQc, hpow⟩
  · intro hlt
    obtain ⟨_, h11, _, hPc, hpow⟩ := smaller_side_symm_thm hP hQ heq h2 h2Q hlt
    exact ⟨h11, hPc, hpow⟩

/-! ### Controls -/

/-- Necessity of the `2`-free hypothesis: with `2` allowed, three primes already have mass `> 1`,
so no nine- (or eleven-) prime threshold exists for sides containing `2`. -/
theorem witness_two_breaks_threshold : 1 < recipSum ({2, 3, 5} : Finset ℕ) ∧
    ({2, 3, 5} : Finset ℕ).card = 3 := by
  norm_num [recipSum]

/-- The limit of the method: ten odd primes already have mass `> 1`, so an eleven-prime `2`-free set
of mass `> 1` can contain a prime far above `957`.  The counting step of `not_nine_smaller` therefore
does not exclude `P.card = 11`. -/
theorem witness_k11_unbounded :
    1 < recipSum ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 56827} : Finset ℕ) ∧
      957 < (56827 : ℕ) ∧ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 56827} : Finset ℕ).card = 11 ∧
      2 ∉ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 56827} : Finset ℕ) := by
  norm_num [recipSum]

/-- Sharpness of the pure-mass floor: the first 1412 odd primes have mass `> 2`, so pure mass stops
at `1412` (the floor `1414` of Phillips C56 needs the Legendre certificate). -/
theorem two_lt_S_odd_1412 : 2 < (N1412 : ℚ) / D1412 := by
  have hD : (0 : ℚ) < D1412 := by
    have h : 0 < D1412 := by decide +kernel
    exact_mod_cast h
  exact (lt_div_iff₀ hD).2 (by exact_mod_cast R1412_mass.2)

/-- Non-vacuity of the side hypotheses of `smaller_side_thm` (`dprod P < dprod Q`, all-odd) for
prime sets; this pair is not a solution, so it witnesses nothing about the statement itself. -/
theorem witness_side_hypotheses : dprod {3, 5, 7} < dprod {11, 13} ∧
    1 ≠ recipSum {3, 5, 7} * recipSum {11, 13} := by
  norm_num [recipSum, dprod]

end AllOddUniform

/-! ### Public forms -/

/-- Parity and the pure-mass floor for all-odd solutions: both sides have odd cardinality and the
union has at least `1412` primes. -/
theorem erdos307_all_odd_cards_and_floor_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (h2 : 2 ∉ P ∪ Q) :
    Odd P.card ∧ Odd Q.card ∧ 1412 ≤ (P ∪ Q).card := by
  have h2P : 2 ∉ P := fun h => h2 (mem_union_left Q h)
  have h2Q : 2 ∉ Q := fun h => h2 (mem_union_right P h)
  obtain ⟨h1, h2'⟩ := AllOddUniform.odd_cards_of_two_notMem hP hQ heq h2P h2Q
  exact ⟨h1, h2', by
    have := AllOddUniform.not_card_le_1411 hP hQ heq h2P h2Q
    omega⟩

/-- **The smaller-number side of an all-odd solution has at least eleven prime factors**
(Kovič 2012, Proposition 17: at least nine). -/
theorem erdos307_all_odd_smaller_side_ge_11_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (h2 : 2 ∉ P ∪ Q) :
    (dprod P < dprod Q → 11 ≤ P.card) ∧ (dprod Q < dprod P → 11 ≤ Q.card) := by
  have h2P : 2 ∉ P := fun h => h2 (mem_union_left Q h)
  have h2Q : 2 ∉ Q := fun h => h2 (mem_union_right P h)
  exact ⟨fun hlt => (AllOddUniform.smaller_side_thm hP hQ heq h2P h2Q hlt).2.1,
    fun hlt => (AllOddUniform.smaller_side_symm_thm hP hQ heq h2P h2Q hlt).2.1⟩

/-- **Uniform all-odd theorem, smaller-number side `P`**: odd cardinality `≥ 11`, `|P ∪ Q| ≥ 1412`,
`1412 - |P| ≤ |Q|` and `3 ^ (1412 - |P|) ≤ ∏ Q`. -/
theorem erdos307_all_odd_smaller_side_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (h2 : 2 ∉ P ∪ Q)
    (hlt : dprod P < dprod Q) :
    Odd P.card ∧ 11 ≤ P.card ∧ 1412 ≤ (P ∪ Q).card ∧ 1412 - P.card ≤ Q.card ∧
      3 ^ (1412 - P.card) ≤ dprod Q :=
  AllOddUniform.smaller_side_thm hP hQ heq (fun h => h2 (mem_union_left Q h))
    (fun h => h2 (mem_union_right P h)) hlt

/-- Symmetric version of `erdos307_all_odd_smaller_side_thm` (the smaller-number side is `Q`). -/
theorem erdos307_all_odd_smaller_side_symm_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (h2 : 2 ∉ P ∪ Q)
    (hlt : dprod Q < dprod P) :
    Odd Q.card ∧ 11 ≤ Q.card ∧ 1412 ≤ (P ∪ Q).card ∧ 1412 - Q.card ≤ P.card ∧
      3 ^ (1412 - Q.card) ≤ dprod P :=
  AllOddUniform.smaller_side_symm_thm hP hQ heq (fun h => h2 (mem_union_left Q h))
    (fun h => h2 (mem_union_right P h)) hlt

/-- **A nine-prime `2`-free side is the larger-number side**: `2 ∉ Q`, `∏ Q < ∏ P`, `1403 ≤ |Q|`. -/
theorem erdos307_odd_side_nine_thm {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (h9 : P.card = 9) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ dprod Q < dprod P ∧ 1403 ≤ Q.card :=
  AllOddUniform.nine_side_thm hP hQ heq h9 h2notP

/-- **Uniform theorem for every odd cardinality `k` of a `2`-free side `P`**: `2 ∉ Q`, `Odd Q.card`,
`|P ∪ Q| ≥ 1412`, and whichever side `S` is the smaller number has at least 11 primes and leaves the
opposite side at least `1412 - |S|` primes (truncated `ℕ`-subtraction). -/
theorem erdos307_odd_side_uniform_thm {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (hodd : Odd P.card) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ Odd Q.card ∧ 1412 ≤ (P ∪ Q).card ∧
      (dprod P < dprod Q → 11 ≤ P.card ∧ 1412 - P.card ≤ Q.card) ∧
      (dprod Q < dprod P → 11 ≤ Q.card ∧ 1412 - Q.card ≤ P.card) := by
  obtain ⟨h2Q, hQo, hfloor, h1, h2⟩ :=
    AllOddUniform.odd_side_uniform_thm hP hQ heq hodd h2notP
  exact ⟨h2Q, hQo, hfloor, fun hlt => ⟨(h1 hlt).1, (h1 hlt).2.1⟩,
    fun hlt => ⟨(h2 hlt).1, (h2 hlt).2.1⟩⟩

/-- Symmetric version of `erdos307_odd_side_uniform_thm` (the odd-cardinality `2`-free side is `Q`). -/
theorem erdos307_odd_side_uniform_symm_thm {P Q : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q) (hodd : Odd Q.card) (h2notQ : 2 ∉ Q) :
    2 ∉ P ∧ Odd P.card ∧ 1412 ≤ (P ∪ Q).card ∧
      (dprod P < dprod Q → 11 ≤ P.card ∧ 1412 - P.card ≤ Q.card) ∧
      (dprod Q < dprod P → 11 ≤ Q.card ∧ 1412 - Q.card ≤ P.card) := by
  have heq' : 1 = recipSum Q * recipSum P := by rw [mul_comm]; exact heq
  obtain ⟨h2P, hPo, hfloor, h1, h2⟩ :=
    AllOddUniform.odd_side_uniform_thm hQ hP heq' hodd h2notQ
  refine ⟨h2P, hPo, ?_, ?_, ?_⟩
  · rw [union_comm] at hfloor
    exact hfloor
  · exact fun hlt => ⟨(h2 hlt).1, (h2 hlt).2.1⟩
  · exact fun hlt => ⟨(h1 hlt).1, (h1 hlt).2.1⟩

end Erdos307

end
