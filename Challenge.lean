module

public import Mathlib

/-!
# Challenge Statements for Erdős Problem #307 (`FourOddSide` + `TwoTail` + `OddSides` + `AllOddUniform` + `SmallerSide`)

High-trust challenge file importing only `Mathlib`. Every theorem below is stated against the
exact equation of `FormalConjectures/ErdosProblems/307.lean`
(`google-deepmind/formal-conjectures`, commit `c92e9b90b5f9d2f433d49516ab938480f6260764`):
`1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)`.

The full Erdős Problem #307 existence question remains open and is not claimed here.
The thirty `sorry` terms below are the deliberate statement holes verified against `Solution.lean`.
-/

@[expose] public section

namespace Erdos307

open scoped Finset

/-- Product of the elements of a finite set of natural numbers (verbatim from `Erdos307/Basic.lean`). -/
def dprod (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

/-- Arithmetic derivative `∑_{p ∈ S} ∏_{r ∈ S \ {p}} r` of a squarefree product (verbatim from `Erdos307/Basic.lean`). -/
def csum (S : Finset ℕ) : ℕ := ∑ p ∈ S, ∏ r ∈ S.erase p, r

/-- The first 59 primes (up to 277), verbatim from `Erdos307/TwoTail.lean`. -/
def first59Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277]

/-- Four-prime odd side barrier: if `P` has 4 odd primes in a solution `(P, Q)`, then
    `145 ≤ |P ∪ Q|`, `141 ≤ |Q|`, `3 * 10^335 ≤ ∏ Q`, `4 * 10^335 ≤ ∏ P`, and `10^671 ≤ ∏(P ∪ Q)`. -/
theorem erdos307_four_odd_side_ge_145 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h4 : P.card = 4) (h2notP : 2 ∉ P)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    145 ≤ (P ∪ Q).card ∧ 141 ≤ Q.card ∧
    (3 * 10 ^ 335 : ℕ) ≤ ∏ q ∈ Q, q ∧
    (4 * 10 ^ 335 : ℕ) ≤ ∏ p ∈ P, p ∧
    (10 ^ 671 : ℕ) ≤ ∏ r ∈ P ∪ Q, r := by
  sorry

/-- Symmetric four-prime odd side barrier when `Q` is the 4-prime odd side. -/
theorem erdos307_four_odd_side_ge_145_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h4 : Q.card = 4) (h2notQ : 2 ∉ Q)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    145 ≤ (P ∪ Q).card ∧ 141 ≤ P.card ∧
    (3 * 10 ^ 335 : ℕ) ≤ ∏ p ∈ P, p ∧
    (4 * 10 ^ 335 : ℕ) ≤ ∏ q ∈ Q, q ∧
    (10 ^ 671 : ℕ) ≤ ∏ r ∈ P ∪ Q, r := by
  sorry

/-- Global mod-4 law: if `2 ∈ P ∪ Q`, then `|{p ∈ P ∪ Q : p ≡ 1 (mod 4)}| ≡ 2 (mod 4)`
    (previously established by Bonfioli `OneModFour.lean` and Phillips C57). -/
theorem erdos307_mod4_law {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (h2 : 2 ∈ P ∪ Q) :
    ((P ∪ Q).filter (fun p => p % 4 = 1)).card % 4 = 2 := by
  sorry

/-- Quadratic character from `z^2 = k * u * v + d * (u + v)` at `L = d + k * u`
    (self-contained port of Qiao's `norm_character`, commit `658eb1e6`). -/
theorem twoTail_norm_character {d k u v z : ℕ}
    (hd : Even d) (hk : Odd k) (hu : Odd u)
    (hdk : d.Coprime k) (hud : u.Coprime d)
    (hz : z ^ 2 = k * u * v + d * (u + v)) :
    (k % 4 = 3 → jacobiSym (d : ℤ) k = 1) ∧
    (k % 4 = 1 → jacobiSym (d : ℤ) k = ZMod.χ₄ (d + k * u : ℕ)) := by
  sorry

/-- Unified Two-Tail + Mod-4 core obstruction across both `k % 4 = 3` and `k % 4 = 1`. -/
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
                 (b1 % 2 = 1 → False)) := by
  sorry

/-- Height-independent exclusion of every `b1 % 4 = 3` prime core `S ∋ 2` with two arbitrary primes `u, v ∉ S`. -/
theorem erdos307_twoTail_b1_mod4_ne_three {P Q S : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hU : P ∪ Q = (S ∪ {u}) ∪ {v}) (h2 : 2 ∈ S)
    (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v)
    (hb3 : (S.filter (fun p => p % 4 = 1)).card % 4 = 3) : False := by
  sorry

/-- Height-independent exclusion of `first59Primes` with any two additional primes `u, v`. -/
theorem erdos307_first59_twoTail_impossible {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hU : P ∪ Q = (first59Primes.toFinset ∪ {u}) ∪ {v})
    (hu : u ∉ first59Primes.toFinset) (hv : v ∉ first59Primes.toFinset) (hne : u ≠ v) : False := by
  sorry

/-- Reproduction of the upstream `FormalConjectures/ErdosProblems/307.lean` `erdos_307.barrier`
    (originally due to Bonfioli) for exact statement correspondence. -/
theorem erdos307_barrier_59 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) (hQne : Q.Nonempty)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    59 ≤ #(P ∪ Q) ∧ (4 * 10 ^ 112 : ℚ) ≤ (∏ p ∈ P, (p : ℚ)) ^ 2 := by
  sorry

/-- Parity law for odd sides: if `P` has odd cardinality and `2 ∉ P`, then `2 ∉ P ∪ Q` (the solution
is all-odd). -/
theorem erdos307_odd_side_forces_all_odd {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hodd : Odd P.card) (h2notP : 2 ∉ P) : 2 ∉ P ∪ Q := by
  sorry

/-- All-odd barrier for an odd-cardinality side (`Odd P.card`, `2 ∉ P`, so a side of odd primes) of at
    most three primes (`P.card ≤ 3`); `N_3 = 5763`. -/
theorem erdos307_odd_side_le_three_ge_5763 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : P.card ≤ 3) (hodd : Odd P.card) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ 5763 ≤ (P ∪ Q).card ∧ 5760 ≤ Q.card := by
  sorry

/-- All-odd barrier for an odd-cardinality side (`Odd P.card`, `2 ∉ P`, so a side of odd primes) of at
    most five primes (`P.card ≤ 5`); `N_5 = 1802`. -/
theorem erdos307_odd_side_le_five_ge_1802 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : P.card ≤ 5) (hodd : Odd P.card) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ 1802 ≤ (P ∪ Q).card ∧ 1797 ≤ Q.card := by
  sorry

/-- All-odd barrier for an odd-cardinality side (`Odd P.card`, `2 ∉ P`, so a side of odd primes) of at
    most seven primes (`P.card ≤ 7`); `N_7 = 1437`. -/
theorem erdos307_odd_side_le_seven_ge_1437 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : P.card ≤ 7) (hodd : Odd P.card) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ 1437 ≤ (P ∪ Q).card ∧ 1430 ≤ Q.card := by
  sorry

/-- Symmetric version of `erdos307_odd_side_le_three_ge_5763`: the odd-cardinality side (`Odd Q.card`,
    `2 ∉ Q`) of at most three primes (`Q.card ≤ 3`) is `Q`. -/
theorem erdos307_odd_side_le_three_ge_5763_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : Q.card ≤ 3) (hodd : Odd Q.card) (h2notQ : 2 ∉ Q) :
    2 ∉ P ∧ 5763 ≤ (P ∪ Q).card ∧ 5760 ≤ P.card := by
  sorry

/-- Symmetric version of `erdos307_odd_side_le_five_ge_1802`: the odd-cardinality side (`Odd Q.card`,
    `2 ∉ Q`) of at most five primes (`Q.card ≤ 5`) is `Q`. -/
theorem erdos307_odd_side_le_five_ge_1802_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : Q.card ≤ 5) (hodd : Odd Q.card) (h2notQ : 2 ∉ Q) :
    2 ∉ P ∧ 1802 ≤ (P ∪ Q).card ∧ 1797 ≤ P.card := by
  sorry

/-- Symmetric version of `erdos307_odd_side_le_seven_ge_1437`: the odd-cardinality side (`Odd Q.card`,
    `2 ∉ Q`) of at most seven primes (`Q.card ≤ 7`) is `Q`. -/
theorem erdos307_odd_side_le_seven_ge_1437_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : Q.card ≤ 7) (hodd : Odd Q.card) (h2notQ : 2 ∉ Q) :
    2 ∉ P ∧ 1437 ≤ (P ∪ Q).card ∧ 1430 ≤ P.card := by
  sorry

/-- All-odd solutions (`2 ∉ P ∪ Q`): both sides have odd cardinality and the union has at least `1412`
    primes (pure mass: `s + 1/s ≥ 2` and the first 1411 odd primes have reciprocal mass `< 2`). -/
theorem erdos307_all_odd_cards_and_floor {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) (h2 : 2 ∉ P ∪ Q) :
    Odd P.card ∧ Odd Q.card ∧ 1412 ≤ (P ∪ Q).card := by
  sorry

/-- **The smaller-number side of an all-odd solution has at least eleven prime factors**
    (Kovič 2012, Proposition 17: at least nine). -/
theorem erdos307_all_odd_smaller_side_ge_11 {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) (h2 : 2 ∉ P ∪ Q) :
    (∏ p ∈ P, p < ∏ q ∈ Q, q → 11 ≤ P.card) ∧ (∏ q ∈ Q, q < ∏ p ∈ P, p → 11 ≤ Q.card) := by
  sorry

/-- Uniform all-odd theorem for the smaller-number side `P` (`∏ P < ∏ Q`): `P` has odd cardinality
    `≥ 11`, `|P ∪ Q| ≥ 1412`, `1412 - |P| ≤ |Q|` and `3 ^ (1412 - |P|) ≤ ∏ Q`. -/
theorem erdos307_all_odd_smaller_side {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (h2 : 2 ∉ P ∪ Q) (hlt : ∏ p ∈ P, p < ∏ q ∈ Q, q) :
    Odd P.card ∧ 11 ≤ P.card ∧ 1412 ≤ (P ∪ Q).card ∧ 1412 - P.card ≤ Q.card ∧
      3 ^ (1412 - P.card) ≤ ∏ q ∈ Q, q := by
  sorry

/-- Symmetric version of `erdos307_all_odd_smaller_side`: the smaller-number side is `Q`. -/
theorem erdos307_all_odd_smaller_side_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (h2 : 2 ∉ P ∪ Q) (hlt : ∏ q ∈ Q, q < ∏ p ∈ P, p) :
    Odd Q.card ∧ 11 ≤ Q.card ∧ 1412 ≤ (P ∪ Q).card ∧ 1412 - Q.card ≤ P.card ∧
      3 ^ (1412 - Q.card) ≤ ∏ p ∈ P, p := by
  sorry

/-- **A nine-prime side avoiding `2` is the larger-number side**: `2 ∉ Q`, `∏ Q < ∏ P`, `1403 ≤ |Q|`. -/
theorem erdos307_odd_side_nine {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (h9 : P.card = 9) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ ∏ q ∈ Q, q < ∏ p ∈ P, p ∧ 1403 ≤ Q.card := by
  sorry

/-- **Uniform theorem for every odd cardinality `k` of a side `P` avoiding `2`**: `2 ∉ Q`, `Odd Q.card`,
    `|P ∪ Q| ≥ 1412`, and whichever side `S` of the solution has the smaller product has at least 11
    primes and leaves the opposite side at least `1412 - |S|` primes (truncated `ℕ`-subtraction). -/
theorem erdos307_odd_side_uniform {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hodd : Odd P.card) (h2notP : 2 ∉ P) :
    2 ∉ Q ∧ Odd Q.card ∧ 1412 ≤ (P ∪ Q).card ∧
      (∏ p ∈ P, p < ∏ q ∈ Q, q → 11 ≤ P.card ∧ 1412 - P.card ≤ Q.card) ∧
      (∏ q ∈ Q, q < ∏ p ∈ P, p → 11 ≤ Q.card ∧ 1412 - Q.card ≤ P.card) := by
  sorry

/-- Symmetric version of `erdos307_odd_side_uniform`: the odd-cardinality side avoiding `2` is `Q`. -/
theorem erdos307_odd_side_uniform_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hodd : Odd Q.card) (h2notQ : 2 ∉ Q) :
    2 ∉ P ∧ Odd P.card ∧ 1412 ≤ (P ∪ Q).card ∧
      (∏ p ∈ P, p < ∏ q ∈ Q, q → 11 ≤ P.card ∧ 1412 - P.card ≤ Q.card) ∧
      (∏ q ∈ Q, q < ∏ p ∈ P, p → 11 ≤ Q.card ∧ 1412 - Q.card ≤ P.card) := by
  sorry

/-! ### 6. The location of the prime `2` across every solution — added in `v0.4.0`

No hypothesis on the prime `2`: `P` is the smaller-number side of any solution
(`∏ P ≤ ∏ Q`). Proof module: `Erdos307/SmallerSide.lean`.
-/
/-- **The smaller-number side of any solution contains the prime `2` or has at least ten prime
factors** (at least eleven when their number is odd). No hypothesis on the prime `2`. -/
theorem erdos307_smaller_side_two_or_ge_ten {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : ∏ p ∈ P, p ≤ ∏ q ∈ Q, q) :
    2 ∈ P ∨ (10 ≤ P.card ∧ (Odd P.card → 11 ≤ P.card)) := by
  sorry

/-- Symmetric form of `erdos307_smaller_side_two_or_ge_ten`: the smaller-number side is `Q`. -/
theorem erdos307_smaller_side_two_or_ge_ten_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : ∏ q ∈ Q, q ≤ ∏ p ∈ P, p) :
    2 ∈ Q ∨ (10 ≤ Q.card ∧ (Odd Q.card → 11 ≤ Q.card)) := by
  sorry

/-- **A smaller-number side avoiding `2`**: odd cardinality, and the solution is all-odd (at least
eleven primes, `|P ∪ Q| ≥ 1412`); or even cardinality, and then `2 ∈ Q`, `10 ≤ |P|` and `Q ≠ {2}`. -/
theorem erdos307_two_free_smaller_side {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) (h2notP : 2 ∉ P)
    (hle : ∏ p ∈ P, p ≤ ∏ q ∈ Q, q) :
    (Odd P.card ∧ 2 ∉ Q ∧ 11 ≤ P.card ∧ 1412 ≤ (P ∪ Q).card) ∨
      (Even P.card ∧ 2 ∈ Q ∧ 10 ≤ P.card ∧ Q.card ≠ 1) := by
  sorry

/-- **The smaller-number side of any solution has at least four prime factors.** -/
theorem erdos307_smaller_side_ge_four {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : ∏ p ∈ P, p ≤ ∏ q ∈ Q, q) : 4 ≤ P.card := by
  sorry

/-- Symmetric form of `erdos307_smaller_side_ge_four`: the smaller-number side is `Q`. -/
theorem erdos307_smaller_side_ge_four_symm {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : ∏ q ∈ Q, q ≤ ∏ p ∈ P, p) : 4 ≤ Q.card := by
  sorry

/-- **If the larger-number side contains `2`**: the smaller side avoids `2`, has even cardinality
and at least ten primes, and the larger side is not the singleton `{2}`. -/
theorem erdos307_two_in_larger_side {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) (h2Q : 2 ∈ Q)
    (hle : ∏ p ∈ P, p ≤ ∏ q ∈ Q, q) : 2 ∉ P ∧ Even P.card ∧ 10 ≤ P.card ∧ Q.card ≠ 1 := by
  sorry

/-- **If the smaller-number side contains `2`**: it has at least four primes, the other side
avoids `2`, and the other side has even cardinality. -/
theorem erdos307_two_in_smaller_side {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) (h2P : 2 ∈ P)
    (hle : ∏ p ∈ P, p ≤ ∏ q ∈ Q, q) : 4 ≤ P.card ∧ 2 ∉ Q ∧ Even Q.card := by
  sorry

/-- **Trichotomy for the location of `2`** in any solution with smaller-number side `P`: all-odd
(`P` odd, at least eleven primes, `|P ∪ Q| ≥ 1412`); or `2` in the larger side (`P` even, at
least ten primes, `Q ≠ {2}`); or `2` in the smaller side (`4 ≤ |P|`, `2 ∉ Q`, `|Q|` even). -/
theorem erdos307_smaller_side_trichotomy {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹))
    (hle : ∏ p ∈ P, p ≤ ∏ q ∈ Q, q) :
    (2 ∉ P ∪ Q ∧ Odd P.card ∧ 11 ≤ P.card ∧ 1412 ≤ (P ∪ Q).card) ∨
      (2 ∈ Q ∧ Q.card ≠ 1 ∧ Even P.card ∧ 10 ≤ P.card) ∨
      (2 ∈ P ∧ 4 ≤ P.card ∧ 2 ∉ Q ∧ Even Q.card) := by
  sorry

end Erdos307

end
