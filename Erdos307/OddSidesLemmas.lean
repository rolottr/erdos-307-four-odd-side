module

public import Erdos307.FourOddSide
public import Erdos307.OddSidesData

/-!
# Generic Machinery for All-Odd Barriers of Odd `k`-Prime Sides (Erdős #307)

Kernel-friendly building blocks used by `Erdos307/OddSides*.lean`:

* a bounded trial-division primality test `isPrimeBy` by the complete list of odd primes up to the odd
  bound `241` (sound below `243 ^ 2`), and its completeness for primes;
* a certificate scan: a cursor walks the odd numbers of a range through a sorted list of pairs
  `(x, d)` (`d = 0` for declared primes, `d` a proper factor otherwise); a successful scan shows that
  every odd prime of the range is declared prime in the list;
* the parity law `two_notMem_of_odd_card` (an odd side forces `2` out of the other side);
* the one-variable inequality `s + 1 / s ≥ M + 1 / M` for `0 < s ≤ M ≤ 1`;
* prefix mass bounds against covered lists of primes, and the table-driven contradiction
  `not_card_le_of_table`.

Everything here is pure logic: no computation is delegated to the kernel in this module.
-/

@[expose] public section

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Erdos307
open Finset
open FourOdd

namespace OddSides

/-! ### Strictly increasing lists -/

/-- `ltChain b l = true` iff every element of `l` exceeds its predecessor (starting from `b`). -/
def ltChain : ℕ → List ℕ → Bool
  | _, [] => true
  | b, x :: xs => if b < x then ltChain x xs else false

/-- The list is strictly increasing. -/
def strictInc : List ℕ → Bool
  | [] => true
  | x :: xs => ltChain x xs

theorem ltChain_lt_of_mem {b : ℕ} {l : List ℕ} (h : ltChain b l = true) {x : ℕ} (hx : x ∈ l) :
    b < x := by
  induction l generalizing b with
  | nil => cases hx
  | cons y ys ih =>
    rw [ltChain] at h
    by_cases hby : b < y
    · rw [ite_eq_left hby] at h
      rcases List.mem_cons.mp hx with rfl | hy
      · exact hby
      · exact lt_trans hby (ih h hy)
    · rw [ite_eq_right hby] at h
      exact Bool.noConfusion h

theorem nodup_of_strictInc : ∀ {l : List ℕ}, strictInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have hxs : strictInc xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [strictInc, ltChain] at h
        by_cases hxy : x < y
        · rw [ite_eq_left hxy] at h
          rw [strictInc]
          exact h
        · rw [ite_eq_right hxy] at h
          exact Bool.noConfusion h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_strictInc hxs⟩
    have := ltChain_lt_of_mem h hmem
    omega

/-! ### Bounded trial division by a complete list of small odd primes -/

/-- Trial division of the odd number `n` by the list `ps`: stops with `true` at the first `p` with
`p * p > n`, accepts `n = p`, and rejects as soon as `p ∣ n`. -/
def noFactorBy (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    if n < p * p then true else if n = p then true else if n % p = 0 then false else noFactorBy n ps

/-- If the scan of the increasing list `ps` succeeds, no element `q` with `q * q ≤ n` and `q ≠ n`
divides `n`. -/
theorem noFactorBy_true {n : ℕ} : ∀ (ps : List ℕ) (prev : ℕ), 1 ≤ prev → ltChain prev ps = true →
    noFactorBy n ps = true → ∀ q ∈ ps, q * q ≤ n → n ≠ q → ¬ n % q = 0 := by
  intro ps
  induction ps with
  | nil =>
    intro prev _ _ _ q hq _ _
    exact absurd hq (by simp)
  | cons p ps ih =>
    intro prev hprev hch h q hq hqs hnq
    rw [ltChain] at hch
    by_cases hplt : prev < p
    · rw [ite_eq_left hplt] at hch
      rw [noFactorBy] at h
      by_cases hsmall : n < p * p
      · rw [ite_eq_left hsmall] at h
        rcases List.mem_cons.mp hq with hqp | hqt
        · rw [hqp] at hqs
          omega
        · have hpq : p < q := ltChain_lt_of_mem hch hqt
          have h1 : p * p ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
          omega
      · rw [ite_eq_right hsmall] at h
        by_cases heq : n = p
        · rw [ite_eq_left heq] at h
          rcases List.mem_cons.mp hq with hqp | hqt
          · rw [hqp] at hnq
            exact absurd heq hnq
          · have hpq : p < q := ltChain_lt_of_mem hch hqt
            have h2 : 2 * q ≤ q * q := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left q (by omega)
            omega
        · rw [ite_eq_right heq] at h
          by_cases hdiv : n % p = 0
          · rw [ite_eq_left hdiv] at h
            exact Bool.noConfusion h
          · rw [ite_eq_right hdiv] at h
            rcases List.mem_cons.mp hq with hqp | hqt
            · rw [hqp]
              exact hdiv
            · exact ih p (by omega) hch h q hqt hqs hnq
    · rw [ite_eq_right hplt] at hch
      exact Bool.noConfusion hch

/-- Every prime passes the trial division by any list of primes. -/
theorem noFactorBy_of_prime {p : ℕ} (hp : p.Prime) : ∀ (ps : List ℕ), (∀ q ∈ ps, q.Prime) →
    noFactorBy p ps = true
  | [], _ => rfl
  | q :: qs, hqs => by
    obtain ⟨_, hmin⟩ := Nat.prime_def_lt'.mp hp
    have hq2 : 2 ≤ q := (hqs q (by simp)).two_le
    rw [noFactorBy]
    by_cases hsmall : p < q * q
    · rw [ite_eq_left hsmall]
    · rw [ite_eq_right hsmall]
      by_cases heq : p = q
      · rw [ite_eq_left heq]
      · rw [ite_eq_right heq]
        have hlt : q < p := by
          nlinarith [mul_nonneg (Nat.zero_le (q - 2)) (Nat.zero_le q)]
        rw [ite_eq_right]
        · exact noFactorBy_of_prime hp qs (fun r hr => hqs r (List.mem_cons_of_mem q hr))
        · intro hdiv
          exact hmin q hq2 hlt (Nat.dvd_of_mod_eq_zero hdiv)

/-- Soundness of the bounded test: if every odd prime `q ≤ B` lies in the increasing list `ps` (`B`
odd), then an odd `n > 2` below `(B + 2) ^ 2` that passes the trial division by `ps` is prime. -/
theorem prime_of_noFactorBy {n B : ℕ} {ps : List ℕ} (hch : ltChain 1 ps = true) (hBodd : B % 2 = 1)
    (hcov : ∀ q, q ≤ B → q.Prime → q % 2 = 1 → q ∈ ps)
    (hn : n < (B + 2) * (B + 2)) (h2n : 2 < n) (hodd : n % 2 = 1) (h : noFactorBy n ps = true) :
    n.Prime := by
  have hnpos : 0 < n := by omega
  have hn1 : n ≠ 1 := by omega
  have hqprime : n.minFac.Prime := Nat.minFac_prime hn1
  have hqdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq2 : 2 ≤ n.minFac := hqprime.two_le
  have hqne2 : n.minFac ≠ 2 := by
    intro hq2'
    have h2dvd : 2 ∣ n := by rw [← hq2']; exact hqdvd
    have hmod := Nat.mod_eq_zero_of_dvd h2dvd
    omega
  have hqodd : Odd n.minFac := hqprime.odd_of_ne_two hqne2
  have hq3 : 3 ≤ n.minFac := by omega
  have hqn : n.minFac ≤ n := Nat.le_of_dvd hnpos hqdvd
  by_cases hnq : n = n.minFac
  · rw [hnq]
    exact hqprime
  · have hcpos : 0 < n / n.minFac := Nat.div_pos hqn (by omega)
    have hcmul : n / n.minFac * n.minFac = n := Nat.div_mul_cancel hqdvd
    have hcne1 : n / n.minFac ≠ 1 := by
      intro hc1
      rw [hc1, one_mul] at hcmul
      exact hnq hcmul.symm
    have hc2 : 2 ≤ n / n.minFac := by omega
    have hqle : n.minFac ≤ n / n.minFac := Nat.minFac_le_of_dvd hc2 (Nat.div_dvd_of_dvd hqdvd)
    have hqsq : n.minFac * n.minFac ≤ n := by
      calc n.minFac * n.minFac ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_left n.minFac hqle
        _ = n := by rw [Nat.mul_comm]; exact hcmul
    have hqmod : n.minFac % 2 = 1 := Nat.odd_iff.mp hqodd
    have hqB : n.minFac ≤ B := by
      by_contra hgt
      have h1 : (B + 2) * (B + 2) ≤ n.minFac * n.minFac :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hqmem : n.minFac ∈ ps := hcov n.minFac hqB hqprime (Nat.odd_iff.mp hqodd)
    have hdiv : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hqdvd
    exact absurd hdiv (noFactorBy_true ps 1 (by omega) hch h n.minFac hqmem hqsq hnq)

/-- Bounded trial-division primality test: by the odd primes of the generated list `trial`. -/
def isPrimeBy (n : ℕ) : Bool := if 2 < n ∧ n % 2 = 1 then noFactorBy n trial else false

/-- Soundness of `isPrimeBy` below `243 ^ 2`, provided `trial` is increasing and contains every odd
prime `≤ 241`. -/
theorem prime_of_isPrimeBy {n : ℕ} (hn : n < 243 * 243) (htrial : ltChain 1 trial = true)
    (hcov : ∀ q, q ≤ 241 → q.Prime → q % 2 = 1 → q ∈ trial) (h : isPrimeBy n = true) : n.Prime := by
  rw [isPrimeBy] at h
  by_cases hc : 2 < n ∧ n % 2 = 1
  · rw [ite_eq_left hc] at h
    obtain ⟨h2n, hodd⟩ := hc
    exact prime_of_noFactorBy htrial (by omega) hcov hn h2n hodd h
  · rw [ite_eq_right hc] at h
    exact Bool.noConfusion h

/-- Every element of a list below `243 ^ 2` that passes `isPrimeBy` is prime. -/
theorem primes_of_isPrimeBy {R : List ℕ} {B : ℕ} (hB : ∀ p ∈ R, p ≤ B) (hR : R.all isPrimeBy = true)
    (htrial : ltChain 1 trial = true) (hcov : ∀ q, q ≤ 241 → q.Prime → q % 2 = 1 → q ∈ trial)
    (hB2 : B < 243 * 243) : ∀ p ∈ R, p.Prime :=
  fun p hp => prime_of_isPrimeBy (by have := hB p hp; omega) htrial hcov (List.all_eq_true.mp hR p hp)

/-! ### Certificate scan -/

/-- One step of the certificate scan at `x`.  At an odd `x` the head of the cursor must be `(x, d)`
with `d < x` and either `d = 0` (declared prime) or `2 ≤ d` and `d ∣ x` (a proper factor); the
cursor then advances.  Even `x` leave the cursor unchanged; `none` is the absorbing failure state. -/
def stepC (x : ℕ) : Option (List (ℕ × ℕ)) → Option (List (ℕ × ℕ))
  | none => none
  | some [] => none
  | some ((y, d) :: c) =>
    if x % 2 = 1 then
      (if y = x ∧ d < x ∧ (d = 0 ∨ (2 ≤ d ∧ x % d = 0)) then some c else none)
    else some ((y, d) :: c)

/-- Cursor scan of the `n` numbers `lo, lo + 2, …, lo + 2 (n - 1)`. -/
def scan (lo : ℕ) (cur : Option (List (ℕ × ℕ))) : ℕ → Option (List (ℕ × ℕ))
  | 0 => cur
  | n + 1 => scan (lo + 2) (stepC lo cur) n

theorem stepC_none (x : ℕ) : stepC x none = none := rfl

/-- `none` is absorbing for the scan. -/
theorem scan_none : ∀ (n lo : ℕ), scan lo none n = none
  | 0, _ => rfl
  | n + 1, lo => by
    rw [scan, stepC_none]
    exact scan_none n (lo + 2)

/-- A successful step only drops elements from the cursor. -/
theorem stepC_sub {x : ℕ} {cur : Option (List (ℕ × ℕ))} {c' : List (ℕ × ℕ)}
    (h : stepC x cur = some c') {z : ℕ × ℕ} (hz : z ∈ c') : z ∈ cur.getD [] := by
  cases cur with
  | none =>
    rw [stepC_none] at h
    exact absurd h.symm (Option.some_ne_none c')
  | some l =>
    cases l with
    | nil =>
      rw [stepC] at h
      exact absurd h.symm (Option.some_ne_none c')
    | cons e c =>
      cases e with
      | mk y d =>
        rw [stepC] at h
        by_cases hodd : x % 2 = 1
        · rw [ite_eq_left hodd] at h
          by_cases hok : y = x ∧ d < x ∧ (d = 0 ∨ (2 ≤ d ∧ x % d = 0))
          · rw [ite_eq_left hok] at h
            rw [← Option.some.inj h] at hz
            exact List.mem_cons_of_mem _ hz
          · rw [ite_eq_right hok] at h
            exact absurd h.symm (Option.some_ne_none c')
        · rw [ite_eq_right hodd] at h
          rw [← Option.some.inj h] at hz
          exact hz

/-- The scan only drops elements from the cursor. -/
theorem scan_sub : ∀ (n lo : ℕ) (cur : Option (List (ℕ × ℕ))) (c' : List (ℕ × ℕ)),
    scan lo cur n = some c' → ∀ z, z ∈ c' → z ∈ cur.getD [] := by
  intro n
  induction n with
  | zero =>
    intro lo cur c' h z hz
    rw [scan] at h
    cases cur with
    | none => exact absurd h.symm (Option.some_ne_none c')
    | some c =>
      cases h
      exact hz
  | succ n ih =>
    intro lo cur c' h z hz
    rw [scan] at h
    cases hsc : stepC lo cur with
    | none =>
      rw [hsc, scan_none] at h
      exact absurd h.symm (Option.some_ne_none c')
    | some c₁ =>
      rw [hsc] at h
      exact stepC_sub hsc (ih (lo + 2) (some c₁) c' h z hz)

/-- Soundness of the scan: if the scan of `lo, …, lo + 2 (n - 1)` from `cur` does not fail, every odd
prime `p` of the range with the parity of `lo` is declared prime in the cursor: `(p, 0) ∈ cur`. -/
theorem scan_cover : ∀ (n lo : ℕ) (cur : Option (List (ℕ × ℕ))) (c' : List (ℕ × ℕ)),
    scan lo cur n = some c' →
    ∀ p, lo ≤ p → p < lo + 2 * n → p % 2 = lo % 2 → p.Prime → p % 2 = 1 → (p, 0) ∈ cur.getD [] := by
  intro n
  induction n with
  | zero =>
    intro lo cur c' _ p hlo hlt _ _ _
    exact absurd hlt (by omega)
  | succ n ih =>
    intro lo cur c' h p hlo hhi hpar hp hodd
    rw [scan] at h
    rcases Nat.eq_or_lt_of_le hlo with hpeq | hgt
    · rw [← hpeq] at hp hodd ⊢
      obtain ⟨_, hmin⟩ := Nat.prime_def_lt'.mp hp
      cases cur with
      | none =>
        rw [stepC_none, scan_none] at h
        exact absurd h.symm (Option.some_ne_none c')
      | some l =>
        cases l with
        | nil =>
          rw [stepC, scan_none] at h
          exact absurd h.symm (Option.some_ne_none c')
        | cons e c =>
          cases e with
          | mk y d =>
            rw [stepC, ite_eq_left hodd] at h
            by_cases hok : y = lo ∧ d < lo ∧ (d = 0 ∨ (2 ≤ d ∧ lo % d = 0))
            · rw [ite_eq_left hok] at h
              obtain ⟨hy, hdl, hd⟩ := hok
              rcases hd with hd0 | ⟨hd2, hddvd⟩
              · rw [hy, hd0]
                exact List.mem_cons_self
              · exact absurd (Nat.dvd_of_mod_eq_zero hddvd) (hmin d hd2 hdl)
            · rw [ite_eq_right hok, scan_none] at h
              exact absurd h.symm (Option.some_ne_none c')
    · cases hsc : stepC lo cur with
      | none =>
        rw [hsc, scan_none] at h
        exact absurd h.symm (Option.some_ne_none c')
      | some c₁ =>
        rw [hsc] at h
        exact stepC_sub hsc
          (ih (lo + 2) (some c₁) c' h p (by omega) (by omega) (by omega) hp hodd)

/-- Scan of `n` numbers starting at `lo`: ranges of more than `256` numbers are split in half (at most
`fuel` times), so the kernel reduction depth stays small. -/
def scanRange (lo : ℕ) (cur : Option (List (ℕ × ℕ))) (n : ℕ) : ℕ → Option (List (ℕ × ℕ))
  | 0 => scan lo cur n
  | fuel + 1 =>
    if n ≤ 256 then scan lo cur n
    else scanRange (lo + 2 * (n / 2)) (scanRange lo cur (n / 2) fuel) (n - n / 2) fuel

/-- `none` is absorbing for `scanRange`. -/
theorem scanRange_none : ∀ (fuel lo n : ℕ), scanRange lo none n fuel = none
  | 0, lo, n => scan_none n lo
  | fuel + 1, lo, n => by
    rw [scanRange]
    by_cases hs : n ≤ 256
    · rw [ite_eq_left hs]
      exact scan_none n lo
    · rw [ite_eq_right hs, scanRange_none, scanRange_none]

/-- The range scan only drops elements from the cursor. -/
theorem scanRange_sub : ∀ (fuel lo n : ℕ) (cur : Option (List (ℕ × ℕ))) (c' : List (ℕ × ℕ)),
    scanRange lo cur n fuel = some c' → ∀ z, z ∈ c' → z ∈ cur.getD [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo n cur c' h z hz
    rw [scanRange] at h
    exact scan_sub n lo cur c' h z hz
  | succ fuel ih =>
    intro lo n cur c' h z hz
    rw [scanRange] at h
    by_cases hs : n ≤ 256
    · rw [ite_eq_left hs] at h
      exact scan_sub n lo cur c' h z hz
    · rw [ite_eq_right hs] at h
      cases h1 : scanRange lo cur (n / 2) fuel with
      | none =>
        rw [h1, scanRange_none] at h
        exact absurd h.symm (Option.some_ne_none c')
      | some c₁ =>
        rw [h1] at h
        exact ih lo (n / 2) cur c₁ h1 z
          (ih (lo + 2 * (n / 2)) (n - n / 2) (some c₁) c' h z hz)

/-- Soundness of the range scan: every odd prime `p` of the range with the parity of `lo` is declared
prime in the initial cursor. -/
theorem scanRange_cover : ∀ (fuel lo n : ℕ) (cur : Option (List (ℕ × ℕ))) (c' : List (ℕ × ℕ)),
    scanRange lo cur n fuel = some c' →
    ∀ p, lo ≤ p → p < lo + 2 * n → p % 2 = lo % 2 → p.Prime → p % 2 = 1 → (p, 0) ∈ cur.getD [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo n cur c' h p hlo hhi hpar hp hodd
    rw [scanRange] at h
    exact scan_cover n lo cur c' h p hlo hhi hpar hp hodd
  | succ fuel ih =>
    intro lo n cur c' h p hlo hhi hpar hp hodd
    rw [scanRange] at h
    by_cases hs : n ≤ 256
    · rw [ite_eq_left hs] at h
      exact scan_cover n lo cur c' h p hlo hhi hpar hp hodd
    · rw [ite_eq_right hs] at h
      cases h1 : scanRange lo cur (n / 2) fuel with
      | none =>
        rw [h1, scanRange_none] at h
        exact absurd h.symm (Option.some_ne_none c')
      | some c₁ =>
        rw [h1] at h
        rcases Nat.lt_or_ge p (lo + 2 * (n / 2)) with hlt | hge
        · exact ih lo (n / 2) cur c₁ h1 p hlo (by omega) hpar hp hodd
        · exact scanRange_sub fuel lo (n / 2) cur c₁ h1 (p, 0)
            (ih (lo + 2 * (n / 2)) (n - n / 2) (some c₁) c' h p (by omega) (by omega) (by omega) hp hodd)

/-- A successful certificate scan of the odd numbers `lo, …, lo + 2 (n - 1)` through the list `c`
shows that every odd prime of the range (with the parity of `lo`) is declared prime in `c`. -/
theorem cover_of_scanRange {lo n fuel : ℕ} {c c' : List (ℕ × ℕ)}
    (h : scanRange lo (some c) n fuel = some c') :
    ∀ p, lo ≤ p → p < lo + 2 * n → p % 2 = lo % 2 → p.Prime → p % 2 = 1 → (p, 0) ∈ c :=
  fun p hlo hhi hpar hp hodd => scanRange_cover fuel lo n (some c) c' h p hlo hhi hpar hp hodd

/-- Certificate form of a cover: if the declared primes of the certificate list `C` are exactly the
elements of `R`, and the scan of the odd numbers `3, 5, …` (with at least all odd numbers `≤ B`)
through `C ++ [(0, 0)]` succeeds, then `R` contains every odd prime `≤ B`. -/
theorem covers_of_cert {B n fuel : ℕ} {R : List ℕ} {C : List (ℕ × ℕ)}
    (hd0 : (C.filter fun c => c.2 = 0).map Prod.fst = R)
    (h : scanRange 3 (some (C ++ [(0, 0)])) n fuel = some [(0, 0)]) (hn : B + 2 ≤ 3 + 2 * n) :
    ∀ p, p ≤ B → p.Prime → p % 2 = 1 → p ∈ R := by
  intro p hp hpP hodd
  have hp2 : 2 ≤ p := hpP.two_le
  have h1 : (p, 0) ∈ C ++ [(0, 0)] :=
    cover_of_scanRange h p (by omega) (by omega) (by omega) hpP hodd
  rcases List.mem_append.mp h1 with h2 | h2
  · have h4 : p ∈ (C.filter fun c => c.2 = 0).map Prod.fst :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨h2, rfl⟩)
    rw [hd0] at h4
    exact h4
  · have h6 : p = 0 := congrArg Prod.fst (List.mem_singleton.mp h2)
    have := hpP.pos
    omega

/-! ### Odd-prime sets -/

/-- Every element of a prime set avoiding `2` is odd. -/
theorem odd_of_mem {S : Finset ℕ} (hS : IsPrimeSet S) (h2 : 2 ∉ S) : ∀ p ∈ S, p % 2 = 1 :=
  fun p hp => Nat.odd_iff.mp ((hS p hp).odd_of_ne_two fun hmem => h2 (by rw [← hmem]; exact hp))

/-! ### The parity law: an odd side forces `2` out of the other side -/

/-- If `P` has odd cardinality and `2 ∉ P`, then `2 ∉ Q`. -/
theorem two_notMem_of_odd_card {P Q : Finset ℕ} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q)
    (heq : 1 = recipSum P * recipSum Q) (hodd : Odd P.card) : 2 ∉ Q := by
  intro h2Q
  have heq' : 1 = recipSum Q * recipSum P := by rw [mul_comm]; exact heq
  have heven := two_mem_forces_other_even hQ hP heq' h2Q
  have h1 : P.card % 2 = 1 := Nat.odd_iff.mp hodd
  have h0 : P.card % 2 = 0 := Nat.even_iff.mp heven
  omega

/-! ### The one-variable inequality -/

/-- For `0 < s ≤ M ≤ 1`, `s + 1 / s ≥ M + 1 / M`. -/
theorem add_one_div_le {s M : ℚ} (hs : 0 < s) (hsM : s ≤ M) (hM1 : M ≤ 1) :
    M + 1 / M ≤ s + 1 / s := by
  have hMpos : 0 < M := lt_of_lt_of_le hs hsM
  have hnonneg : 0 ≤ (M - s) * (1 - s * M) :=
    mul_nonneg (sub_nonneg.mpr hsM)
      (by nlinarith [mul_nonneg hMpos.le (sub_nonneg.mpr hsM),
        mul_nonneg hMpos.le (sub_nonneg.mpr hM1)])
  have hEq : s + 1 / s - (M + 1 / M) = (M - s) * (1 - s * M) / (s * M) := by
    field_simp
    ring
  have hpos : 0 < s * M := mul_pos hs hMpos
  have key : 0 ≤ (s + 1 / s) - (M + 1 / M) := by
    rw [hEq]
    exact div_nonneg hnonneg hpos.le
  linarith

/-- `M + 1 / M` as a quotient of integers. -/
theorem add_one_div_eq_div {mkN mkD : ℚ} (hmkN : mkN ≠ 0) (hmkD : mkD ≠ 0) :
    mkN / mkD + 1 / (mkN / mkD) = (mkN * mkN + mkD * mkD) / (mkN * mkD) := by
  field_simp

/-! ### Prefix (mass) bounds against a covered list of primes -/

/-- If `R` is a nodup list of numbers in `(0, B]` containing every odd prime `p ≤ B`, and `S` is a
set of odd primes with `S.card ≤ R.length`, then `recipSum S ≤ recipSum R`. -/
theorem recipSum_le_of_cover {S : Finset ℕ} {R : List ℕ} {B : ℕ}
    (hS : IsPrimeSet S) (h2S : ∀ p ∈ S, p % 2 = 1) (hnd : R.Nodup)
    (hbd : ∀ p ∈ R, 0 < p ∧ p ≤ B) (hcov : ∀ p, p ≤ B → p.Prime → p % 2 = 1 → p ∈ R)
    (hcard : S.card ≤ R.length) : recipSum S ≤ recipSum R.toFinset := by
  refine recipSum_le_of_prefix (M := B) (fun p hp => (hbd p (List.mem_toFinset.mp hp)).2)
    (fun p hp => (hbd p (List.mem_toFinset.mp hp)).1) ?_ ?_
  · intro p hpS hpnot
    by_cases hge : B ≤ p
    · exact hge
    · exact absurd (List.mem_toFinset.mpr (hcov p (by omega) (hS p hpS) (h2S p hpS))) hpnot
  · rw [List.toFinset_card_of_nodup hnd]
    exact hcard

/-- `recipSum` of a prime list from its `listDN` data. -/
theorem recipSum_listDN {R : List ℕ} (hRprime : ∀ p ∈ R, p.Prime) (hnd : R.Nodup)
    {D N : ℕ} (hDN : listDN R = (D, N)) : recipSum R.toFinset = (N : ℚ) / D := by
  have hRset : IsPrimeSet R.toFinset := fun p hp => hRprime p (List.mem_toFinset.mp hp)
  have hD : dprod R.toFinset = D := (listDN_spec R hnd).1.trans (congrArg Prod.fst hDN)
  have hN : csum R.toFinset = N := (listDN_spec R hnd).2.trans (congrArg Prod.snd hDN)
  rw [recipSum_eq_div hRset, hD, hN]

/-- Mass bound for a small side: if `P` is a set of odd primes with `P.card ≤ k` and `K` is a
strictly increasing list of `k` primes covering the odd primes `≤ B`, then `recipSum P ≤ mkN / mkD`,
where `listDN K = (mkD, mkN)`. -/
theorem recipSum_le_of_K {P : Finset ℕ} {K : List ℕ} {B k mkN mkD : ℕ} (hP : IsPrimeSet P)
    (h2 : 2 ∉ P) (hk : P.card ≤ k) (hnd : K.Nodup) (hklen : K.length = k)
    (hKprime : ∀ p ∈ K, p.Prime) (hbd : ∀ p ∈ K, 0 < p ∧ p ≤ B)
    (hcov : ∀ p, p ≤ B → p.Prime → p % 2 = 1 → p ∈ K) (hDN : listDN K = (mkD, mkN)) :
    recipSum P ≤ (mkN : ℚ) / mkD :=
  (recipSum_le_of_cover hP (odd_of_mem hP h2) hnd hbd hcov
      (by rw [hklen]; exact hk)).trans
    (recipSum_listDN hKprime hnd hDN).le

/-! ### The table-driven contradiction -/

/-- If an all-odd solution `(P, Q)` has `recipSum P ≤ M := mkN / mkD ≤ 1`, and `R` is a nodup list
of primes in `(0, B]` covering the odd primes `≤ B`, with length `≥ n` and reciprocal mass
`N / D < M + 1 / M`, then `¬ |P ∪ Q| ≤ n`. -/
theorem not_card_le_of_table {P Q : Finset ℕ} {R : List ℕ} {B mkN mkD D N n : ℕ}
    (hP : IsPrimeSet P) (hQ : IsPrimeSet Q) (heq : 1 = recipSum P * recipSum Q)
    (h2P : 2 ∉ P) (h2Q : 2 ∉ Q)
    (hPmass : recipSum P ≤ (mkN : ℚ) / mkD) (hmkN : 0 < (mkN : ℚ)) (hmkD : 0 < (mkD : ℚ))
    (hM1 : (mkN : ℚ) / mkD ≤ 1)
    (hnd : R.Nodup) (hRprime : ∀ p ∈ R, p.Prime) (hbd : ∀ p ∈ R, 0 < p ∧ p ≤ B)
    (hcov : ∀ p, p ≤ B → p.Prime → p % 2 = 1 → p ∈ R)
    (hDN : listDN R = (D, N)) (hD : 0 < (D : ℚ))
    (hgt : N * (mkN * mkD) < (mkN * mkN + mkD * mkD) * D)
    (hcard : (P ∪ Q).card ≤ n) (hn : n ≤ R.length) : False := by
  have hUprime : IsPrimeSet (P ∪ Q) := fun r hr => (Finset.mem_union.mp hr).elim (hP r) (hQ r)
  have hF : ∀ p ∈ P ∪ Q, p % 2 = 1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact odd_of_mem hP h2P p h
    · exact odd_of_mem hQ h2Q p h
  have h1 : recipSum (P ∪ Q) ≤ (N : ℚ) / D := by
    have hle : recipSum (P ∪ Q) ≤ recipSum R.toFinset :=
      recipSum_le_of_cover hUprime hF hnd hbd hcov (le_trans hcard hn)
    rw [recipSum_listDN hRprime hnd hDN] at hle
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
  have hge : (mkN : ℚ) / mkD + 1 / ((mkN : ℚ) / mkD) ≤ recipSum (P ∪ Q) := by
    rw [hU, hQeq]
    exact add_one_div_le hPpos hPmass hM1
  have hT : ((mkN * mkN + mkD * mkD : ℕ) : ℚ) / ((mkN * mkD : ℕ) : ℚ) =
      (mkN : ℚ) / mkD + 1 / ((mkN : ℚ) / mkD) := by
    push_cast
    exact (add_one_div_eq_div hmkN.ne' hmkD.ne').symm
  have hlt : (N : ℚ) / D < ((mkN * mkN + mkD * mkD : ℕ) : ℚ) / ((mkN * mkD : ℕ) : ℚ) := by
    rw [div_lt_div_iff₀ hD (by exact_mod_cast mul_pos hmkN hmkD)]
    exact_mod_cast hgt
  rw [hT] at hlt
  linarith

end OddSides

end Erdos307

end
