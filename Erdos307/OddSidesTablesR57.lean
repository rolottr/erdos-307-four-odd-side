module

public import Erdos307.OddSidesLemmas
public import Erdos307.OddSidesData

/-!
# Kernel-checked prefix tables for the five- and seven-prime odd sides (`R5`, `R7`)

`R5` (resp. `R7`) is the list of the first `1801` (resp. `1436`) odd primes: strictly increasing,
inside `(0, 15427]` (resp. `(0, 11981]`), with the certificate scans of the odd numbers up to the last
element (pure kernel, `decide +kernel`), the bounded trial division of the elements, the `listDN`
data and the sharpness inequalities.
-/

@[expose] public section

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Erdos307
open Finset
open FourOdd

namespace OddSides

/-- `R5` is strictly increasing and has 1801 elements. -/
theorem R5_inc : strictInc R5 = true ∧ R5.length = 1801 := by
  decide +kernel

/-- Every element of `R5` lies in `(0, 15427]`. -/
theorem R5_bound : ∀ p ∈ R5, 0 < p ∧ p ≤ 15427 := by
  decide +kernel

/-- The declared primes of the certificate `CR5` are exactly the elements of `R5`. -/
theorem R5_d0 : (CR5.filter fun c => c.2 = 0).map Prod.fst = R5 := by
  decide +kernel

/-- Every element of `R5` passes the bounded trial division. -/
theorem R5_prime : R5.all isPrimeBy = true := by
  decide +kernel

/-- Certificate scan: every odd number `3, 5, …, 15427` is accounted for by `CR5`. -/
theorem R5_cover : scanRange 3 (some (CR5 ++ [(0, 0)])) 7713 64 = some [(0, 0)] := by
  decide +kernel

/-- `listDN R5 = (D5, N5)`, so the reciprocal mass of `R5` is `N5 / D5`, and
`N5 / D5 < M_5 + 1 / M_5`. -/
theorem R5_mass : listDN R5 = (D5, N5) ∧
    N5 * (mkN5 * mkD5) < (mkN5 * mkN5 + mkD5 * mkD5) * D5 := by
  decide +kernel

/-- `R7` is strictly increasing and has 1436 elements. -/
theorem R7_inc : strictInc R7 = true ∧ R7.length = 1436 := by
  decide +kernel

/-- Every element of `R7` lies in `(0, 11981]`. -/
theorem R7_bound : ∀ p ∈ R7, 0 < p ∧ p ≤ 11981 := by
  decide +kernel

/-- The declared primes of the certificate `CR7` are exactly the elements of `R7`. -/
theorem R7_d0 : (CR7.filter fun c => c.2 = 0).map Prod.fst = R7 := by
  decide +kernel

/-- Every element of `R7` passes the bounded trial division. -/
theorem R7_prime : R7.all isPrimeBy = true := by
  decide +kernel

/-- Certificate scan: every odd number `3, 5, …, 11981` is accounted for by `CR7`. -/
theorem R7_cover : scanRange 3 (some (CR7 ++ [(0, 0)])) 5990 64 = some [(0, 0)] := by
  decide +kernel

/-- `listDN R7 = (D7, N7)`, so the reciprocal mass of `R7` is `N7 / D7`, and
`N7 / D7 < M_7 + 1 / M_7`. -/
theorem R7_mass : listDN R7 = (D7, N7) ∧
    N7 * (mkN7 * mkD7) < (mkN7 * mkN7 + mkD7 * mkD7) * D7 := by
  decide +kernel


end OddSides

end Erdos307

end
