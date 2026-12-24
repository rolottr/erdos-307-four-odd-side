module

public import Erdos307.OddSidesLemmas
public import Erdos307.OddSidesData

/-!
# Kernel-checked prefix table for the three-prime odd side (`R3`)

The list `R3` of the first `5762` odd primes: strictly increasing, inside `(0, 56827]`, with the
certificate scan of the odd numbers `3, 5, …, 56827` (pure kernel, `decide +kernel`), the bounded
trial division of its elements, `listDN R3 = (D3, N3)` and the sharpness inequality
`N3 / D3 < M_3 + 1 / M_3`.
-/

@[expose] public section

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000000

namespace Erdos307
open Finset
open FourOdd

namespace OddSides

/-- `R3` is strictly increasing and has 5762 elements. -/
theorem R3_inc : strictInc R3 = true ∧ R3.length = 5762 := by
  decide +kernel

/-- Every element of `R3` lies in `(0, 56827]`. -/
theorem R3_bound : ∀ p ∈ R3, 0 < p ∧ p ≤ 56827 := by
  decide +kernel

/-- The declared primes of the certificate `CR3` are exactly the elements of `R3`. -/
theorem R3_d0 : (CR3.filter fun c => c.2 = 0).map Prod.fst = R3 := by
  decide +kernel

/-- Every element of `R3` passes the bounded trial division. -/
theorem R3_prime : R3.all isPrimeBy = true := by
  decide +kernel

/-- Certificate scan: every odd number `3, 5, …, 56827` is accounted for by `CR3`. -/
theorem R3_cover : scanRange 3 (some (CR3 ++ [(0, 0)])) 28413 64 = some [(0, 0)] := by
  decide +kernel

/-- `listDN R3 = (D3, N3)`, so the reciprocal mass of `R3` is `N3 / D3`, and
`N3 / D3 < M_3 + 1 / M_3`. -/
theorem R3_mass : listDN R3 = (D3, N3) ∧
    N3 * (mkN3 * mkD3) < (mkN3 * mkN3 + mkD3 * mkD3) * D3 := by
  decide +kernel


end OddSides

end Erdos307

end
