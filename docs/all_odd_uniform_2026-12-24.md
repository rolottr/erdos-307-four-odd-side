# Uniform all-odd theorem for sides of every odd cardinality — notes for the `v0.3.0` extension of 2026-12-24

These notes describe the `AllOddUniform*` modules under `Erdos307/`, added in `v0.3.0` on top of the
`v0.2.0` proofs, which are unchanged. Erdős Problem #307 remains open. The dated prior-work record is
[`prior_work_2026-12-24-v030.md`](prior_work_2026-12-24-v030.md) (saved search of 2026-12-24, 20:40 UTC, and its reading).

## Statement

Let `P, Q` be finite sets of primes with `1 = recipSum P · recipSum Q`.

* **All-odd solutions** (`2 ∉ P ∪ Q`): both sides have odd cardinality and `|P ∪ Q| ≥ <!-- const:UNION_FLOOR_ALL_ODD_MASS -->1412<!-- /const -->` (`erdos307_all_odd_cards_and_floor`).
* **Smaller-number side** (`erdos307_all_odd_smaller_side_ge_11`, `_symm`): if `∏ P < ∏ Q` then `P` has **at least <!-- const:SMALLER_SIDE_MIN_PRIMES -->11<!-- /const --> prime factors**. Kovič (2012, Proposition 17) proves at least nine.
* **Uniform form** (`erdos307_all_odd_smaller_side`): if `2 ∉ P ∪ Q` and `∏ P < ∏ Q`, then `P.card` is odd, `<!-- const:SMALLER_SIDE_MIN_PRIMES -->11<!-- /const --> ≤ P.card`, `<!-- const:UNION_FLOOR_ALL_ODD_MASS -->1412<!-- /const --> ≤ |P ∪ Q|`, `<!-- const:UNION_FLOOR_ALL_ODD_MASS -->1412<!-- /const --> − P.card ≤ Q.card` and `3 ^ (<!-- const:UNION_FLOOR_ALL_ODD_MASS -->1412<!-- /const --> − P.card) ≤ ∏ Q`.
* **Every odd cardinality `k`** (`erdos307_odd_side_uniform`, `_symm`): if the side `P` has odd cardinality `k` and `2 ∉ P` (any odd `k`), then `2 ∉ Q`, `Q.card` is odd, `|P ∪ Q| ≥ <!-- const:UNION_FLOOR_ALL_ODD_MASS -->1412<!-- /const -->`, and whichever side `S` of the solution has the smaller product has at least <!-- const:SMALLER_SIDE_MIN_PRIMES -->11<!-- /const --> primes and leaves the opposite side at least `<!-- const:UNION_FLOOR_ALL_ODD_MASS -->1412<!-- /const --> − |S|` primes (natural subtraction).
* **Nine-prime sides** (`erdos307_odd_side_nine`): a side of exactly <!-- const:EXCLUDED_SMALLER_SIDE -->9<!-- /const --> primes avoiding `2` is always the larger-number side: `2 ∉ Q`, `∏ Q < ∏ P`, `1403 ≤ |Q|`.

## Why the bounds hold

Write `A = dprod P`, `B = dprod Q`, `s = recipSum P`. By `solution_structure` (`Erdos307/Basic.lean`),
`csum P = B` and `csum Q = A`, so `s = B / A` and `s > 1` when `A < B`.

1. **Parity.** `A`, `B` are odd and `csum P ≡ |P| (mod 2)`, so both sides have odd cardinality.
2. **Mass floor.** `recipSum (P ∪ Q) = s + 1/s ≥ 2`, while a `2`-free union of at most `1411` primes has
   mass at most `S_odd(1411) = <!-- const:S_ODD_1411 -->1.999935866<!-- /const --> < 2`; hence
   `|P ∪ Q| ≥ <!-- const:UNION_FLOOR_ALL_ODD_MASS -->1412<!-- /const -->`. This is the pure-mass floor of
   Bonfioli (`≥ 1412`) and of Phillips' C56 step 1; it is sharp for pure mass, since `S_odd(1412) = <!-- const:S_ODD_1412 -->2.000020691<!-- /const --> > 2`.
3. **Kovič's threshold.** If `|P| ≤ 8` then `s ≤ M_8 = <!-- const:M8_EXACT -->111429982/111546435<!-- /const --> = <!-- const:M8 -->0.998956013<!-- /const --> < 1`; so `s > 1` forces `9 ≤ |P|`.
4. **The new step.** If `|P| = <!-- const:EXCLUDED_SMALLER_SIDE -->9<!-- /const -->`, then for every `p ∈ P` the set
   `P.erase p` has `8` primes and `1 − 1/p < s − 1/p = recipSum (P.erase p) ≤ M_8`, i.e.
   `p · (mkD8 − mkN8) < mkD8` with `1 − M_8 = <!-- const:ONE_MINUS_M8_EXACT -->116453/111546435<!-- /const -->`, so `p < 111546435 / 116453 = 957.86…` and `p ≤ <!-- const:NINE_PRIME_BOUND -->957<!-- /const -->`.
   Hence `B = csum P ≤ <!-- const:COFACTOR_BOUND_NINE -->6331957797892470150794409<!-- /const -->` (`9 · 957^8`). But step 2 gives
   `|Q| ≥ <!-- const:UNION_FLOOR_ALL_ODD_MASS -->1412<!-- /const --> − 9 = 1403`, so `B = dprod Q ≥ 3 ^ 1403`, a number of
   <!-- const:DIGITS_3_1403 -->670<!-- /const --> digits, far above `9 · 957^8`. So `|P|` is odd, at least `9`, and not `9`.

Step 4 is the only new argument: it feeds the mass floor of step 2 into the cofactor-sum identity
`csum P = dprod Q`. Pure mass on the side (the method of `v0.2.0`) gives nothing for `k ≥ 9` because
`M_9 = 1.0334 > 1`.

**Limit of the method.** The counting does not exclude `|P| = 11`: ten odd primes already have mass
`1.0657 > 1`, so the eleventh prime of such a side is unbounded (`witness_k11_unbounded`). The case
`|P| = 11` is the two-cycle equation with one free prime and is open.

## Prior work

* **Kovič, *J. Integer Seq.* 15 (2012), Art. 12.3.8, Proposition 17** (pp. 8–9 of the published article;
  numbered Proposition 10 in its LaTeX source): the smaller odd member of a two-cycle has at least nine
  prime factors and exceeds `3·5·…·29`. The bound `≥ <!-- const:SMALLER_SIDE_MIN_PRIMES -->11<!-- /const -->` is new as of
  2026-12-24 in the sources of the search. The max-term inequalities (Proposition 18; its stated
  cardinality consequence is disputed by Bonfioli's erratum) and the all-odd mod-4 law (Proposition 19,
  after Barbeau) are Kovič's and are not claimed here.
* **Parity law** — Bonfioli `prop:oddsector`, `EuclidProofs/euclid-erdos-307`; reproved independently in `v0.2.0`.
* **Mass floor `1412`** — Bonfioli (`≥ 1412`), Phillips C56 step 1 (pure mass); `1414` is Phillips' C56, in Lean with a 326-row GF(2)
  Legendre certificate (`Erdos307.MinSize.allOdd_card_ge_1414`). This repository proves only `1412`.
* **All-odd product bounds** — Bonfioli `min(A,B) > 10^2519`, Phillips C56 step 8 `> 10^2523.9` (refereed, not in Lean). Not claimed here;
  the `3 ^ (1412 − |P|) ≤ ∏ Q` of the uniform statement is far weaker and is included only as part of the uniform statement.
* The mod-4 / mod-8 / mod-16 laws for all-odd solutions (Kovič Proposition 19, Phillips C40) are not claimed.

## Kernel-checkable data

| module | content |
|---|---|
| `Erdos307/AllOddUniformData.lean` | generated by `scripts/gen_all_odd_uniform.py`: `K8` (first 8 odd primes), `mkD8 = 111546435`, `mkN8 = 111429982`; `R1411` (first 1411 odd primes, last <!-- const:LAST_ODD_PRIME_OF_PREFIX_1411 -->11783<!-- /const -->; the next odd prime is <!-- const:NEXT_ODD_PRIME_AFTER_PREFIX_1411 -->11789<!-- /const -->), `D1411`, `N1411` (<!-- const:DIGITS_D1411 -->5037<!-- /const --> digits each), `D1412`, `N1412`; certificates `CK8`, `CR1411` (5891 entries) |
| `Erdos307/AllOddUniformTables.lean` | kernel checks (`decide +kernel`): covering certificates, bounded trial division, `listDN` identities, `N1411 < 2 · D1411`, `2 · D1412 < N1412`, `957 · (mkD8 − mkN8) < mkD8 ≤ 958 · (mkD8 − mkN8)`, `9 · 957^8 < 3^1403` |
| `Erdos307/AllOddUniform.lean` | the logic (no kernel computation): AM–GM, parity, mass floor, Kovič threshold, prime bound `957`, cofactor bound, exclusion of `|P| = 9`, the main theorems, the controls |

`checks/verify_all_odd_uniform.py` recomputes everything independently (sieve, exact integer `listDN`,
the threshold of every 8-subset of the odd primes `≤ 61`, the certificate lists entry by entry, random
prefix-mass and parity mirrors) and has five planted faults (`FLOOR_1410`, `FLOOR_1414`, `KOVIC_OFF_BY_ONE`,
`BOUND_958`, `K11_OVERCLAIM`), each rejected with exit code `10`.

## What is not claimed

* The full conjecture. These are structural bounds for all-odd solutions.
* Any novelty of the parity law, the mass floor, or the product bounds (prior work above).
* Anything for sides containing `2`: with `2` allowed, three primes (`{2, 3, 5}`) already have mass `> 1`
  (`witness_two_breaks_threshold`), so no nine- or eleven-prime threshold exists.
* Anything about `|P| = 11`: the counting step does not reach it.
* The bound `1414` (Phillips C56) — only the pure-mass floor `1412` is proved here.
