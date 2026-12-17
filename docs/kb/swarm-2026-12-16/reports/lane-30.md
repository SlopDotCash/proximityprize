STATUS: IN PROGRESS — step 1b mapped; region embedding being formalised

# Lane 30 — steps 1b and 1e of the shortened-jet MCA chain (monomial-region-embedding)

Evidence labels: **[L]** axiom-clean Lean theorem on this branch; **[P]** probe (script + recorded
output); **[A]** analysis only. No cell closes; every result is a floor.

## Task 1 — what step 1b must deliver downstream

Lane 27's production (`S16L27PinnedMcaProduction.production`) charges every regular separant
stage of order `r` and jet degree `t` at height `h` with `embeddedDegree r t h * Rc^(r+1)`
(`_S16L27PinnedMcaCount.fixed_center`). The only geometric inputs of `fixed_center` are:

1. an exponent set `σ'` for the joint coordinates `(Z, Y_0, ..., Y_r)` containing `0`, the
   variables and the powers `Z^j`, `j ≤ max 1 (2h)` (linear slices in the challenge);
2. `affineDegree` of the pulled-back hypersurface `(span {g}).comap (monomialMap σ')`, `g` the
   joint initial jet equation, and the same bound for the sum over its minimal primes;
3. every shortened cut with `l` Taylor coefficients is the image of a polynomial of total degree
   `≤ l` (`exists_lift`).

With `σ'` = bidegree box `(max 1 (2h), unitCost t)` lane 27 gets item 2 from
`affineDegree_comap_bidegreeMap_span_singleton_le`. Step 1b of
`sponsor-mca-interpolation-progress.md` §2 replaces the box by the index-capped region
`{c ≤ H, Σb ≤ v, b_1 + 2b_2 ≤ q}`. So 1b needs **no projective Bézout**: it needs exactly items
1–3 for the region, i.e. an affine lattice-point count of the scaled region (item 2), an
integer-decomposition statement (item 3) and the index bound of the cleared Taylor numerators
(available on `main` as `WeightedPinnedTaylor.common` for the list setting).

For order 2 (the stages that cost `Rc^3` and dominate the payment) the exact statement is: with
`g ≥ 1`, `2g ≤ β`, the region `S(α, β, 2g) = {m_Z ≤ α, b_0+b_1+b_2 ≤ β, b_1+2b_2 ≤ 2g}`, and a
nonzero `p` supported in `S(h, t, 2w)`, the pullback of `span {p}` has affine degree at most
`6 (h g² (β−g) + α g (2wβ + t g − 3 w g))`. The count behind it is the closed form
`|S(a, B, 2G)| = (a+1)(G+1)²(B+1−G)` for `2G ≤ B` [A, to be proved].

## Task 3 probe — what 1b + 1c alone gives on lane 27's profiles [P]

`scripts/probes/s16_l30_region_scan.py`, output `_out_s16_l30_region_scan.txt`. Same
`CubicParentMca` profiles and rank tables as lane 27; order-2 stages repriced by the region
degree (unit region `α = max 1 (2H)`, `β = unitCost t`, `g = w − 1`), orders 0 and 1 unchanged.

| Rate | lane 27 safe | region, flat index `W` | region, index `W − 2i` per stage | interpolation alone |
|---|---:|---:|---:|---:|
| 1/2 | 335,774,477 | 335,946,250 (+171,773) | 335,959,852 (+185,375) | 335,972,418 |
| 1/4 | 577,781,692 | 578,030,447 (+248,755) | 578,055,008 (+273,316) | 578,075,352 |
| 1/8 | 740,321,721 | 740,644,610 (+322,889) | 740,671,196 (+349,475) | 740,696,086 |
| 1/16 | 848,883,043 | 849,273,598 (+390,555) | 849,303,224 (+420,181) | 849,329,990 |

On these profiles the interpolation count, not the price, is the binding constraint: the last
column is the least threshold at which the `CubicParentMca` rank table still interpolates at any
height. The note's larger profiles (`v ≈ 400`, `W ≈ 110`) are what turn the cheaper price into
the written 3.8M–5.7M gain; they are only affordable with 1d (one cubic stage, see below).
