# Tapered half-rate MCA certificate

At length $2^{30}$ and tolerance $2^{-128}$,
[`McaTaperHalf.all_width`](../../../ArkLib/Research/ProximityGap/Frontier/McaTaperHalf.lean)
certifies **339,592,721 safe errors** for every positive width and every
injective grid over a prime field with $p\ge P_{\rm BLS}$. The theorem
`production` adds smoothness and $p<2^{256}$ for an operational bracket.
This improves on the earlier one-cubic profile by 294,990 errors.
The [three-entry parent proof](mca-cubic-parents.md) already reaches
339,863,060 errors. This separate certificate isolates the effect of
tapering and mixed cuts without a Taylor parent.

## Interpolation

Use multiplicity 147, index 64, second-jet exponent at most 30, total cap 200 and height 9888. In layer b the first exponent runs from 0 through
`64−2b−[b≥20]−[b≥25]−[b≥29]`. This satisfies the required index inequality and the constant cap is antitone. For each grade t and displacement z set s=t+3z. If s<209 and t+2z is at least the threshold in the following table, use the mixed cover. Otherwise use the smaller of the column and row counts.

| z | 0 | 1 | 2 | 3 | 4–11 | 12–18 | ≥19 |
|---|---|---|---|---|---|---|---|
| threshold | 192 | 188 | 185 | 184 | 183 | 184 | 185 |

The mixed cut is `(0,q)` where q is `213−s` for s≤187, `211−s` for 188≤s≤190 and `209−s` otherwise. Every edge is covered by a source column with second exponent below q or by an output row with first exponent at least q. The existing `CubicSupportBudget.block_eq` applies directly. A cover need not be optimal. Exhaustive arithmetic also finds these cuts attain the least among the one-axis alternatives for all 42,411 blocks. There are 299 mixed blocks and their unweighted rank saving totals 4,433.

At A=734,149,103 the weighted budget comparison reads

    81,209,457,429,371,967,574 − 2^30 × 75,632,200,804 = 184,950,741,078 > 0.

Reducing A by one with this fixed height loses 258,972,736,953 units. The integer price is 785,209,367. The exceptional charge is 154083680138687105156104416817950719520 with slack 11507483271551272717737708950804965 under the BLS budget. The final steps invoke `S16L30Region.line_onecubic`, the scalar safety reduction, `epsMCA_interleaved_eq` and `mca_floor_of_safe`.

## Reproduction

Run `python3 -B scripts/probes/replay_mca_taper_half.py` for a separate
integer check of the cover, column surplus and full exceptional charge.
The Lean proof evaluates 21 blocks of grades with kernel reduction.
