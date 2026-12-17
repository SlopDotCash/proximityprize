# A fourth agreement by averaging

The [three-site lift](mca-anchor-lift.md) uses every mask of cost at
most four. We can afford a fourth site per negative-anchor value if
we use at most `2^22 / (2 × 4) = 524288` rotated signatures. The key
is to keep **all masks of cost at most three** before averaging over
the remaining masks.

Let `S` be the original family, `U` its part of cost at most three,
and `f` the rotated signature. The two
[mass bounds](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftMassFour.lean)
are `|S| ≥ 104600 × 10^36` and `|U| ≥ 39000 × 10^36`.
The [signature counts](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftPaletteFour.lean)
are `|f(S)| ≤ 654845` and `|f(U)| ≤ 41665`. This leaves room for
482623 further signatures.

Apply [finite averaging](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftAveragingFour.lean)
to the complement of U in S. Deleting a smallest fibre at each
step leaves a subset T on at most 482623 labels satisfying

    654845 |T| ≥ 482623 (|S| - |U|).

Consequently

    654845 |U ∪ T| ≥ 482623 |S| + 172222 |U|
                   ≥ (482623 × 104600 + 172222 × 39000) × 10^36
                   > 654845 × 256 × (2^128 + 256).

No condition on the intersection of the two palettes is needed.
Every retained mask still has uniform positive signature seven,
exactly 130 ordinary sites and the inverse top position vacant.
The same product and positive-anchor pigeonholes therefore give
enough distinct locators. At four sites per negative-anchor value
we use at most `4 × 2 × 524288 = 2^22` sites in its fibre.

The [half-rate theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftProductionFour.lean)
proves strict MCA failure at **520,093,693 errors**, or
553,648,131 agreements, at every positive interleaving width on
smooth domains of length `2^30` over fields of size below `2^256`.
An exact first failure requires a matching safety result.

## Field-dependent gains

With a smaller budget, select fewer signatures and spend the freed
sites on additional copies of each value. The
[parameterized transfer](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftProductionFour.lean)
uses an integer cap `B ≥ floor(q / 2^128)` with `B ≥ 256`. Let `k` be
the number of extra signatures and `g` the number of sites per value.
The two numerical conditions are

    654845 × 256 × (B+256) ≤ (39000 × 654845 + 65600 × k) × 10^36
    (41665+k) × 2 × g ≤ 4194304.

For the last row the cap is
`floor(P_BLS / 2^128) = 154095187621958656428822154526901524485`,
where `P_BLS` is the BLS12-381 scalar modulus.

| Field size | Budget cap | k | g | Occupied sites at the second anchor | Failure count |
| --- | ---: | ---: | ---: | ---: | ---: |
| q < 2^256 | 2^128 | 482623 | 4 | 4194304 | 520093693 |
| q ≤ 2^255 | 2^127 | 45716 | 24 | 4194288 | 520093673 |
| q ≤ P_BLS | floor(P_BLS / 2^128) | 4938 | 45 | 4194270 | 520093652 |

Each count is `520093697 - g`. These arguments only need average
fibre sizes in the selected part. The [earlier written estimates](padded-deep-mca.md)
use the actual sorted distribution and save 7, 39 and 51 sites.
The [modified reservation](marked-child-anchor.md) saves 41 and 53
at the smaller budgets in a written proof. The
[Fourier bound](marked-child-fourier.md) isolates the limitation
of choosing the product and both signs within this family.
