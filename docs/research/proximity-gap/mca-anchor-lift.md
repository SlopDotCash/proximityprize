# Three more physical agreements at half rate

At length `2^30`, the [padded divided difference](padded-deep-mca.md)
gives a half-rate MCA failure at 520,093,697 errors. The Lean-checked
[three-site construction](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftProduction.lean)
lowers this to **520,093,694 errors** on every smooth domain in a finite field of
size below `2^256`, at any positive width. This is an upper bound on the
first failing count. [Averaging over a subfamily](mca-anchor-lift-four.md)
saves a fourth site and gives further savings for smaller fields.
The seven-site refinement in the earlier note uses
an additional selection by pattern weight.

## A simpler family to count

Use a 256-point quotient with fibres of size `m = 2^22`. As in the
two-anchor construction, each mask chooses 130 roots outside the two
anchors, with all original path sums seven. Forbid the inverse position
at the top of the tree, so the power indexed by 192 is free for common
zeros. At each fork record the signed difference of its child
occupancies. Retain **all** masks for which the sum of the absolute
differences is at most four. The definition is in
[McaAnchorLiftBase](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftBase.lean).

The last 32 forks have difference zero because their leaf paths have
equal sums. Of the other 31 differences each contributes either zero,
one with two choices of sign, or two with two choices of sign. Hence
the first five coefficients of `(1 + 2X + 2X²)^31` sum to 654,845
possible signed patterns. Each determines the rotated signature by
adding opposite corrections to the two subtrees at each fork.
[McaAnchorLiftPalette](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftPalette.lean)
uses the relaxed cap 699,050. At fixed product each rotated signature
fixes the square of the negative-anchor value. The resulting palette
fits three copies of every possible value since
`3 × 2 × 699050 = 4194300 ≤ m`.

For an independent check of the count, let `C(d,h,k)` be a polynomial
in `Z` marking the number of selected positions strictly below a node
of remaining depth `d`. Each path below it needs occupancy `h` and
the subtree must have exact cost `k`. At depth zero the only nonzero
entry is `C(0,0,0) = 1`. At the next depth sum

    choose(2,l) choose(2,r) Z^(l+r) C(d,h-l,i) C(d,h-r,j)

over occupancies `l,r ∈ {0,1,2}` and `i+j+|l-r|=k`. Negative indices
give zero. Take the coefficient of `Z^130` in
`C(6,7,k) + Z C(6,6,k)`. The top orientation has already been fixed.

| Cost | Masks |
| ---: | ---: |
| 0 | 19878478791668058450363743269840562360 |
| 1 | 668206480583986902545515935252810544704 |
| 2 | 2978312923980245097025006580993913740352 |
| 3 | 35370038496248060266415570289053680301344 |
| 4 | 65585984745654425549240960713516480009856 |

The [mass calculation](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftMass.lean)
uses a packed generating function. The sum is
104622421125258385873677417262086725158616, exceeding
`256 × (2^128 + 256)`. The original signature fixes even parity, so
128 product buckets and two signs at the positive anchor suffice.
One joint class contains at least `2^128 + 256` masks.

## From the quotient to the prize predicate

[McaAnchorLiftNorm](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLiftNorm.lean)
groups the locators, budgets evaluation collisions outside the power
image and transports the cyclic witness to a reindexed smooth coset.
For `B = floor(q / 2^128)`, keep `2B+1` members when `B < 256` and
`B+256` otherwise. In the latter case `q-256 ≥ B²`, and
`128 choose(B+256,2) < 256 B²`, leaving strictly more than `B`
distinct challenges for one common evaluation point.

[McaAnchorLift](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorLift.lean)
allows the received centre to vary inside the negative-anchor fibre.
The 130 full ordinary fibres, the positive anchor, the common zeros
and the three extra sites give `130m + m + (m-1) + 3 = 553648130`
agreements. On this same support, clearing the denominator rules out
a direction polynomial of degree below `128m`. This gives actual MCA
events for the selected challenges. No safety result at 520,093,693
errors follows from this argument.
