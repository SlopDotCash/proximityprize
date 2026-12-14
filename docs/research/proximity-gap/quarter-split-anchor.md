# Quarter-rate MCA with a separate choice of targets on each branch

On every smooth coset of length $2^{30}$ at rate $1/4$ and positive
width, the first MCA failure at tolerance $2^{-128}$ is at most
**792,723,456 errors** for
$$
 q < 67080335775319950793255579884657789532758641070433297760349027955616528728064.
$$
This increases the [previous field cutoff](quarter-interval.md) from
about $1.08116\cdot2^{255}$ to $1.15863\cdot2^{255}$. It improves
the failure bound by one site in the added range. It leaves both the
BLS bound and the bound for all $q<2^{256}$ unchanged.

## Counting the additional locator classes

Keep the [four reserved fibres](quarter-padded-anchor.md) and the
66-element masks of that construction. Each anchor has 64 odd leaves
in its reciprocal tree. At the two edges below the root, the four
subtrees each have eight sibling pairs of leaves. In **each subtree**
choose either $\{2,3\}$ or $\{3,4\}$ independently. Allow one value
from that set per sibling pair, as the target path sum at both leaves.
There are $2^8+2^8-1=511$ choices per subtree because the all-three
vector occurs twice.

The earlier estimates $U,O,Q$ for the raw count, the opposite-anchor
overlap and the quarter-turn overlap apply unchanged. Indeed each
four-leaf block lies inside a single subtree, so its two prescribed
pair sums differ by at most one. This is the only bound on the target
values needed for the opposite-anchor test. The quarter-turn test needs
only equality within each pair. All path sums still occur twice,
so there are at most 128 constant terms. At each fixed constant term
a signature still requires at most two slots.

For each choice of two adjacent target values the eight-pair subtree
has 21 types up to child swaps. Start with three unordered choices
at a four-leaf block and take unordered pairs twice, giving 6 and
then 21 types. Delete the duplicate all-three type, leaving 41.
Joining two such subtrees gives 861 types in a half. Multiply the two
half polynomials with the root occupancy forced to zero, including
multiplicities from the swaps. This counts $511^4$ signatures. The
[integer calculation](../../../scripts/probes/probe_quarter_split_anchor.py)
discards signatures with $U<3\cdot10^{33}$, then takes the highest
$3\cdot2^{19}$ remaining scores $4U-2O-4Q$ counting multiplicities.
The four sums are

| Quantity | Count |
|---|---:|
| Raw | 6309934253224361658223011729530711778316 |
| Opposite overlap bound | 2365296922433722208049853726412111692 |
| Quarter-turn overlap bound | 547144351081298067476489049372892492 |
| Union lower bound | 25232817841648253996206041254472531319912 |

One constant term therefore has at least
$M=197131389387876984345359697300566650937$ masks. As before,
the four fibres have room for all assigned slots and $2^{22}-1$
common zeros.

## Distinct scalars

For $q<2^{255}$ use the previous bound. Otherwise let
$B=\lfloor q/2^{128}\rfloor$ and keep $K=B+19\le M$ masks,
using $q<(M-18)2^{128}$. Over evaluation points outside the quotient
grid the total number of colliding pairs is at most
$$
 64\binom K2\le32M(B+18)<19(2^{128}B-256)\le19(q-256).
$$
The strict inequality holds at $B=2^{127}$ and the right side has
greater slope. Some evaluation loses at most 18 labels, leaving
more than $B$. The received pair, divided differences, support
nonjointness and extension to positive widths are exactly those of
the four-fibre argument. This is a written bound with an executable
count. It does not decide the exact crossing.

~~~sh
python3 -B scripts/probes/probe_quarter_split_anchor.py
~~~

[Lean checks the product-class and collision inequalities](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSplitAnchor.lean)
after the pattern count. The construction and enumeration are written inputs.
