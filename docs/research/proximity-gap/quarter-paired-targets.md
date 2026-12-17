# Quarter-rate MCA with two unequal sibling pairs

At length $2^{30}$, dimension $2^{28}$ and tolerance $2^{-128}$,
the first MCA failure is at most **792,723,456 errors** on every smooth
coset and at every positive width whenever the field order satisfies
$$
  2^{254} \le q <
  68770345248463737470024803523479887446975366909187226323555075791077513363456.
$$
The strict cutoff increases from about $1.16801\cdot 2^{255}$ in the
[four-leaf construction](quarter-block-anchor.md) to
$1.18782\cdot 2^{255}$. This improves the known ceiling by one error
for the added fields. The prime $19313\cdot 2^{241}+1$ lies in the new
interval and has a subgroup of order $2^{30}$.

Two changes work together. Allowing a pair of unequal target sums in
each of two places increases the population while preserving its product
parity. Subtracting unavoidable collisions on the original grid lowers
the number of surplus candidates needed from 19 to 14. In fact the larger
population would violate the previous sufficient inequality $32M<19\cdot 2^{128}$.

## Masks and anchors

Scale to the subgroup, write $m=2^{22}$ and identify the image of
$Y=X^m$ with $V=\mu_{256}$. Reserve the four anchors $\mu_4$ and let
$T$ be a 66-element subset of the other 252 points. Write
$L_T(Y)=\prod_{t\in T}(Y-t)$ and $c=L_T(0)$.

Fix a primitive 256th root $\zeta$. For each anchor $a$, organize the
ordinary sites $a\zeta^j$ in the [reciprocal tree](quarter-padded-anchor.md#encoding-a-signature).
Each pair $\{j,-j\}$ has occupancy 0, 1 or 2 according to membership
in $T$. The children of an even pair have representatives $j/2$ and
$128-j/2$. The top pair has occupancy zero. The 64 leaves correspond
to odd pairs. A signature lists the 64 sums of occupancies from root
to leaf. For $U_j=(1-\zeta^j)(1-\zeta^{-j})$, the factorization
$U_{2j}=U_j U_{128-j}$ gives
$$
 L_T(a)^2=a^{66}c\prod_{j\text{ leaf}}U_j^{e_j}.
$$
Thus after fixing $c$, each selected signature needs at most **two**
physical sites above its anchor, one per possible value of $L_T(a)$.

In a four-leaf block prescribe, up to tree symmetries,
$$
 (l,l+t,r,r+v),\qquad t,v\in\{0,1\},\qquad |l-r|\le 1,
$$
with all entries between 1 and 7. Allow zero or two unequal sibling
pairs across the entire signature. Consequently the sum of the entries
is even. Internal nodes contribute even multiples to that sum, so the
number of odd exponents in $T$ is even. Anchor translations preserve
this parity. Therefore $c$ takes at most 128 values throughout the union.

## Two intersection bounds

For a signature $e$, let $U(e)$ be its number of masks at one anchor.
We bound its overlap with masks admitted by another anchor.

* At the opposite anchor the translation by 128 swaps sibling
  occupancies. If the two child occupancies in a four-leaf block are
  $x,y$, the new difference of pair minima is $l-r-2(x-y)$. The leaves
  within each pair exchange places, which preserves their minimum.
  Every change above the block adds the same quantity to both minima.
  Count a mask in $O(e)$ only if this difference has absolute value at
  most one in every block.
* At a quarter turn, let $a_0,b_0,c_0,d_0$ be the indicators of
  $j,-j,128+j,128-j$. The two occupancy differences, up to sign,
  are $a_0+b_0-c_0-d_0$ and $a_0+d_0-b_0-c_0$. If the first is zero,
  the total is even, so a second difference of size at most one must
  also be zero. Then $a_0=c_0$ and $b_0=d_0$. For a sibling pair of
  equal occupancy $u$ we thus count only $\binom2u$ orientations instead
  of $\binom2u^2$. At unequal siblings retain all orientations. Call
  the resulting upper bound $Q(e)$.

Use the same signature family at every anchor in relative coordinates.
Within one anchor distinct signatures give disjoint families. Summing
the first two terms of inclusion-exclusion over the four anchors yields
the lower bound $4\sum U-2\sum O-4\sum Q$ for the number of distinct
masks, since there are two opposite and four adjacent pairs.

## Reproducible selection

The [integer verifier](../../../scripts/probes/probe_quarter_paired_targets.py)
selects $s=3m/8=1,572,864$ signatures per anchor. It uses 1,421,632
with equal siblings throughout and **151,232** with two unequal pairs.
A partially used orbit contributes its actual number of selected
signatures, since the counts are invariant under child swaps.

For inherited sum $h$ and occupancies $z,x,y$ on the three internal
nodes in a block, the four leaf occupancies are $i,i+t,j,j+v$ with
$i=l-h-z-x$ and $j=r-h-z-y$. Discard values outside $[0,2]$. Give a
node of occupancy $d$ the weight $\binom2d Z^d$ with the two modifications
above for the overlap counts. Join two subtrees by multiplying their
polynomials at inherited sum $h+d$, then summing over the parent
occupancy $d$ with its weight. At the root use occupancy zero. The
coefficient of $Z^{66}$ gives the desired count.

Search pruning only chooses candidates. Verification canonicalizes
each selected orbit by sorting its two subtrees recursively, checks
distinctness and recomputes the multiplicity from the full leaf vector.
The three sums use exactly the following integers.

| Quantity | Value |
|---|---:|
| $\sum U$ | 6468844850969428371671507373140470771484 |
| $\sum O$ | 2209685603939107405072835555092435548 |
| $\sum Q$ | 607820674061586576463812529727709276 |
| Distinct masks, lower bound | 25868528749973588925570028571332787377736 |
| One product class, lower bound $M$ | 202097880859168663481015848213537401389 |

Each half-tree has only 126 sites. Its generating polynomial coefficients
are bounded by $2^{126}$, allowing carry-free packing in base $2^{128}$.
The top product uses unpacked coefficients. The verifier also checks all
$2^{14}$ site assignments in a block. The `--direct` pass recalculates
the selected trees with ordinary coefficient arrays.

## Saving collisions on the original grid

Set $B=\lfloor q/2^{128}\rfloor$ and $K=B+14$. The field cutoff ensures
$K\le M$. Retain any $K$ of the masks with common $c$ and define
$$
 f_T(Y)=(Y^{66}+c-L_T(Y))/Y.
$$
Both extreme coefficients cancel, so these are distinct polynomials
of degree at most 64. At every point in $T\cap T'$ the difference
$f_T-f_{T'}$ vanishes. If the 252 site multiplicities are $d_j$, then
$$
 \sum_{T<T'} |T\cap T'|=\sum_j\binom{d_j}2
 \ge \tfrac12\big((66K)^2/252-66K\big).
$$
Each of the $q-256$ trial points outside $V$ would lose at least 14
labels if all evaluations gave at most $B$ distinct values. The number
lost at a trial is at most its number of colliding pairs. Subtracting
the compulsory roots from $64\binom K2$ therefore gives
$$
 7056(q-256)\le 11772K^2+504K.
$$
But $11772K^2+504K\le(11772M+504)K<7056(q-256)$.
The last inequality follows at $q=2^{254}$ by integer comparison and
then throughout the interval by $11772M+504<7056\cdot 2^{128}$, using
$K\le q/2^{128}+14$. Choose $z\notin V$ with more than $B$ distinct
labels $-f_T(z)$.

## One received pair for all labels

Allocate up to two sites per signature per anchor as above. On an
assigned site $x$ over $a$ with locator value $w$, put
$u_x=(a^{66}+c-w)/a$. On ordinary sites put $u_x=(Y^{66}+c)/Y$.
Set $u_x=0$ on unused reserved sites. At least $4(m-2s)=m$
reserved sites are unused. Take $m-1$ as the simple roots of a common
monic polynomial $H$. Receive the pair
$$
 \left(\frac{H(x)u_x}{x^m-z},\frac{H(x)}{x^m-z}\right).
$$
For label $-f_T(z)$, the folded polynomial
$$
 H(X)\frac{f_T(X^m)-f_T(z)}{X^m-z}
$$
has degree at most $64m-1$. It agrees on the $66m$ ordinary sites
over $T$, all $m-1$ common zeros, and at least one assigned site.
A degree-below-$64m$ explanation $b$ of the second received coordinate
on this same support would make $(X^m-z)b-H$ vanish at $67m$ points.
Its degree is at most $65m-1$, and it cannot vanish identically since
$H$ is nonzero of degree below $m$. Hence each of the more than $B$
labels witnesses an MCA event at $2^{30}-67m=792,723,456$ errors.
Scaling transports the witness to every smooth coset. Repetition and
projection to one row give every positive interleaving width.

## Proof boundary and replay

[ReservedCollisionBudget](../../../ArkLib/Research/ProximityGap/Frontier/ReservedCollisionBudget.lean)
proves the finite collision inequality. [QuarterPairedTargets](../../../ArkLib/Research/ProximityGap/Frontier/QuarterPairedTargets.lean)
checks the parity lemmas, arithmetic, label conclusion from the shared-root
hypotheses, primality and the order-$2^{30}$ root. The tree enumeration
and its application to the actual physical supports are a written proof
with an external certificate. The exact first failing count remains open.

```sh
python3 -B scripts/probes/probe_quarter_paired_targets.py --direct
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReservedCollisionBudget ArkLib.Research.ProximityGap.Frontier.QuarterBlockAnchor
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterPairedTargets.lean
```
