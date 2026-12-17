# A five-agreement cap of 631 from four directions at infinity

On 32 distinct points of affine three-space in characteristic zero or
greater than seven, at most **631** noncollinear full planes contain at
least five points. This improves the [642 bound](mixed-line-pair-prices.md).
Here a full plane means its whole intersection with the given set. The
proof uses three small projection obstructions, a dual obstruction and
two additional incidence counts.

For a dimension-two Reed–Solomon code on **any smooth 32-site coset**,
write $B=\lfloor q/2^{128}\rfloor$. At **631 through 1127** the first
MCA failure is **28 errors** and first list failure is **31 errors**, for
every positive finite width. In particular this settles eleven further
budgets. These are exact thresholds, without a claim that 631 itself is
the largest possible number of bad labels.

The geometry is written, with an [exact finite certificate](../../../scripts/probes/probe_affine_direction_prices.py).
[Lean checks the point prices and the final strict inequality](../../../ArkLib/Research/ProximityGap/Frontier/AffineDirectionPrices.lean)
given the geometric inequalities. It also [certifies a prime at the new
endpoint and the failure and list statements there](../../../ArkLib/Research/ProximityGap/Frontier/AffineDirectionEndpoint.lean).
The [four-direction lemma, high-line count and four-element difference bound](affine-four-directions.md)
also have Lean proofs. The [fourteen-site cap](affine-four-directions.md#a-kernel-proof-directly-for-arbitrary-received-pairs)
now applies directly to arbitrary received rows. The [full Lean safety proof](affine-full-plane-kernel.md) starts at 705.

## Directions on the four-line union

Inside a spanned plane, use the projective completion. Let $W$ be the
union of the full lines with exactly four received sites, $w=|W|$, and
$b$ the number of those lines. Only these lines count toward the
valency $j$ at a point of $W$. Thus $3j\le w-1$ and $\sum j=4b$.
A line of the family sent to infinity has four selected directions.
At a point of valency $j$ on it, the other $j-1$ lines give disjoint
parallel triples on the $w-4$ remaining points. Changing which pair of
directions serves as axes is allowed.

We use two small difference facts. For a three-element set, if a
nonzero directed difference occurs twice, the set is an arithmetic
progression. Indeed two such ordered pairs share a vertex, necessarily
the end of one and start of the other. With steps $d$ the only
differences occurring twice are $d,-d$ in characteristic other than
two and three.

A four-element set has a nonzero directed difference occurring exactly
once in characteristic zero or greater than seven. Suppose every
difference repeats. If two equal differences share a vertex, normalize
the resulting progression to $0,1,2$. To repeat the difference 2, the
fourth point must be $-2,-1,3$ or $4$. In each case the positive
difference from the least to the greatest of these integer representatives
occurs once, since the span is at most four and the characteristic is zero
or at least eleven. Otherwise each unordered pair has difference, up to
sign, equal to that of its disjoint pair. Normalize two such pairs to
$\{0,1\}$ and $\{u,u+1\}$. The two diagonals have differences $u+1$
and $u-1$ up to sign. Equality up to sign forces $2=0$ or $2u=0$,
both impossible.

### Thirteen points

If $w=13$, call the valency-four sites high. Every high site is joined
to every other site by a four-line. No four-line contains three high
sites. Otherwise put it at infinity and use two as axes. The nine
remaining sites are a complete three-by-three grid. A third high
direction would project the grid onto three intercepts. The sets of
intercepts of any two rows are nontrivial translates and would have to
be identical. A three-element set cannot be invariant under such a
translation in the given characteristic.

If $b\ge11$, then the number $h$ of high sites is at least $4b-39$,
and $\binom h2\le b$ by the preceding paragraph. Also $b\le13$.
These inequalities leave only $b=11,h=5$ with the other eight sites of
valency three. Every high site uses its four lines to meet the other
four high sites. Ten lines each have two high sites and the eleventh
has none. The latter meets at most eight other lines at received sites.
This would leave at least two disjoint pairs, whereas
$5\binom42+8\binom32=54$ of the 55 pairs intersect at a site.
Therefore **$b\le10$**.

### Fourteen points

If $w=14$ and $b\ge13$, the valency cap is four and the total
shortfall from four is at most four. The at most four deficient sites
lie on at most twelve four-lines. Put a four-line with no deficient
site at infinity. In each of its four directions the ten finite sites
are three parallel triples and one singleton.

Choose coordinates with two such directions given by $x$ constant
and $y$ constant. Among the three rich rows and three rich columns
there are at least eight of the nine possible intersections, since
each family covers nine of ten sites. Two of the rows are therefore
full with an identical set of three abscissas. In a third direction
$x-my$ constant, the intercepts on these two rows are translates by
$m$ times the row spacing. Together they have at most four values,
so the translates overlap in at least two values. This nonzero
translation occurs at least twice as a directed difference of the
abscissas. The fourth direction $x-ny$ constant gives another such
difference on the same rows. Hence $n=-m$.

Repeat the argument in the coordinates $x'=x-my$, $y'=y$, using the
new pair of axes. The remaining two directions now have coefficients
$-m$ and $-2m$, which would have to be opposites. This forces $3m=0$.
Consequently **$b\le12$**.

### Sixteen points

For $w=16$ a high site has valency five. Again it is joined by a
four-line to every other point. If a line contains three high sites,
put it at infinity and use two high directions as axes. The twelve
points are in a four-by-four array with one hole per row and per column.
In the third high direction $x-my$ constant there are four intercepts.
Every two rows have three intercepts each, hence at least two in common.
For **each** ordered pair of distinct ordinates, multiplying their
difference by $m$ thus gives a repeated directed difference of the
abscissa set. Equivalently, for every pair of columns the difference
of their abscissas divided by $m$ is a repeated difference of ordinates.

Writing $X,Y$ for the two coordinate sets, the row argument gives
$m(Y-Y)\subseteq X-X$ with **every nonzero value on the left repeated
on the right**. The column argument gives the reverse inclusion
$X-X\subseteq m(Y-Y)$. Hence every nonzero difference of $X$ repeats,
contrary to the four-element difference fact.

Thus at most two high sites lie on any four-line. There are at most
twenty four-lines by the valency sum, so $\binom h2\le b\le20$
gives $h\le6$. Now $4b\le64+h$ gives **$b\le17$**. The same argument
bounds the number of intersecting pairs by $2(4b-w)+12$, since
$\binom j2\le2(j-1)+2[j=5]$ for $1\le j\le5$.

### A dual exclusion on twelve sites

Suppose the **whole plane** has twelve received sites and nine four-lines.
The valencies are all three. Every pair of four-lines meets at a received
site, since $12\binom32=\binom92$. Dualize the nine lines to nine points.
The twelve sites give twelve triples covering all pairs. A full three-line
in the original configuration would give three concurrent triple lines
in the dual. Their triples are disjoint because no pair of the three
original sites can also share a four-line. They thus partition the nine
dual points.

Send one of these three triple lines to infinity. The other two become
parallel rows with three points each. The line joining any point on one
row to any point on the other contains a third selected point. This
must be at infinity. All nine joins therefore have at most three
directions. The corresponding differences between the two sets of
abscissas have at most three values. As in the thirteen-site argument
two translates of a three-element set would coincide, an impossibility.
Thus **no full three-line occurs** in this case.

## Charging parity and incidence with a four-line

Use the partition and notation of [mixed line prices](mixed-line-pair-prices.md#the-exact-partition-identities).
In a full plane $P$ of size $x$ let $a,b$ count three- and four-lines,
$H=4b-w$, and $E_{ij}$ count intersecting pairs of the indicated sizes.
Write $r_i,s_i$ for the numbers of incident three- and four-lines at
site $i$ globally, and $r_{iP},s_{iP}$ for their local versions.
Define $D_P=\sum_{i\in P}r_{iP}[s_{iP}>0]$.

Through each three-line the 29 exterior points partition into blocks
of lengths $x-3$. At least one block is odd. Also, whenever $s_i>0$,
anchor a four-line at $i$. Each of the $r_i$ three-lines with that
anchor spans a unique plane in which it contributes to $D_P$. Hence

$$
 \sum_P a[x\text{ even}]\ge\tfrac13\sum_i r_i,\qquad
 \sum_P D_P\ge\sum_i r_i[s_i>0].
$$

With $S=7000000$ use the following integer numerators.

| $A_3$ | $A_4$ | $B_H$ | $B_{44}$ | $B_{34}$ | $B_{33}$ | $C$ | $T$ | $Z$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|373590|2700000|8036000|3626000|906290|162820|1991850|242340|29750000|

For every plane the local certificate gives

$$
 S Q_P + A_3a(x-3)+A_4 b(x-4) \ge
 S[x\ge5]+B_H H+B_{44}E_{44}+B_{34}E_{34}+B_{33}E_{33}
       +C a[x\text{ even}]+T D_P .
$$

Here $Q_P=\sum_{K\subset P}\binom{|K|}2(x-|K|)/(32-|K|)$ sums over
the full lines of the plane. The earlier proof gives $\sum_P Q_P=496$
unless the whole configuration is collinear, when the claim is immediate.
For $x\le4$ the only new check is a three-line on four sites, costing
$S(3/29+1/5)+A_3>C$.

For $x\ge5$, start with the [necessary profiles](mixed-line-pair-prices.md#exhaustive-local-certificate-and-why-it-covers-actual-planes)
and their bounds on the intersection counts. Remove the four excluded
types above, then use the new bound on $E_{44}$ for $w=16$. In every
plane a site with a three-line has $s_{iP}\le\lfloor(x-3)/3\rfloor$.
For any nonnegative integer $m$, the local condition
$2r_{iP}+3s_{iP}\le x-1$ also gives

$$
 E_{34}\le 3am+w\max\left(\{0\}\cup
 \{(j-m)\lfloor(x-1-3j)/2\rfloor:m<j\le\lfloor(x-1)/3\rfloor\}\right).
$$

Indeed separate $r_{iP}s_{iP}$ at $m r_{iP}$ and charge only positive
remaining parts on the union of four-lines. The verifier uses this
additional bound for $6\le x<20$. Finally
$D_P\le\min(3a,E_{34},w\lfloor(x-4)/2\rfloor)$, by counting at the
covered sites. All replacements on the right are upper bounds.

Of 4,186,495 profiles, the thirteen-, fourteen- and sixteen-site arguments
remove 12,180, 21,920 and 25,990. The dual argument removes one. The
remaining 4,126,404 all pass. Only the following profiles can attain
equality, in the order $(x,\text{largest line},a,b,w)$.

$$
 (5,2,0,0,0),\quad(5,4,0,1,4),\quad(12,4,0,9,12).
$$

## Equality would require a fractional number of planes

Sum the plane inequalities and apply the two new counts and the previous
partition identities. For $M$ counted planes the result is
$SM\le496S+\sum_i z(r_i,s_i)$, where

$$
 z(r,s)=\tfrac{29 A_3-C}{3}r+7A_4s-B_H(s-1)_+
 -B_{44}\binom{s}{2}-B_{34}rs-B_{33}\binom r2-Tr[s>0].
$$

All 96 point states with $2r+3s\le31$ have $z\le Z$, with equality
only at $(0,3)$. Thus $M\le496+32Z/S=632$. If $M=632$, all sites and
all plane inequalities must be tight. The global count of intersecting
four-line pairs is then $32\binom32=96$. Each tight five-site plane
contributes zero and each tight twelve-site plane contributes 36, since
all its valencies are three. This contradicts $36\nmid96$. Therefore
**$M\le631$**.

## Exact intervals and reproduction

A finite bad label supplies one of the counted planes. Distinct labels
give distinct planes by nonjointness. For arbitrary positive width use
[the detecting-triple projection](mixed-line-pair-prices.md#operational-scope-and-reproduction).
Smoothness gives $32\mid q-1$. Characteristics 3, 5 and 7 require
extension degrees divisible by 8, 8 and 4 respectively. No such power
lies in $[631\cdot2^{128},1128\cdot2^{128})$, by integer comparison.
Characteristic two cannot supply the subgroup.

At four agreements the [common-product construction](affine-full-plane-kernel.md)
gives 1,128 distinct bad labels on every such coset. Independently,
the list argument uses the budget lower bound 496. This proves the
two first failures stated at the start. The field $p=2527\cdot2^{126}+1$
has budget 631. The certificate checks the full order of 3 modulo $p$
and a primitive 32nd root, and replays all 1,128 witnesses at this prime.

```sh
python3 -B -m scripts.probes.probe_affine_direction_prices
python3 -OB -m scripts.probes.probe_affine_direction_prices
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineDirectionPrices.lean
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirtyTwoAffineOperational
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineDirectionEndpoint.lean
```
