# Charging the planes through a full three-site line

For dimension two on a smooth 32-site coset and every positive finite
width, put $B=\lfloor q/2^{128}\rfloor$. For **1374 through 4959** the
first MCA failure is **29 errors** and the first list failure is **31**.
The safe real radii are $[0,29/32)$ and $[0,31/32)$, respectively.
This adds 25 integer budgets to the [1399 bound](hesse-budget-sieve.md).

Here is the geometric result. Take 32 points in affine three-space with
distinct abscissas over a field of characteristic different from two.
Suppose the eight-point arrangement below is excluded. Then at most
**1374** spanned planes contain at least four points. The hypothesis
holds for 32nd roots of unity and their translates by scaling in
characteristic zero or above $192^8$, and for every smooth field in
the budget interval 1128 through 1412. The [1410 bound](affine-four-hit-rigidity.md)
covers the rest of the stated operational range. The smooth four-hit
maximum between 1128 and 1374 remains open.

The key is to charge a plane separately for each three-site line in it.
A flat price per pair of intersecting lines forgets how the intersections
are distributed among the planes of a pencil. The distribution matters
both to the upper bound and to the conditions for approaching equality.

## The eight-point exclusion

Use the following eight triples on all digits from 0 through 8 except 5,
with no additional collinearity among these eight sites.

    012 036 047 138 146 237 248 678

These are exactly the incidences used in the [normalized Hesse
calculation](four-hit-hesse-exclusion.md). They give $s^2-s+1=0$ and
the same six projected values. Thus the cyclotomic norm argument
applies unchanged. In smaller characteristics the [field-size
sieve](hesse-budget-sieve.md) tests the images of $0,1,6,3,4,7,8$ first.
All 57,392,160 frames in the exceptional fields fail before the
unused point 5 is needed. Fields eliminated by the six-value test
need only $0,1,6,3,4,7$.

Consequently a plane with longest line of size three cannot have
eight points and eight triples, or nine points and at least eleven
triples. In the first case the unused pairs form a perfect matching.
Add a formal ninth point and the four triples on those pairs. In the
second case with eleven triples, the three unused edges have all
degrees even and form one triangle. Add it as a formal triple. Each
completion, including the already complete twelve-triple case, is a
Steiner triple system of order nine. The checker exhausts all 840
labelled systems and verifies transitivity of the normalized system
by translations. Choose the missing point 5 to be the formal point
or a point of the formal triangle, respectively. All eight needed
triples were present before completion.

## Why eleven sites cannot have seventeen triples

Suppose the longest line has size three. The four unused edges all
have even degrees and so form a four-cycle. Call its four sites low.
The other seven are high, with five triples each. Name the two used
pairs among lows $AB,CD$. They each complete to a high. Every low
then lies on three more triples, each using a pair of highs. This
leaves three triples entirely on highs. A high on $t$ of the two
special pairs lies on $1+t$ all-high triples, by counting its partners
among lows. Thus the three high triples are, up to naming,

    012 034 056     with AB0 and CD0
    012 034 156     with AB0 and CD1.

In the second case 0 and 1 each occur twice, so they must share a
triple. In either case, choose three disjoint high pairs at each low,
avoiding its already used high and all previously used pairs. Exhaustive
enumeration gives 48 ordered completions in the first case and 8 in
the second. Permutations of the highs preserving the displayed triples
and fixing the two assigned highs, together with swapping within each
low pair, act transitively in each case. Representatives are

    A 13 25 46    B 14 26 35    C 15 24 36    D 16 23 45
    A 13 25 46    B 14 26 35    C 05 24 36    D 06 23 45.

In the first case put $0=(0:1:0)$. By a projectivity on the pencil
through 0, take the three high lines to $X/Z=0,1,-1$ in order.
Set the line 13 to $Y=0$ and rescale $Y$ so point 2 has affine height
one. Then the high points in the affine chart are

    1=(0,0)   2=(0,1)   3=(1,0)   4=(1,y)   5=(-1,u)   6=(-1,v).

All lows have nonzero $X$ since 012 is full. Normalize it to one.
The pairs $AB$ and $CD$ have common $Z$ coordinates $t$ and $s$
respectively, allowed to vanish. Equating heights from the two
indicated lines at each low gives

$$
0=1-u+t,\quad y=1-v+t,\quad -u=y-1+s,\quad -v=-1+s .
$$

Thus $2(u-v)=0$, impossible.

In the second case put 012 at infinity, with 0 horizontal, 1 vertical,
and 2 of slope $t\ne0$. Use the intersection of 034 and 156 as origin
and scale the axes. Then $3=(1,0),4=(x,0),5=(0,1),6=(0,y)$.
None is the origin because the two triples are full. The lines
through 0 and 1 give $A=(1,a),B=(x,a),C=(c,1),D=(c,y)$. Now 25 and
26 give $y=1+t(1-x)$, whereas 24 and 23 give $y=1+t(x-1)$.
This forces $2t(x-1)=0$, again impossible.

## Accounting for each pencil

A plane always means the entire intersection with a plane spanned by
a noncollinear triple. Lines also include all their sites. Write $x$
for the plane size, $D$ for its longest line size, $a$ for the number
of full three-site lines, $w$ for the size of their union, $r_i$ for
their local degrees and $E=\sum_i\binom{r_i}2$. Let $M$ count planes
of size at least four, $L$ count all full three-site lines, $d_i$ be
their global degrees, and $U$ their number of covered sites.
For a collinear configuration $M=0$. Otherwise use the
[full-pencil identities](four-hit-hesse-exclusion.md) with

$$
Q_\pi=\sum_{K\subset\pi}\binom{|K|}2\frac{x-|K|}{32-|K|},\qquad
S_\pi=\frac52 Q_\pi+\frac7{29}a(x-3)-[x\ge4].
$$

The sum in $Q$ is over all full lines, including two-site lines.
The pencil of each line partitions the sites outside that line. Thus
$\sum Q_\pi=496$, $\sum a(x-3)=29L$ and $\sum S_\pi=1240+7L-M$.

For each three-site line $K$ in $\pi$ let
$c_{\pi K}=\sum_{i\in K}(r_i-1)$. This counts other three-site lines in
the plane meeting $K$ at a site, so $0\le c_{\pi K}\le a-1$ and
$\sum_K c_{\pi K}=2E$. Each such pair determines its plane. Hence

$$
k_K=\sum_{\pi\supset K} c_{\pi K}=\sum_{i\in K}(d_i-1)\le42,
$$

since $1\le d_i\le15$ on $K$. Call a plane active for $K$ if its
$c_{\pi K}$ is positive.

For $k=3m+r$, $0\le r<3$, put

$$
F(k)=7-\frac{17}4\left(\frac{3-r}{m+1}+\frac r{m+2}\right).
$$

Our price $p(c)$ at $c=0,\ldots,5$ is respectively
$0,3/4,11/10,29/20,9/5,49/24$. For $c\ge6$ it is $F(c)$.
Subadditivity on sums through 42 and $p\ge F$ give

$$
\sum_{\pi\supset K}p(c_{\pi K})\ge p(k_K)\ge
7-\frac{17}4\sum_{i\in K}\frac1{d_i}.
$$

The last inequality balances the three positive degrees with their
sum fixed. Lean proves both inequalities and the summation over an
arbitrary finite pencil. The verifier also minimizes the left side
over all compositions of each $k_K$ independently.

## The plane inequalities

We verify $S_\pi\ge\sum_K p(c_{\pi K})$. It is immediate for ordinary
three-point planes. For the rest use the same longest-line, degree,
balanced-pair and $Q$ bounds as in the [1399 argument](four-hit-hesse-exclusion.md).
For clarity, when $D\le3$ the exact value is
$Q=3a(x-3)/29+(\binom x2-3a)(x-2)/30$. When $D>3$, put $R=x-D$ and
use

$$
T\ge\max\left(\binom{x-1}2,\binom x3-\binom D3-
\left\lfloor\min(D,R+1)\binom R2/3\right\rfloor\right),
\quad
Q\ge\frac T{10}+\frac{a(x-3)}{290}+\frac{\binom D3 R}{10(32-D)} .
$$

Here $T$ counts noncollinear triples. We need the following refinements.

* For $D>3$, degrees on and off a longest line are bounded by
  $\alpha=\lfloor R/2\rfloor$ and $\beta=\min(\lfloor(x-1)/2\rfloor,R-1)$.
  Indeed no three-site line can use two longest-line sites. Each
  triple through that line uses one outside pair, and any other uses
  three. Therefore $3a\le2D\alpha+\binom R2$. Also
  $2E\le3a(\beta-1)$ and
  $2E\le 2D\binom\alpha2+2R\binom\beta2-(D\alpha+R\beta-3a)(\alpha-1)$.
  The latter subtracts the minimum loss per missing incidence, using
  $\binom t2\le t(h-1)/2$ at cap $h$.
* At $(x,D,a)=(11,4,15)$ the outside-pair bound is tight. All four
  longest-line degrees are three. The other seven sum to 33 at cap
  five, giving $E\le4\binom32+6\binom52+\binom32=75$.
* On the $w$ covered sites the positive degrees sum to $3a$ at cap
  $h=\lfloor(w-1)/2\rfloor$. Convexity bounds $E$ above by filling
  degrees to $h$ from one and below by balancing. Also $E\le\binom a2$.
  For odd $w$ the unused graph has even degrees and $J=wh-3a$ edges.
  It cannot have one or two edges. For $3\le J\le7$ it is a cycle or
  a union of two edge-disjoint cycles. The latter can share at most
  one vertex for lengths 3 and 3, at most two for lengths 3 and 4.
  Losing one local triple per cycle through a vertex therefore gives
  $E\le w\binom h2-(h-1)J+\max(0,J-5)$.
* Five sites cannot carry three triples, since two would leave a
  four-cycle of unused pairs. Seven triples on seven sites would be
  the Fano plane, impossible in odd characteristic. Use the exclusions
  above for eight, nine and eleven sites.

Let $e$ be the resulting upper bound on $E$. For $1\le a\le6$ bound
the total charge by $a\,p(a-1)$. For $a\ge7$ set
$z=\max(6,\lfloor 2e/a\rfloor)$ and bound it by

$$
aF(z)+(2e-az)(F(z+1)-F(z)).
$$

For every $6\le z\le42$ the line through these consecutive $F$ values
has nonnegative slope and majorizes all 43 prices. The verifier checks
this and the plane inequality on **218,604** profiles, including $a=0$
with zero charge. No assumption that every profile is realizable is needed.

## Spending at most one unit of surplus

Let $b_\pi$ denote $S_\pi$ minus the plane's total price. Let $\ell_K$
denote the amount by which the line's total price exceeds
$7-(17/4)\sum_{i\in K}1/d_i$. Each covered site pays $17/4$ in total.
The two nonnegative families therefore satisfy

$$
1376-M=\sum_\pi b_\pi+\sum_K\ell_K+\frac{17}4(32-U).
$$

Suppose $M\ge1375$. Then $U=32$ and at most one unit is available.
The following are all surviving profiles with $a\ge2$ and $b_\pi\le1$.
The last column lists possible local degree triples on each three-site
line. The eight-site row can be retained even though its seven covered
sites form a Fano plane.

| $x$ | $D$ | $a$ | $w$ | $E$ | Positive degrees | Lower bound on $b_\pi$ | Degree triples |
|---:|---:|---:|---:|---:|:---|---:|:---|
| 5 | 3 | 2 | 5 | 1 | 11112 | 1/2 | 112 |
| 6 | 3 | 4 | 6 | 6 | 222222 | 1/5 | 222 |
| 7 | 3 | 6 | 7 | 15 | 2223333 | 0 | 233 |
| 8 | 3 | 7 | 7 | 21 | 3333333 | 3/4 | 333 |
| 9 | 3 | 10 | 9 | 37 | 233334444 | 1/24 | 233 234 244 333 334 344 444 |
| 9 | 3 | 10 | 9 | 36 | 333333444 | 3/4 | 333 334 344 444 |
| 10 | 3 | 13 | 10 | 57 | 3444444444 | 0 | 344 444 |

The verifier enumerates positive degree sequences with sum $3a$ and
evaluates $E$ exactly. No unused degree $w-1-2r_i$ can exceed the
number of other vertices of positive unused degree. For each choice
of three sites, the number $a-1-c$ of disjoint triples must be between
zero and $\binom{w-3}2/3$. Finally the remaining $a-1$ intersection
counts must sum to $2E-c$ and each lies between the minimum and maximum
of the candidate counts. These are necessary tests only.

For each active plane in one pencil the table gives
$p(c)+b_\pi\ge(101+19c)/96$. For each site with $1\le d\le15$,
$17/(4d)+19(d-1)/96\ge197/120$. Three or more active planes for one
line would therefore cost at least
$3\cdot101/96+3\cdot197/120-7=173/160>1$ in their plane surpluses
and this single line surplus. The exact composition minimum is even
larger, $263/240$. Every line has at most two active planes and at least
one, since $-F(0)>1$.

### The star at each site is coplanar

If the lines through a site are noncoplanar, no plane contains three
of them. Otherwise a line outside that plane through the site would
have three different active planes, pairing it with the three inside.
Hence there are exactly three lines through the site, each using both
active planes. The three pair planes have local degree two there.

In any of the three planes the incident lines have shape 112, 222,
or two other degrees at least three. In the last case **both** incident
lines in this plane have those two high degrees, by the seven- and
nine-site rows. At any such high site an outside line is impossible
by the same three-plane argument. On each of these two lines the
other pair plane must therefore have shape 112. Those two planes
already cost one. The common line of either with the high-degree
plane also costs at least $p(1)+p(c)-F(1+c)>0$ for $c=5,6,7$.

Otherwise the three planes have counts $c_1,c_2,c_3\in\{1,3\}$ on
each incident line. Sum their plane charges (at least $1/2$ or $1/5$)
and add $p(c_i)+p(c_j)-F(c_i+c_j)$ for each of the three common lines.
All four multisets cost more than one, with cost $21/20$ for three
222 planes. This proves coplanarity at every site.

### No line can join two active planes

Suppose a line $K$ were active in two different planes. Their sets of
sites on $K$ of local degree at least two must be disjoint. At a site
in both, the coplanar star containing $K$ would determine both planes.
Every shape in the table except 112 has all three degrees at least
two, so both planes must have shape 112. Their plane charges already
cost one and $2p(1)-F(2)>0$ for $K$. Thus each line is active in
exactly one plane.

Every plane with $a\ge2$ is active for all its three-site lines, by
the table. The covered sets of these planes partition the 32 sites.
Indeed, intersecting lines determine a plane active for both and
each has just one such plane. In each group all the global degrees
at its $w$ covered sites are exhausted there. Summing its plane
surplus and its line surpluses gives exactly $S_\pi-7a+17w/4$.
The table leaves only $w=7,9,10$ at cost at most one, with lower
bounds $0,3/4,0$ respectively. The only partition is $7+7+9+9$,
costing at least $3/2$. This contradiction proves **$M\le1374$**.

## Operational consequence and verification

Use the [scalarization and circuit construction](four-hit-hesse-exclusion.md).
Each nonjoint label at four agreements gives a distinct spanned plane.
A generic functional preserves the selected detecting triples for
all labels, since there are at most 4960 and the field is much larger.
At three agreements all 4960 labels can be realized on any injective
grid since $q>\binom{4960}2$. For lists the two-site interpolation
bound is 496 and at one agreement at least $q$ codewords occur. These
give the two claimed first failures, including their endpoints.

Run the finite checks and the Lean component from the repository root.

    python3 -B scripts/probes/probe_affine_line_pencils.py
    python3 -O -B scripts/probes/probe_affine_line_pencils.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineLinePencils.lean

Lean checks the normalized eleven-site algebra, arbitrary line bills,
the active-plane bound and final partition inequality. The planar
geometry, computer-assisted profile and packing classifications,
propagation and operational application remain written arguments.
The [field-size sieve](hesse-budget-sieve.md) has its own replays.
This leaves the billion-site prize thresholds open.
