# Pasch planes force extra incidences

On every smooth 32-site coset, at dimension two and every positive
finite width, the first MCA failure is **29 errors** and the first
list failure is **31 errors** for
$1370\le \lfloor q/2^{128}\rfloor\le4959$. The safe radii are
$[0,29/32)$ and $[0,31/32)$, respectively. This extends the
[previous interval](plane-site-debits.md) by one budget.

The new geometric bound is **1370** spanned planes containing at
least four sites under the same local exclusions. The most difficult
case has four disjoint seven-site planes. Each additional triple
through a low-degree site in one of them either costs extra or forces
two more incidences at high-degree sites. Counting those incidences
even on triples entirely inside the union gives the improvement.

## Five units

Use the [line account](affine-line-pencils.md), [local exclusions](tight-plane-exclusion.md)
and [field-size sieve](hesse-budget-sieve.md) as in the
[previous proof](plane-site-debits.md). For 32 sites with distinct
abscissas write $M$ for the number of spanned planes containing at
least four. The collinear case is immediate. Assume $M\ge1371$, so

$$
\sum_\pi b_\pi+\sum_K\ell_K+\frac{17}4(32-U)=1376-M\le5.
$$

The three terms are nonnegative. A longest line with at least four
sites still costs at least $32/5$ in its pencil. Call full three-site
lines **triples**, with local degrees $r_i$ in a plane and global
degrees $d_i$ at a site. Allow $d_i=0$ this time.

In the [odd-plane table](odd-plane-pencils.md) retain all the ordinary
types. Call the following planes **large**, with $x$ sites and $a$
triples. The last column counts lines with exactly two sites, by
$\binom{x}{2}-3a$.

| $x$ | $a$ | $b_\pi$ at least | two-site lines |
|---:|---:|---:|---:|
| 7 | 6 | 0 | 3 |
| 9 | 10 | 3/4 | 6 |
| 11 | 16 | 43/20 | 7 |
| 13 | 26 | 9/4 | 0 |

In the seven-site plane each triple has local degrees $2,3,3$.
In all other large planes every site has local degree at least three.
The replay with five units gives the following remaining **exceptional**
planes, allowing all profiles that survive the local relaxation.

| $x$ | $a$ | $b_\pi$ at least |
|---:|---:|---:|
| 6 | 0 | 4 |
| 6 | 1 | 9/2 |
| 6 | 2 | 7/2 |
| 6 | 3 | 11/5 |
| 7 | 4 | 99/20 |
| 7 | 5 | 5/2 |
| 8 | 7 | 13/6 |
| 9 | 9 | 11/3 |
| 10 | 12 | 115/24 |
| 12 | 20 | 5 |

Each costs at least $43/20$ and strictly more than $x/4$. When $x$
is odd, $8b_\pi>12+x$. At most two planes altogether can be exceptional
or have size 11 or 13.

## Allocate the charges

Call a site outside if it lies on no large or exceptional plane. Write
$z$ for their count. Reserve the entire charge of each exceptional,
eleven-site or thirteen-site plane.

* On every triple in no large or exceptional plane, use $1/20$ per
  incident $(6,4)$ plane. The only possible active planes are $(5,2)$
  with local intersection count $c=1$, and $(6,4)$ with $c=3$.
  Here $c=\sum_{i\in K}(r_i-1)$ on the triple $K$.
  The [outside allocation](plane-site-debits.md) gives at least
  $h(d_i)=17/(4d_i)+(d_i-1)/2-7/3$ per incidence, **plus $1/4$ per
  incident $(5,2)$ plane** from $p(1)-1/2$. This leaves that plane's
  full $b_\pi$ available. For $1\le d\le15$ we have $h(d)\ge1/12$
  and $dh(d)\ge1/4$, the latter sharp only at three. An uncovered
  site costs $17/4$. This gives $z/4$ and also pays for every inside
  incidence on the indicated triples.
* Select triples in large planes with at least three active planes.
  Call these costly. Use the [overlap allocation](plane-site-debits.md)
  on selected triples only. For the two new large types the count
  satisfies $7\le c\le15$, so $p(c)\ge(3+c)/4+1/24$ without using
  any plane charge. The same estimate with the previous fixed shares
  holds for the other large types. Thus each selected triple costs at
  least $35/48$, less at most $1/4$ for each exceptional plane
  containing it. The six-site shares in the two allocations go to
  distinct triples.

A large plane disjoint in sites from all other large planes is called
isolated. For each of its two-site lines choose a second odd plane
through that line. Such a partner exists since the pencil gives
$\sum_\pi(x_\pi-2)=30$. A partner cannot be large. A three-site
partner serves at most one such demand and costs $1/4$. A five-site
partner serves at most two and costs at least $1/2$, since demands
from distinct isolated planes use disjoint pairs and any other plane
shares at most one line with a fixed plane. These payments are
compatible with the selected triples. Indeed a $(5,2)$ partner's
two-site line uses one site of each of its two triples away from
their intersection. Neither triple can lie on another large plane.
There is no charge from $(5,2)$ spent on the outside allocation.
Exceptional partners will be counted separately.

## Overlapping large planes

If $A,B$ share a triple, each contributes at least three costly
triples other than the shared one. At a site with local degree at
least three in $A$, any nonshared triple in $B$ through that site
joins the incident triples of $A$ in distinct planes. Two of those
incident triples already span $A$. There are at least two such sites,
and at most one site on the shared triple has local degree two in
$B$. Thus at least $1+2$ triples qualify on that side, and likewise
on the other. If $m$ counts exceptional planes, these six triples
cost together with the exceptions at least

$$
6\cdot35/48 + m(43/20-2/4).
$$

Each exception contains at most one triple per side. Hence $m=0$,
and seven costly triples would exceed five. No further large plane
$C$ can meet $A$ or $B$. If it shares a triple with $A$, it adds at
least three costly triples outside $A$, of which at most one lies in
$B$. If it meets $A$ without a shared triple it adds at least two
through their common site outside $A$, again at most one in $B$.
The same argument excludes any second overlapping pair disjoint
from $A,B$, since that pair forces at least four more costly triples.

Any isolated large plane now requires at least $3/4$ in unused
payments, from its own charge or the odd partners. This already
exceeds the remaining $5-6\cdot35/48$. With just $A,B$, neither can
have size 11 or 13 since its entire charge was reserved. At least
17 sites are outside. This too is impossible.

Hence no two large planes share a triple. At a common site of two
large planes every incident triple of either is costly, since it has
its own plane and at least two distinct joins with the opposite
plane. Four such triples exclude two exceptions by
$4\cdot35/48+2(43/20-2/4)>5$. Participation by an eleven-site or
thirteen-site plane forces at least five triples and its entire plane
charge, also too much. Two distinct common sites anywhere would force
at least seven triples, since at most one triple passes through both
sites. Choosing two participants at each site loses at most $4/4$
per exception and $7\cdot35/48+m(43/20-1)>5$. Four participants
at one site would already force eight triples at the same allowance.

## The remaining integer profiles

There is now at most one site of overlap. Write $j=2,3$ for the
number of large planes through it, $k$ for the number of those of
size nine, and put $j=k=0$ if all large planes are isolated. These
participants cover $R=6j+1+2k$ sites if $j>0$, otherwise $R=0$.
Select $2j+k$ costly triples through the common site, with at most
one loss per participant per exception.

Write $u,v,y,w$ for the numbers of isolated planes in increasing
order of size. They cover $C=7u+9v+11y+13w$ sites and require
$D=3u+6v+7y$ partners. Let $x$ now be the sum of exceptional plane
sizes and $p/240$ the sum of their tabulated lower costs. Let $t$
demands be served by exceptional partners. Each uses two sites
already in the isolated planes, counted separately in each exception.
Consequently

$$
C+R\le32,\qquad 32+2t\le z+C+R+x,
$$
$$
\frac{z+D-t}{4}+\frac34 v+\frac{43}{20}y+\frac94 w+
\frac p{240}+(2j+k)\frac{35}{48}-\frac{mj}{4}\le5.
$$

For $j>0$, $m\le1$ and $u+w\le2$. Substituting the coverage bound
and $p\ge60x$ already contradicts the cost inequality. The exact
profile loop gives minimum $17/3$ even allowing two exceptions.

For $j=0$ we get $3\le u+w\le4$ by the same substitution and the
space bound. Equality at three requires $y=0$ and no exceptions
since $p>60x$ with any exception. At four we must have $u=4$ and
$v=y=w=0$. Here $t=0$ gives $p\le480$, too small for an exception.
If $t>0$ some exception is odd, giving $2p>720+60x$, while
$z-t\ge(4-x)/2$ and the cost inequality give the reverse.
Thus $z=32-C$. The remaining possibilities are

| $u$ | $v$ | $y$ | $w$ | $z$ | lower cost |
|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 1 | 5 | 5 |
| 3 | 1 | 0 | 0 | 2 | 5 |
| 3 | 0 | 0 | 0 | 11 | 5 |
| 4 | 0 | 0 | 0 | 4 | 4 |

In the first three cases every outside site must have degree three.
Every triple touching such a site is entirely outside, since an inside
incidence would cost extra. This requires seven or more outside sites.
At eleven there are eleven outside triples. Each has total intersection
count six, and no $(5,2)$ contribution is possible by its extra $1/4$.
It must belong to two $(6,4)$ planes. These are Pasch configurations,
four triples meeting pairwise at six distinct sites, so each such
plane lies entirely outside. Then 22 triple-plane incidences must be
divisible by four, a contradiction.

## The last four sites

There are four isolated seven-site planes and four outside sites.
After the twelve parity demands, at most two units remain. Only
outside degrees two, three and four are affordable, by the $dh(d)$
table and the other three outside sites. If $a,c$ count outside
degrees two and four, their total charge together with the degree
three sites is at least $1+a/3+2c/3$. They have $12-a+c$ incidences.

Count **all** triples not in a large plane. Mark an inside incidence
on any of them as a flag. If a triple has $j'$ outside sites, then
$j'-\binom{j'}2\le3-j'$. At most six outside pairs can occur, so
the number of flags satisfies $F\ge6-a+c$.

Split flags into $L$ low and $H$ high according as the incident
site has degree two or three in its unique large plane. A low flag
costs at least $1/12$. A high flag has global degree at least four
and costs at least $11/48$. For each low flag on triple $K$ join $K$
to either of the two incident triples $J$ in its large plane.
The $2L$ joins are distinct as pairs $(K,J)$, since each $J$ has
one low site. Let $P$ of them give $(5,2)$ planes, costing an extra
$P/4$ from the outside allocation. For fixed $K$ each such plane
determines $J$.

Each other join gives a Pasch plane. Its other two triples pass
through the two high sites of $J$ and are outside the large planes.
Indeed they meet the owner plane exactly there, and no other large
plane has either site. They thus give two high flags. A high flag
can arise at most three times, once per incident owner triple $J$.
That triple and the high flag's triple determine the Pasch plane,
and the unique low site of $J$ determines the other line $K$ there.
Hence $4L-2P\le3H$ and

$$
\frac L{12}+\frac{11H}{48}+\frac P4\ \ge\ \frac{L+H}6.
$$

Equality needs $P=0$ and $4L=3H$. The total costs at least
$1+a/3+2c/3+(6-a+c)/6=2+a/6+5c/6$. Thus $a=c=0$ and $F=6$.
But equality would require $7\mid F$. This proves **$M\le1370$**.

## Scope and replay

Apply [projection and the circuit lower example](affine-line-pencils.md)
in the sieve band and the [odd-characteristic result](affine-four-hit-rigidity.md)
above it. The exact maximum at four agreements remains open.

    python3 -B scripts/probes/probe_plane_site_debits.py --deficit 5
    python3 -BO scripts/probes/probe_plane_site_debits.py --deficit 5
    scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.PlaneSiteDebits
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PlanePaschFlags.lean

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/PlanePaschFlags.lean)
checks the new local inequalities, overlap and disjoint integer
alternatives, parity and flag arithmetic. The finite profile
classification is an exact Python replay. The geometric implications
and assembly here are written proofs.
