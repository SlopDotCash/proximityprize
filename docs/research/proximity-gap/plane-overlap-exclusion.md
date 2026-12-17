# Excluding plane overlaps at deficit six

On every smooth 32-site coset at dimension two and every positive finite
width, the first MCA failure is **29 errors** and the first list failure
is **31 errors** for $1369\le \lfloor q/2^{128}\rfloor\le4959$. The
safe radii are $[0,29/32)$ and $[0,31/32)$ respectively. This adds
budget 1369 to the [previous result](plane-pasch-flags.md).

The geometric conclusion under the same exclusions is **at most 1369
spanned planes containing four or more sites**. Here we show how a
small improvement to the price at a site of degree five controls planes
sharing a triple. For disjoint planes, the [external graph argument](plane-external-components.md)
uses the directions through a seven-site plane and a packing obstruction
on 23 sites. Both arguments are written proofs with exact finite checks.

## Charges at six units

Use the [line-pencil account](affine-line-pencils.md) for 32 sites in
affine three-space with distinct abscissas, in odd characteristic with
the [local exclusions](tight-plane-exclusion.md) including exclusion of
the eight-site Hesse arrangement. The collinear case is immediate.
If the plane count $M$ is at least 1370, then

$$
D=1376-M=\sum_\pi b_\pi+\sum_K\ell_K+\tfrac{17}{4}(32-U)\le6.
$$

A longest line of size at least four would cost at least $32/5$ in
its pencil. The exact profile replay allows six units and gives the
same lower costs and tables as [at five units](plane-pasch-flags.md).
Large planes have sizes $7,9,11,13$ and contain $6,10,16,26$ triples
respectively. Each incident triple in a seven-plane has degrees
$2,3,3$. All sites of the larger types have local degree at least
three. Write $m$ for the number of exceptional planes. Reserve their
entire charges, at least $43/20$ each, as well as the entire charges
of the eleven- and thirteen-site planes.

Use the outside allocation and the odd partners of isolated large
planes exactly as in the preceding proof. An outside site is in no
large or exceptional plane. A large plane is isolated if it shares
no site with another large plane. The contributions of the outside
sites and isolated large planes are disjoint from the following
allocation on selected triples of nonisolated large planes.

Call a triple costly if it belongs to a large plane and has at least
three active planes. Select such triples and assign the previous
fixed shares from planes of types $(5,2),(6,4),(7,6),(9,10)$. With
$c$ counting the other triples meeting the given one in a plane, its
price plus share is at least $(3+c)/4$, with an extra $1/24$ in a
large plane. An exceptional plane can fall short by at most $1/4$.
Thus the basic cost per selected triple is $L=35/48$ less at most
$1/4$ per containing exception. The following additions are compatible.

* For a site of global degree $d\ge5$ add $3/80$ per incidence,
  since $17/(4d)+(d-1)/4-29/16\ge3/80$ there and is nonnegative
  at every degree from 1 to 15.
* If the chosen large plane has size at least nine add $1/3$ per
  selected triple there. Indeed $6\le c\le15$ and
  $p(c)\ge(3+c)/4+1/24+1/3$.
* Each further active plane beyond three adds $3/4$ before any
  exceptional loss.

## A shared triple

Suppose $A,B$ share a triple $K$. At a site of $K$ high in $B$
(local degree at least three), each other triple in $A$ through the
site is costly. Joining it with the incident triples of $B$ gives
distinct active planes since two intersecting triples already span
$B$. As [before](plane-pasch-flags.md), this gives at least three
costly triples on each side outside $K$. Each exception can contain
at most one on each side. The inequality
$6L+43/20-2/4>6$ rules out all exceptions. If $A$ has size at least
nine it contributes at least four, with the extra $1/3$ on each,
and $7L+4/3>6$. Likewise for $B$.

Both are therefore seven-planes. If their low sites on $K$ coincide,
eight costly triples pass through sites of global degree at least five,
and $8(L+3/80)>6$. Otherwise there is one common high site, giving
four such triples, and one additional costly triple from each of the
two other sites. If $K$ has just two active planes then its global
degrees are $4,4,5$, and its charge is
$2p(5)-7+(17/4)(2/4+1/5)=7/120$. With more active planes it is itself
costly, so the same lower bound holds. The total is at least

$$
6L+4\cdot3/80+7/120=55/12.
$$

Two further costly triples would exceed six. Hence no other large
plane $C$ meets either side. Indeed if it shares a triple with $A$
it supplies at least three costly triples outside $A$, of which at
most one lies in $B$. The same applies with the sides exchanged.
If it shares no triple with either side but meets one, it supplies
two costly triples through the common site, each having its own plane
and at least two joins. A separate overlapping pair also supplies at
least four further costly triples.

Each remaining large plane is therefore isolated and requires at
least $3/4$ in plane charge or odd partners. At most one fits. Since
$A\cup B$ covers eleven sites, at least $32-11-13=8$ sites remain
outside, already costing too much.

## Several meeting sites

Two large planes meeting at a site now have no common triple.
All their incident triples at that site are costly by the two-join
argument. At two distinct meeting sites choose two planes at each,
giving at least seven costly triples since at most one passes through
both sites. The loss per exception is at most $4/4$.
Thus $7L+43/20-1>6$ excludes exceptions. Three meeting sites would
give at least $12-\binom32=9$ triples. Three participants at one
site and a second meeting would give at least $6+4-1=9$ as well.

Every participant has size seven, since one of size at least nine
would contribute the additional $1/3$ on at least three of the
selected lines and $7L+1>6$. Here we select all incident lines
through the meetings. With four distinct participants the lines at
the two sites are disjoint as sets of triples. Eight lines cost
$8L$, leaving no room for an isolated plane, and the four participants
cover only 26 sites. With two or three participants the union has
size at most 19. At most one isolated plane fits, and its size is at
most nine since the other types cost more than $6-7L$. At least four
outside sites now cost an additional unit. This too is impossible.

## A single meeting site

Let $j$ be the number of participants. Five participants already
give ten costly triples, and the exceptional charges exceed any loss
on the selected lines from those five. An eleven- or thirteen-site
participant would give at least five lines in total including three
with the additional $1/3$ and would retain its entire charge.
This exceeds six even before counting exceptions, whose net
contribution is nonnegative. Thus $2\le j\le4$ and all participants
have size seven or nine. Let $k$ count those of size nine.

Write $u,v,y,w$ for the numbers of isolated large planes in increasing
order of size. Put $C=7u+9v+11y+13w$, $N=3u+6v+7y$ and
$R=6j+1+2k$. Write $X$ for the sum of exceptional sizes and $t$ for
the number of isolated demands served by exceptional partners. As
before, $t\le N$ and each odd exception can serve at most $u+v+y$.
There are at most two exceptions and planes of size 11 or 13 combined.
With $z$ outside sites, we have
$$
C+R\le32,\qquad z\ge\max(0,32-C-R-X+2t),
$$
$$
D\ge \frac{z+N-t-mj}{4}+\frac34v+\frac{43}{20}y+
\frac94w+\sum_{E\text{ exceptional}} b_E+(2j+k)L+k.
$$

The $mj/4$ allowance counts at most one selected line per participant
per exception. The last $k$ pays for three increments per nine-site
participant. Of 3,113 tuples exactly one fits. It has two seven-site
participants, two isolated seven-planes, five outside sites, no
exception and lower cost $17/3$.

The common site must be low in both planes since any additional
incident triple within them would cost at least $L>1/3$. Each of the
four joins across the two pairs of incident triples is ordinary
$(5,2)$ or Pasch $(6,4)$. No other large plane contains either
triple. A Pasch gives two further triples through the four high
noncentral sites, each with two inside incidences of degree at least
four. These further triples belong to no large plane. Their four
incidences cost at least $4\cdot11/48$ by the outside allocation.
If all four joins are ordinary, each selected triple has at least
three active planes. With exactly three it has global degrees $4,3,3$
and costs
$$
p(5)+2(p(1)+1/4)-7+(17/4)(1/4+2/3)=15/16.
$$
With more it costs at least $L+3/4$. Thus the four triples improve
the bill by at least $4(15/16-L)>1/3$. Both alternatives fail.

## Conclusion and replay

The [disjoint case](plane-external-components.md) excludes the last
possibility, proving $M\le1369$. Apply the [order-32 sieve](hesse-budget-sieve.md),
[projection and circuit construction](affine-line-pencils.md) and
the [odd-characteristic bound above the sieve band](affine-four-hit-rigidity.md).
The four-agreement maximum itself remains open.

    python3 -B scripts/probes/probe_plane_overlaps.py
    python3 -BO scripts/probes/probe_plane_overlaps.py

The replay includes the 218,604 local profiles, all the overlap
checks and the disjoint-case verifier. The geometric implications
and operational assembly are written.
