# External triangles around a complete quadrangle

Assume the [line-pencil account](affine-line-pencils.md) and its
[local exclusions](tight-plane-exclusion.md). Put $D=1376-M$ where $M$
counts spanned planes on at least four of the 32 sites. The field has characteristic different from two. All counts concern full lines and full planes.

**Disjoint case.** If the large planes defined in
[Pasch flags](plane-pasch-flags.md) are pairwise site-disjoint, then
$D\ge7$. The proof also covers no large planes. The [overlap argument](plane-overlap-exclusion.md) completes the
unrestricted result under these local exclusions.

Three facts have a wider range. An external graph at a seven-site
plane has just four kinds of nontrivial components when every join
is ordinary or Pasch. With no exceptional plane, a surplus of at most
two units after the basic site and parity charges forces disjoint
components of six or ten sites outside the large planes. A line of
length at least four forces $D>8$.

## The external graph

Let $A$ be a seven-site plane having six triple lines. Call the four
degree-three sites high and the other three low. Each pair of high sites
has a unique low third point, and opposite edges on the four highs have
the same low point. A high and a low also determine a triple line.
The three low points are noncollinear.

Assume every plane joining a triple $J$ of $A$ to a triple $K$ meeting
$A$ in a single site of $J$ has type $(5,2)$ or $(6,4)$. A type gives
the site count and the triple count. Call the former an ordinary join
and the latter a Pasch join. Send $A$ to the plane at infinity. The
other 25 sites form a graph, with an edge when the direction of their
line is a site of $A$. This is precisely a crossing triple $K$. Give
the edge that direction as its color. Each color is a matching because
a four-site line is excluded.

In a join through $J$ the sites off $A$ are either two vertices with
one edge, or three vertices forming a triangle whose three colors are
the sites of $J$. Indeed at most three exterior pairs are available in
the second case. The three further triples of the Pasch must use them
separately. Thus any two edges meeting at a vertex whose colors lie
on $J$ force a triangle there. No vertex can use all three colors on
$J$. Every triangle of the graph arises in this way since its three
directions are collinear and distinct.

At a vertex $v$ there cannot be three high colors. Otherwise the
three neighbors would have all three mutual edges in the three
distinct low directions. Those directions would be collinear. Nor
can one high and two low colors occur. At the high neighbor there
would be the original high edge and edges of two further, distinct
high colors, just excluded.

It follows that the components containing edges are exactly among
the following possibilities. Write $F_A$ for the edge count and $P_A$
for the number of ordinary joins, within the component.

| Component | $F_A$ | High edges | $P_A$ |
|---|---:|---:|---:|
| All edges low | $f$ | 0 | $2f$ |
| Single high edge | 1 | 1 | 3 |
| Triangle | 3 | 2 | 5 |
| Complete graph on four vertices | 6 | 4 | 4 |

Indeed, any nonsingleton component with a high edge contains a
triangle. An additional edge at a triangle vertex requires two high
and one low colors there, not on a single triple line. Each pair
forces the edge between its neighbors. This gives the complete graph
on four vertices, and no further attachment is possible because
degree is at most three. Its six colors are distinct. If the high
colors at the initial vertex are $a,b$ and its low color is $c$,
the $ab$ completion gives the other low and the $ac,bc$ completions
give the other two highs. The four exterior sites cannot be coplanar
since their six directions span $A$. Each edge has two or three joins
according to its color. Subtract three per triangle to count the
ordinary joins. In particular $3P_A\ge2F_A$.

## Prices and the finite inventory

Use the nonnegative plane and line charges $b_\pi,\ell_K$ of the
line-pencil account. An uncovered site contributes $17/4$. A large
plane, also called an owner below, has type
$(7,6),(9,10),(11,16),(13,26)$ in that order. Write their counts
$u,v,y,w$. At $D\le6$ the [previous exceptional table](plane-pasch-flags.md)
is unchanged. The checker repeats the degree-sequence sieve at six
and excludes both a Fano subset and the eight-site Hesse arrangement.
All sites of every owner other than a seven-plane have local degree
at least three.

Reserve the full charges of exceptional planes and of all owners.
A site outside these planes costs at least $1/4$. Indeed any triple
contained in none of them gets $1/20$ from each of its Pasch planes.
Its line surplus plus those shares equals the sum of
$$
h(d_i)=\frac{17}{4d_i}+\frac{d_i-1}2-\frac73
$$
over its sites plus $1/4$ per ordinary join, as in the previous
proof. These are the only active plane types for that line. We have
$dh(d)\ge1/4$, $h(d)\ge1/12$, and $h(d)\ge11/48$ for $d\ge4$.
All inside incidences on these triples are available in addition
to the outside-site charge.

Each two-site line of an owner needs an odd partner in its pencil.
The owner demands total $N=3u+6v+7y$. An ordinary three-site plane
serves at most one and pays $1/4$. A five-site plane serves at most
two and pays at least $1/2$. Let $t$ demands be met by exceptions,
with $t$ at most the number of odd exceptions times $u+v+y$.
For $C=7u+9v+11y+13w\le32$, total exceptional size $X$, and $z$
outside sites,
$$
z\ge\max(0,32-C-X+2t),\qquad
D\ge\frac{z+N-t}{4}+\frac34v+\frac{43}{20}y+\frac94w+
\sum_{E\text{ exceptional}} b_E.
$$
The $2t$ incidences count separately in the different exceptional
planes. At most two planes total can be exceptional or of size
eleven or thirteen. This enumeration gives 2,237 tuples before
the $D\le6$ filter, of which fourteen with one exception and ten
without exceptions pass. No tuple with two exceptions passes.

## Exact costs of the exceptional planes

In the fourteen surviving tuples the exception $E$ has type $(6,3)$,
$(7,5)$ or $(8,7)$, and the only owners have size seven or thirteen.
For the first two types, a triple shared with a thirteen-plane
would add three further incidences in $z\ge32-C-X+2t$, which already
excludes that tuple. Such a shared triple cannot be an ordinary
partner pair. Thus each triple of these first two types can be shared
with at most one owner, necessarily of size seven.

On a triple of $E$ with local degree vector $r$, minimize its entire
line surplus. Begin at $r$ with the contribution $p(\sum r_i-3)$
from $E$. Other active planes increment degrees by permutations of
$001,111,122$ at prices $p(1),p(3),p(5)$ respectively. Allow $122$
at most once and only for a possibly shared triple. Inactive planes
change neither degrees nor price. Each added incidence is represented
exactly once since any other triple meeting the given one defines
its join plane. At every step the process may stop and pay
$-7+(17/4)\sum_i1/d_i$. Coordinates are at most fifteen. The exact
minimum in this relaxation is given here.

| $r$ | No owner | At most one seven-owner |
|---|---:|---:|
| 122 | $61/120$ | $3/80$ |
| 133 | $1/2$ | $41/240$ |
| 223 | $7/48$ | $7/240$ |
| 222 | $3/20$ | $1/30$ |

None of these $\ell_K$ was used in the outside-site or parity charges.

* For $(6,3)$ the three lines are of type 122 and intersect pairwise,
  so at most one can be shared with disjoint owners. The total
  $b_E+\sum_{K\subset E}\ell_K$ over its triples is at least
  $11/5+3/80+2(61/120)=781/240$.
* For $(7,5)$ with degrees 1222233 all five lines intersect pairwise.
  Every line therefore has intersection count four, giving one 133
  and four 223 lines. Again at most one is shared. The minimum total
  is $5/2+41/240+4(7/48)=781/240$. With degrees 2222223 the three
  lines through the high point are 223 and the remaining two are 222.
  The exact plane charge is $23/2-3p(4)-2p(3)=16/5$. Even allowing
  every line to be shared gives a total at least $161/48$.
* For $(8,7)$ with degrees 12333333, delete the degree-one site.
  Seven sites with six triples remain, so its former line used two
  degree-three sites. The original shapes are one 133, two 233,
  four 333. Hence $b_E=20-p(4)-2p(5)-4p(6)=187/60$.
  With degrees 22233333 let $n_j$ count lines containing $j$
  degree-two sites. Then $\sum n_j=7$, $\sum jn_j=6$,
  $\sum\binom j2 n_j\le3$. Thus
  $b_E=20-\sum n_jp(6-j)\ge18/5$.

Substituting these lower bounds in place of the original exceptional
plane charges excludes all fourteen tuples.

## Two units of slack allow no crossings

Now there is no exception. Call the right side of the basic inequality
the baseline, and let $s$ be the difference between the allowed deficit
and this baseline. The next two arguments apply whenever $s\le2$ and
the same plane types are the only ones present.

For a crossing triple $K$ and an owner triple $J$ through the common
site, their join is ordinary or Pasch. An ordinary join pays a further
$3/4$, consisting of its own $1/2$ and the $1/4$ increment on $K$.
Its two-site pairs each use one noncentral point of $J$ and one of
$K$. None is a demand of that owner or of a disjoint owner. Also the
two constituent triples determine the ordinary join uniquely, and
only $J$ belongs to an owner. Thus no payment is used twice.

At an owner of minimum local degree three use the same external graph.
If it has $f>0$ edges and $p$ ordinary joins, it costs at least
$11f/48+3p/4$ beyond baseline. If $p=0$, every edge lies in at least
three graph triangles. Each nonisolated vertex has degree at least
four, giving at least ten edges. For $p=1$ at least one edge lies in
three triangles, requiring seven edges. For $p=2$ some triangle is
needed and there are at least three edges. These cases and $p\ge3$
all exceed two units.

For a seven-owner the component table leaves only a single low edge
$K$, costing at least $2(3/4)+1/12=19/12$. There is room for no other
component at any owner. Thus its other endpoints are outside sites.
Their degrees must be at least two since degree one costs an extra
$5/3$. Join another triple through one such endpoint to $K$. A Pasch
would supply another crossing triple at the same seven-owner site.
An ordinary join gives $1/4$ extra on each of its two nonowner triples,
also impossible since $19/12+1/2>2$. This proves the assertion.

## Outside components

With no crossings, all triples exterior to the owners are entirely
outside. Each ordinary join there costs one extra unit including the
two line increments and its $1/2$ plane charge. Two ordinary joins
would force all outside degrees to be three. The total intersection
count on any outside line would then be six, so its number of
ordinary joins would be divisible by three. This excludes exactly two.

Suppose the only ordinary join is between $K,Q$ at $x$. All other
outside triples have constant degree along the triple since each
incident Pasch contributes one to the degree at every site.
For $K$, the two other sites have degree $d_x-1$. If $d_x\ge3$,
take a third triple $R$ through $x$. In the Pasch of $K$ and $R$,
either of the two other triples meets both off $x$. It has to be
uniform yet contains degrees $d_x-1$ and $d_x$. Thus $d_x=2$,
leaving four degree-one sites, which cost too much.

Every connected outside component therefore has constant degree.
Degree zero or at least five exceeds slack two at one site, degree
one exceeds it on a whole triple, and degree four needs at least
nine sites costing an extra $2/3$ each. Degree two gives a single
six-site Pasch, costing two extra units.

At degree three every line belongs to exactly two Pasch planes.
Form the simple graph on Pasch planes joining two when they share a
triple. Every vertex has four distinct neighbors. Two triples in
a Pasch meet at a site, and the third triple there forms Pasches
with each, distinct from the initial plane. It is shared by the
corresponding neighbors. Hence all four neighbors are adjacent to
one another. Each graph component is a complete graph on five
vertices, with ten shared triples and therefore ten sites. Distinct
graph components cannot share a site since any intersecting triples
would have a Pasch. This also identifies the ten-site configuration
as the incidence pattern of Desargues.

For $D\le6$ the ten no-exception tuples have the following $z$ values
at each permitted slack.

| Slack | $z$ |
|---:|:---|
| 0 | 0, 3, 6, 9, 12, 18 |
| 1 | 2, 5, 11 |
| 2 | 4 |

A disjoint union of ten-site components and at most one six-site
component when slack is two leaves only $z=0$. Its owner sizes are
$7,7,9,9$.

## Project from a saturated site

In this final tuple equality forces exactly eighteen ordinary
three-site partner planes, no crossings, and no other plane with at
least five sites outside the four owners. Indeed a $(5,2)$ or Pasch
requires intersecting triples, and the only such pairs are internal
to one owner. Other five-site planes cost strictly more than their
partner demands.

At each of the six degree-four sites $i$ of the two nine-owners, look
at the 23 sites outside its owner. Every pair there spans a plane
with $i$. No additional owner site can lie in that plane, since
the line to any other owner site has a third owner site and the
plane would have at least five sites. The 23-site pairs thus split
into triangles from four-site planes and single edges from ordinary
planes. The graph of the latter has all degrees even, and its size
is $\binom{23}2\equiv1\pmod3$ modulo three. A single edge is
impossible, so at least four ordinary planes contain $i$. Each of
the eighteen partner planes uses two sites of one owner that are
unsaturated in that owner. It can
therefore contain at most one of the six saturated sites. This
requires $24\le18$, proving the disjoint-case contradiction.

## Long-line extension through eight units

The original 205,406 longest-line profiles have just two rows with
$(32-d)b_{\rm lower}/(x-d)\le8$ for longest line size $d\ge4$.
At $(x,d,a)=(11,4,14)$ all eleven sites are covered, with degree caps
$3^4,5^7$ and degree sum 42. Filling to the caps from one gives
$\sum\binom{r_i}2\le74$, raising the normalized bound to $49/5$.

At $(11,5,15)$ all six sites off the longest line have degree five
and each site of that line has degree three. After sending the line
to infinity the fifteen edges on the six remaining sites split into
five perfect matchings of parallel lines. Two matchings form a
six-cycle. By an affine change of coordinates its vertices in order
are $(0,0),(0,1),(1,1),(1,y),(x,y),(x,0)$. The remaining edges are
the three opposite edges and two distance-two triangles. Each of
the remaining matchings must contain exactly one opposite edge.
Thus $03,15,24$ are parallel and $y=-1/x=(y-1)/(x-1)$. Here
$x\ne0,1$ by the disjoint vertical lines. These equalities give
$2y=0$, impossible since $y\ne0$ and the characteristic is odd.
Summing over a longest-line pencil proves $D>8$ for any longest
line of size at least four in a noncollinear configuration.

## Replay

    python3 -B scripts/probes/probe_plane_external_components.py
    python3 -BO scripts/probes/probe_plane_external_components.py

The checker uses the preceding local profile generator and exact
rational arithmetic. It verifies the finite inventories, local
price optimization, allowed color patterns, the exceptional-plane
substitutions and final numerical alternatives. The geometric and
component implications above are written proofs.
