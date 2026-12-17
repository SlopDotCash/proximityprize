# Twelve planar sites cannot carry twenty triples

Over **any field**, twelve distinct points of a projective plane
with no four collinear span at most **nineteen** collinear triples.
Consequently thirteen such points span at most **twenty-four**.
The proof uses no restrictions on abscissas or field size.

In particular this removes the twelve- and thirteen-site types
$(12,20),(13,25),(13,26)$ in the [32-site plane calculation](plane-seven-overlaps.md).
It is a local exclusion. The previous 1,368 bound applies independently.

## Two rooted enumerations

A point of a twelve-site configuration belongs to at most five
triples. Twenty triples would force equality everywhere. The unused
pairs form a perfect matching. Add a formal point and the six
triples on the matched edges through that point. The result is a
Steiner triple system on thirteen sites, abbreviated STS(13), in which
each pair occurs exactly once. Only the twelve remaining points
are assumed to have a geometric realization.

Here is a finite classification with no external input. Label a
triple $0,1,2$. The triples through 0 and 1 on the other ten sites
give two disjoint perfect matchings. Their union is either a ten-cycle
or a four-cycle and a six-cycle, alternating in color. Normalize the
cycles by writing the sites $3,4,\ldots,12$ in order, starting each
cycle with a 0-edge. The [verifier](../../../scripts/probes/probe_plane_twelve.py)
branches on an uncovered pair and tries each third point using two
other uncovered pairs. Every completion occurs exactly once.

Let $T$ be all translates modulo thirteen of $014$ and $027$. Let
$U$ be the result of replacing
$$
014,027,179,249\quad\text{by}\quad017,024,149,279.
$$
The verifier checks both complete pair inventories. It then maps
the normalized roots 0 and 1 to any ordered distinct points of each
model. The image of 2 is forced. Choosing the image of the first
site of a cycle forces the rest by walking the alternating matchings.
The resulting two disjoint sets of images cover every completion.

| Cycle lengths | Completions | From $T$ | From $U$ |
|---|---:|---:|---:|
| 10 | 200 | 20 | 180 |
| 4, 6 | 240 | 48 | 192 |

The same pair rule gives every automorphism of a model. Close
a partial bijection by forcing the third point of every known pair,
reject inconsistencies, then branch on the first unmapped site.
The two groups have orders 39 and 6. For $T$ any deleted site can
be carried to 4. For $U$ representatives of the four point orbits
are 4, 7, 6, 3. The checker verifies directly that the omitted
coordinates in the charts below, under these groups, cover all
thirteen possible deletions. No extension of an abstract symmetry
to a projectivity is required. These are relabelings of the input.

Write $P_i$ for each projective point. In a line label such as $03$,
the digits denote two distinct points. We use a thin space to separate
a two-digit index from its neighbor. The ordered frame in each
chart is normalized to $(1,0,0),(0,1,0),(0,0,1),(1,1,1)$. It is a
frame because none of its triples occurs in the complete incidence
inventory. Every other listed coordinate follows by intersecting
the indicated lines. The determinant of three points is written
$[i,j,k]$. No orientation or characteristic assumption is used.

## A common obstruction omitting 4 and 7

In both models use the frame $0,1,2,3$. On the line $03$ write
$P_{12}=(a,1,1)$, possible since $P_{12}\ne P_0$. Then
$$
P_6=(a,a,1)\quad(23\cap1{\,}12),\qquad
P_8=(1,a,1)\quad(13\cap06).
$$
In particular $a\ne0,1$ since $P_6\ne P_2$ and $P_{12}\ne P_3$.
On $2{\,}12$ write $P_{11}=(a,1,b)$ using $P_{11}\ne P_2$.
The intersections $28\cap1{\,}11$ and $12\cap0{\,}11$ give
$P_{10}=(a,a^2,b)$ and $P_5=(0,1,b)$.

The line through $3,5,10$ gives $bd=a$ for $d=1+a-a^2$.
Both $b,d$ are nonzero. Rescale to
$$
P_5=(0,d,a),\quad P_{10}=(d,ad,1),\quad P_{11}=(ad,d,a).
$$
The lines through $8,12$ and $0,10$ give $P_9=(1+a-ad,ad,1)$.
The remaining incidence
$$
0=[3,9,11]=-a^3(1-a)^2(1+a)
$$
forces $a=-1$. But then $d=-1$, $b=1$ and $P_{11}=P_{12}$.

## Model U omitting 6

Use the frame $0,1,2,3$ and again write
$$
P_{12}=(a,1,1),\qquad P_{11}=(a,1,b),\qquad P_5=(0,1,b).
$$
Here $b\ne0,1$ by $P_5\ne P_1$ and $P_{11}\ne P_{12}$.
Also $a\ne0$ since otherwise $P_{12}$ would lie on $12$,
which already contains the three sites $1,2,5$.
Set $q=(b-1)/b$. The intersections give
$$
P_7=(a,q,0)\quad(01\cap5{\,}12),\qquad
P_{10}=(a,aq+1,b)\quad(3{\,}5\cap1{\,}11),
$$
$$
P_8=(a,aq+1,a)\quad(13\cap2{\,}10).
$$
The collinearity of $7,8,11$ implies $ad=b$ with $d=1+b-b^2$.
For example their determinant is $a(1-a-a/b+ab)$, giving the
claim by $ab\ne0$. Hence $d\ne0$. Put $A=b^2$ and $Q=(b-1)d$.
Rescale the points to
$$
P_7=(A,Q,0),\qquad P_8=(b,b-1+d,b),\qquad P_{12}=(b,d,d).
$$
Now $02\cap37$ gives $P_4=(A-Q,0,-Q)$, and $14\cap27$ gives
$P_9=(A(A-Q),Q(A-Q),-AQ)$. Here $A,Q$ are nonzero. The unused
incidence gives $0=[8,9,12]=b(b-1)d$, impossible.

## Model U omitting 3

Use the frame $0,1,2,6$. On $16$ and $2{\,}12$ write
$$
P_{12}=(1,a,1),\qquad P_{11}=(1,a,b).
$$
These normalizations use $P_{12}\ne P_1$ and $P_{11}\ne P_2$.
Again $P_5=(0,a,b)$, so $ab\ne0$, and $a\ne1$ since $P_{12}\ne P_6$.
Put $q=a(1-1/b)$ and $z=b(1-1/a)$. Successive intersections give
$$
P_7=(1,q,0)\quad(01\cap5{\,}12),\qquad
P_9=(1,q,z)\quad(27\cap56),\qquad
P_4=(1,0,z)\quad(02\cap19).
$$
The line through $4,6,11$ requires $bd=a^2$ for $d=a^2-a+1$,
so $d\ne0$. Finally $67\cap1{\,}11$ gives
$P_{10}=(1,b+(1-b)q,b)$. Substitution gives
$$
0=d^2[0,9,10]=-(a-1)^2,
$$
another contradiction. This chart also omits site 8.

Thus no deleted STS(13) is realizable. For thirteen sites, pair
counting bounds the number of triples by 26. At 26 remove any
site to get twenty triples on twelve points. At 25 some site has
degree at most five, so deleting it leaves at least twenty triples.
Both alternatives are excluded.

## Reproduction

    python3 -B scripts/probes/probe_plane_twelve.py
    python3 -BO scripts/probes/probe_plane_twelve.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PlaneTwelveCharts.lean

The standard-library verifier checks the complete classifications,
the deletion covers and the displayed post-substitution determinants.
Its integer polynomial tests use nineteen distinct inputs for
determinants of degree at most eighteen. The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/PlaneTwelveCharts.lean)
checks the parameter relations and terminal contradictions symbolically
in an arbitrary field. In the final chart the last two point rows are
also scaled by $a$, so its determinant is $-a^2(a-1)^2$. The coordinate
construction and its connection to the finite classification are written.
