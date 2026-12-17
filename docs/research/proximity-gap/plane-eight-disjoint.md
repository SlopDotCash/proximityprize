# Disjoint owners at deficit eight

Assume the hypotheses of [the site identity](plane-exact-sites.md)
and the [eleven-site](plane-eleven-exclusion.md) and
[twelve- and thirteen-site](plane-twelve-exclusion.md) exclusions.
If the owners are pairwise site-disjoint, the number $M$ of spanned
planes on four or more of the 32 sites is **at most 1367**.
This covers the case of no owners. To obtain the unrestricted bound
one must also handle intersecting owners.

Suppose $D=1376-M\le8$. The [long-line argument](plane-external-components.md)
excludes lines of length four or more. The only remaining owners
are $(7,6)$ and $(9,10)$, counted by $u,v$. Here the two entries
are the site and triple counts. The ordinary types are as before.
All types other than owners and ordinary types are exceptional.

## Initial sieve

For $C=7u+9v$ and total exceptional size $X$, assign each of the
$3u+6v$ demands to one odd partner. If $t$ are assigned to exceptions
and $z$ sites are on neither owners nor exceptions, the
[external component account](plane-external-components.md) gives
$$
z\ge\max(0,32-C-X+2t),\qquad
D\ge \frac{3u+9v+z-t}4+\sum_E b_E.
$$
Each exception costs at least $11/5$, so there are at most three.
The [checker](../../../scripts/probes/probe_plane_eight_disjoint.py)
replays the local profile and degree sieve with limit eight,
including the earlier exact $(8,7)$ prices. It allows every $t$
between zero and the smaller of $3u+6v$ and $u+v$ times the number
of odd exceptions. The surviving numbers of tuples for zero, one,
two and three exceptions are $13,77,57,0$.

## Two exceptions

Let $E,F$ be the exceptions. For each surviving type $(x,a)$ and
degree list, enumerate multisets of $a$ local line shapes.
A shape $r$ is the sorted triple of local degrees along a triple
line. A site of degree $d$ contributes $d$ copies of $d$ to these
shapes, and every pair of degrees must occur within shapes at most
as many times as there are site pairs with those degrees. These
tests leave the following numbers of multisets, allowing unrealizable
ones.

| Type | Multisets |
|---|---:|
| $(6,2)$ | 2 |
| $(6,3)$ | 1 |
| $(7,5)$ | 2 |
| $(8,7)$ | 3 |
| $(9,9)$ | 8 |

Use $c(r)=\sum_i r_i-3$ and the exact price
$b_E=S_E-\sum_r p(c(r))$ with multiplicities. Select the $j$
triples in $E$ shared with owners. They are pairwise site-disjoint,
so their shapes consume no more than the available sites by degree,
and a selected triple must have $j\le a-c(r)$. At most $u+v$
triples are selected. If $E$ serves $h$ demands then
$$
h\le (x\bmod2)\min\left(u+v-j,\left\lfloor\frac{x-3j}2\right\rfloor,
\left\lfloor\frac{|\{i:2r_{E,i}<x-1\}|}2\right\rfloor\right).
$$
Indeed a demand uses a two-site line also in $E$, so both endpoints
have an unused pair there.

Apply the [line recurrence](plane-external-components.md) to each shape, starting at
$p(c(r))$. Unselected lines allow only ordinary and Pasch increments,
and selected lines can also have one seven-owner increment.
When $v>0$ allow a selected line to pay zero. The only other
possible active plane is $F$. Let $e$ be one if $E,F$ share a
triple, zero otherwise. For $e=1$ drop the **largest** of the line
lower bounds in each exception. This is safe even if the common line
has zero surplus and avoids counting any surplus twice. Denote the
resulting plane and line bound by $P_E$, and similarly $P_F$.

If $k$ is the analogous number of selected lines in $F$, put
$m=3j+2h$ and $n=3k+2(t-h)$. These are lower bounds on the
owner sites in $E,F$. In counting their union with all owners,
add $E$ first, then $F$, or use the reverse order. Either way the
second exception loses at least $3e$ sites, giving
$$
z\ge\max(0,32-C-X+\max(m+n,m+3e,n+3e)).
$$
Over all choices in the 57 tuples the minimum of
$P_E+P_F+(3u+9v+z-t)/4$ is $49/6>8$.

## One exception

Switch to the [exact site account](plane-exact-sites.md). Its
baseline with owner demand reserves is $8-u$. Write
$g(d)=(d-3)(3d-8)/6$. For the unique exception $E$ let
$$
s=u-(S_E-E_E),
$$
where $E_E$ counts intersecting pairs of triple lines in $E$.
Thus $s$ is available for owner increments, outside site terms and
ordinary joins, with a $1/4$ credit for each demand served by $E$.
As in the previous proof, the checker tries all submultisets of
zero to three exceptional degrees at each owner. Three must be
an allowed line shape. For $(8,7)$ of degrees 12333333 the line
of the degree-one site must be 133, by deleting that site. Give
the parity credit on every two-site intersection when $E$ is odd.
Unassigned sites of $E$ must fit outside the owners and pay at
least $g(\max(3,r_{E,i}))$ each.

Use the previous owner increments, including [inequality (3)](plane-exact-sites.md#one-exception-and-a-shared-triple)
for a common triple. One strengthening is useful. If a nine-owner
shares no triple with $E$ but has at least one crossing, it pays
strictly more than three before parity credit. With $f$ crossings
and $p$ ordinary joins its increment is at least $2f/3+p$.
By the graph argument for a minimum-degree-three owner,
$p=0,1,2$ imply $f\ge10,7,3$ respectively, and $p\ge3$ is immediate.

### When the exception touches an owner

These are all surviving possibilities, up to contacts involving only
degree-zero sites. The last column is the room after the preceding
lower bounds. Every owner has size seven.

| $u$ | $E$ | Positive degrees at contacts | $s$ | Room |
|---:|---|---|---:|---:|
| 3 | $(8,7)$ | 1 | 2 | $1/3$ |
| 4 | $(6,0)$ | none | 0 | 0 |
| 4 | $(6,2)$ | 112 | 0 | $1/6$ |
| 4 | $(6,3)$ | 122 | $3/2$ | $3/4$ |
| 4 | $(7,5)$ | 223 | $5/2$ | 0 |

In the first row the sole contact forces exactly one lone low
crossing of cost $5/3$. All eleven outside sites have degree three
except possibly one degree two. The seven outside sites in $E$
already have local degrees 2333333. At most one further triple
can meet them, using at most two of the four sites off $E$.
At most one triple is wholly among those four. This allows at most
five incidences there, short of the required eleven. In the second
row all four outside sites must have degree three, with no crossing,
which is impossible.

In each remaining row a single owner shares a triple with $E$,
and the room is too small for any other owner to be disturbed.
In the $(6,2)$ row, any contacts elsewhere at sites of local degree
zero still give no extra crossing allowance.
Every crossing therefore uses a pair of the four outside sites.
Use $H,L$ for the high and low crossings at the shared owner,
$H_*,L_*$ for the respective counts in $E$, and $P_H,P_L$ for the
ordinary joins. For a permutation $(a,b,c)$ of the contact degrees
with $c$ at the low site, $H_*=a+b-2$, $L_*=c-1$. The inequalities
from the shared-triple argument are
$$
4L\le 3H-H_*+2P_L+2L_*,\qquad
2(H-H_*)\ge2H_*-P_H.
$$
If $t$ triples lie wholly outside, then
$H+L+3t\le6$ and the four outside degrees sum to $2(H+L)+3t$.
Each is at most three since every incident triple consumes a
different outside neighbor. Try all counts with $H\ge H_*$,
$L\ge L_*$, $0\le P_H\le3H-H_*$ and $0\le P_L\le2L-L_*$.
For every allowed choice and outside degree list the sum
$$
\frac{2H-L}3+P_H+P_L+
\sum_{r\in(a,b,c)}\binom{r-1}2+\sum_{\rm outside} g(d_i)
$$
exceeds $s$. This finite check uses only the forced quadratic
increments on the common line.

### When the exception is disjoint from the owners

Fifteen choices of exception, local degrees and exterior size survive.
After reserving the minimum site terms in $E$ at most two units
remain. There can be no crossing. Indeed only one lone low edge
$K$ could fit at cost $5/3$. At least one of its two exterior
endpoints lies off $E$ since otherwise $K$ lies in $E$. This
endpoint needs degree at least two. Joining another triple there
to $K$ cannot give a Pasch, which would force a second crossing
through the owner site of $K$. The ordinary join costs an additional
one since it cannot pay any owner demand.

Let $r_i$ be the degrees in $E$, and put $m_i=d_i-r_i$. For every
line $J$ of $E$ a Pasch join off $E$ adds one at all three sites
of $J$, whereas an ordinary join adds one at just one. Such a join
can contain only one line of $E$. Consequently the number of
ordinary joins charged in addition to the site terms is at least
$$
\sum_{J\subset E}\left(\sum_{i\in J}m_i-3\min_{i\in J}m_i\right)
=\sum_{k\ge1}\left(\sum_{i\in T_k}r_i-3a(T_k)\right),
\qquad T_k=\{i:m_i\ge k\},
$$
where $a(T)$ counts triple lines wholly in $T$. To evaluate a lower
bound using only degrees, use
$$
a(T)\le\min\left(
\left\lfloor\frac{\sum_T r_i}3\right\rfloor,
\left\lfloor\frac{\binom{|T|}2}3\right\rfloor,
a-\max_{i\notin T}r_i,\,
a-\left\lceil\frac{\sum_{i\notin T}r_i}3\right\rceil
\right)
$$
with empty maximum zero. The first two terms count incidences
and pairs inside $T$, and the last two bound lines meeting its
complement.

Write $y=32-C-x$ for the sites off both $E$ and the owners.
Exactly $q=\sum_i m_i$ triples use one site in $E$ and two among
these $y$. If $t$ triples lie among the $y$, their degrees satisfy
$$
\sum_{\rm off}d_i=2q+3t,\qquad q+3t\le\binom y2.
$$
In all fifteen rows $s\le5$ so the degrees on $E$ are at most six.
The remaining two-unit bound off $E$ permits only degrees one to
four there. Enumerate these degrees, sorting within each group of
equal local degree. No choice meets both the pair conditions and
the bound $s$ on the total site and ordinary join charges.

## No exception

Now the exact room is $u$. For $u\le2$ the earlier two-unit
component theorem applies. Outside sites must be a disjoint union
of ten-site components and possibly one six-site component if
$u=2$. This leaves only owner sizes $7,7,9,9$ with no exterior sites.

For $u=4$ there are four outside sites. At most two crossings can
occur by the component prices. With one crossing the outside sites
must supply at least seven incidences since $g(0)=4$ and $g(1)=5/3$.
With two crossings they must supply at least eight. In either case
the crossings and at most one wholly exterior triple fall short.
With no crossing, the four degrees are at most one, also impossible.

For $u=3$ the outside count is two or eleven. A disturbed nine-owner
would cost more than three. Only a single low crossing could fit
at a seven-owner. Both exterior endpoints then need degree at least
two, and each forces another ordinary join as above. These joins
are distinct since a $(5,2)$ join meets $K$ at only one center.
The cost is at least $5/3+2>3$. Thus there is no crossing. Two
outside sites would both be uncovered, so eleven remain.

### Eleven outside sites with three units

Write $p$ for the number of ordinary joins among exterior triples.
Each costs one and $\sum_{\rm outside}g(d_i)\le3-p$.

* For $p=0$ each connected component has uniform degree as in the
  [component proof](plane-external-components.md). Degrees zero,
  one and at least four exceed three units on a whole component.
  The remaining component sizes six and ten cannot sum to eleven.
* For $p=1$ the same proof gives four degree-one sites, too costly.
* For $p=3$ every degree is three. Every triple has six interactions
  and therefore a multiple of three ordinary joins. Only two triples
  could be involved in the three joins, which is impossible.
* For $p=2$ the degrees lie between two and four. All threes are
  excluded by the preceding divisibility. The degree sum is divisible
  by three and the site terms cost at most one, so the counts of
  degree-two and degree-four sites are $(3,0)$ or $(1,1)$.
  At a degree-two site the two incident triples must join in a
  Pasch. Otherwise either triple has no Pasch join and needs at
  least three ordinary joins. In this Pasch let $r$ be the number
  of degree-two sites and $m$ the number of lines through at least
  one of them. Each of these $m$ lines has no further Pasch join.
  Its sites of degree at least three force ordinary joins, one per
  such incidence. These are distinct since two Pasch lines cannot
  join in any other plane. For $r=1,2,3$ we have $m\ge2,3,3$
  respectively, so $3m-2r\ge3$ ordinary joins are required.

### The four owners of sizes 7, 7, 9, 9

There are no crossings, hence no $(5,2)$ or Pasch planes outside
the owners. The six degree-four sites of the nine-owners are called
saturated. A three-site plane is either a demand pair plus an anchor
in another owner, or a transversal using three owners. Write $T$
for the number of transversals and $f,h$ for the numbers of
$(5,0),(5,1)$ planes. The exact site account gives
$$
N_3+6f+7h\le26.
$$
If the five-site planes pay $r$ of the eighteen demands, then
$r\le2f+h$ and $T\le8-6f-7h+r$. In particular $f+h\le2$.

At each saturated site $i$ on no five-site plane, the projection
on the 23 sites outside its owner gives an even graph of ordinary
pairs of size $1\bmod3$, as in the
[earlier argument](plane-external-components.md). Within the other
owners the only available edges are unused pairs, forming triangles
or six-cycles. An even subgraph contained in these cycles has size
divisible by three. Exactly one cross-owner edge is impossible by
parity across the owner cuts. Thus at least two transversal edges
are needed at each unaffected saturated site, and each transversal
can use at most two saturated sites.

A $(5,0)$ plane affects at most two saturated sites, one per
nine-owner. A $(5,1)$ affects at most four, three on the triple
and at most one from the other nine-owner if that triple uses a
saturated site. Every demand served uses two nonsaturated sites.
Hence
$$
T\ge6-\min(2f+4h,5(f+h)-2r).
$$
For $1\le f+h\le2$ this exceeds the upper bound for all allowed $r$.

Finally suppose $f=h=0$. Write $r$ now for the excess number of
demand-pair planes over eighteen, so $T\le8-r$. At each saturated
site charge one for a transversal with no other saturated site
and half for a transversal containing another saturated site.
The total charged is at most $T$. For a pair of saturated sites
in distinct owners the number of their common transversals is even
by parity in the pencil of that pair. In fact the only odd planes
through the pair are transversals, since neither site can be an
endpoint of an unused pair in its own owner.

Each saturated site is therefore charged at least two unless it
has precisely two transversals, both with the same other saturated
site $j$. At such a site $i$ the projected cross edges have the
form $w_1j,jw_2$ with distinct $w_1,w_2$ on seven-owners.
After deleting those edges the internal graphs have odd vertices
exactly $w_1,w_2$. They must lie in the same seven-owner triangle.
There is a path of length one or two between them in this triangle,
and all other edges form entire cycles of length three or six.
The original size $1\bmod3$ forces path length two. Thus at least
two seven-owner demand planes use $i$ as anchor. These planes
are distinct for different such $i$. At most $6+r$ seven-owner
demand planes are available. This gives
$$
T\ge12-\left\lfloor(6+r)/2\right\rfloor>8-r,
$$
the final contradiction.

## Replay

    python3 -B scripts/probes/probe_plane_eight_disjoint.py
    python3 -BO scripts/probes/probe_plane_eight_disjoint.py

The checker verifies the finite inventories, recurrences and numerical
bounds. The geometric and counting implications are written arguments.
