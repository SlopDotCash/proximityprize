# Exact site charges for disjoint large planes

Under the [local assumptions and terminology](plane-external-components.md),
if the large planes are pairwise site-disjoint then the number $M$ of
spanned planes on at least four sites is **at most 1368**. This
statement includes the absence of large planes. Together with the
[overlap proof](plane-seven-overlaps.md) it gives the unrestricted bound
under the same local assumptions.

Suppose $D=1376-M\le7$. The [longest-line extension](plane-external-components.md)
excludes a line of size at least four. Write $a$ for the triple count
in a plane of size $x$, $E_\pi$ for the number of pairs of its
triples meeting at a site, and $d_i$ for the global triple degree at
site $i$. As before, the large planes, called owners, are of types
$(7,6),(9,10),(11,16),(13,26)$, with counts $u,v,y,w$. Use the
previous ordinary types $(3,0),(4,0),(4,1),(5,0),(5,1),(5,2),(6,4)$.
All remaining types are exceptional.

## A second exact count

For $x\ge4$ the old plane account before charging line prices is
$$
S_\pi=\frac{\binom{x}{3}-4+a(x-4)}4.
$$
For $x=3$ it is $1/4$. Let $N_3$ count the three-site planes and put
$$
g(d)=\frac{(d-3)(3d-8)}6.
$$
Then
$$
D=8+\sum_i g(d_i)+\frac{N_3}{4}
   +\sum_{\pi:\,x\ge5}(S_\pi-E_\pi).                 \tag{1}
$$
Indeed the old sum before the line-price split gives
$D=136-7L+\sum_\pi S_\pi$ for $L$ triple lines. Substitute
$3L=\sum_i d_i$ and $\sum_\pi E_\pi=\sum_i\binom{d_i}{2}$.
In (1) $g(d)$ is nonnegative at every integer degree. A Pasch
contributes zero, an ordinary $(5,2)$ join contributes one, and
$(5,0),(5,1)$ contribute $3/2,7/4$ respectively.

Use the local degrees $r_i$ in an owner $A$ as the baseline there.
Writing $m_i=d_i-r_i$, the change in the site term is exactly
$$
g(d_i)-g(r_i)=m_i(r_i-7/3)+\binom{m_i}{2}.             \tag{2}
$$
For each two-site owner line reserve $1/4$ from the odd partner
charge. If an exception serves a demand, deduct $1/4$ from that
exception's contribution instead. Each other odd partner can pay
its demands, since it serves at most one per owner, they are disjoint
pairs, and its contribution is at least $1/4$ or one according as
it has size three or five.

An owner, its baseline sites, and its parity reserve thus contribute
$$
S_A-E_A+\sum_{i\in A}g(r_i)+\frac{\binom{x}{2}-3a}{4}
=S_A+4x-7a+\frac{\binom{x}{2}-3a}{4}.
$$
The four values in increasing order of size are $-1,0,2,-1$.
Including the constant eight gives the baseline
$$
B=8-u+2y-w.
$$

Assign to $A$ its increments (2) and the full unit on each ordinary
join between an internal triple and a crossing triple. Such a join
cannot serve a parity demand. Its ordinary pairs join a noncentral
site of the internal triple to a site outside $A$. Only the internal
triple can be in an owner, so these charges are disjoint across owners.
Call their sum with (2) the increment $\delta_A$.

## The rough sieve and two exceptions

First run the previous disjoint plane sieve at seven units. Use the
improved $b_\pi\ge187/60$ for $(8,7)$ from the exact eight-site prices.
The [checker](../../../scripts/probes/probe_plane_exact_sites.py)
allows up to three exceptions or planes of size eleven or thirteen
in total, since each costs at least $43/20$ in the old account.
It gives 17 tuples without exceptions, 47 with one, 11 with two,
none with three. These counts include the number of demands served
by exceptions, allowing every integer in the original range.

For two exceptions all owners are seven-planes. Each exception has
type $(6,3)$ or $(7,5)$ and at most $7/20$ remains beyond the rough
charges. A $(7,5)$ of degrees 2222223 costs $7/10$ more than its
rough charge already. In the other cases the lines of an exception
intersect pairwise, so at most one can be shared with any of the
disjoint owners and at most one more with the other exception.
By the old line table, an unshared line on a $(6,3)$ costs at least
$61/120$. On the $(7,5)$ of degrees 1222233 at least three unshared
lines each cost at least $7/48$. Both exceed the allowance.

## One exception and a shared triple

Let $X$ be the unique exceptional plane. If a seven-owner $A$ shares
no triple with $X$, the [external graph theorem](plane-external-components.md)
applies unchanged. Each crossing triple gives a graph edge. From
(2) and the ordinary joins its components cost at least the following.

| Component | Increment at least |
|---|---:|
| All-low graph with $f$ edges | $5f/3$ |
| Single high edge | $11/3$ |
| Triangle | $6$ |
| Complete graph on four vertices | $6$ |

In particular any disturbance costs at least $5/3$. If $X$ shares
one site with $A$, the crossing triples in $X$ all have the same
color in the graph. If $X$ shares two, the colors are both low.
For either case a component pays at least $5/3$ per such edge since
the triangles and complete graphs use each color at most once, with
at most two low edges. Thus
$\delta_A\ge(5/3)\sum_{i\in A\cap X}r_{X,i}$ in these cases.

Suppose instead $A\cap X$ is a triple $J$. Let $H,L$ count all
crossing triples at the high and low sites of $A$, respectively.
Let $H_*,L_*$ count those contained in $X$, so their counts at
the three sites of $J$ are $r_{X,i}-1$. Write $P_H,P_L$ for the
numbers of ordinary joins at high and low sites. The other joins
away from $X$ are Pasch.

Each low crossing has two joins. Of these $2L$ joins exactly $L_*$
are in $X$. Each Pasch join of a low crossing forces two high
crossings, one at each high site of the internal triple. Each high
crossing has at most three joins to supply them, less one for each
of the $H_*$ exceptions. Therefore
$$
4L\le 3H-H_*+2P_L+2L_*.
$$
Each high crossing in $X$ has two further joins through the other
internal lines at its site. Every such Pasch supplies a crossing
at the other high site of that internal line, necessarily off $J$.
A fixed crossing there can supply at most two, one through each of
the two high sites of $J$. Indeed the crossing and the internal line
determine the Pasch, and that Pasch has just one crossing at the
chosen site of $J$. It follows that
$$
2(H-H_*)\ge 2H_*-P_H.
$$
Now use (2). Combining the preceding inequalities with weights
$1/12,5/24$ and retaining only the forced quadratic terms gives
$$
\delta_A=\frac{2H-L}{3}+P_H+P_L+\sum_{i\in A}\binom{m_i}{2}
\ \ge\ \frac{11H_*}{12}-\frac{L_*}{6}
 +\sum_{i\in J}\binom{r_{X,i}-1}{2}.                 \tag{3}
$$
This bound allows any number of further crossings.

For a larger owner, use (2) only, dropping its ordinary join charges.
Its minimum $r_i$ is three at sizes nine and eleven and six at size
thirteen. At a common site $m_i\ge r_{X,i}$, with a deduction of
one when the intersection is a triple. These substitutions give
lower bounds because (2) is increasing in both arguments for $r_i\ge3$.

## Exact enumeration with one exception

For each owner multiset and exception type in the 47 tuples, take
each permitted degree sequence of $X$ and start with $B+S_X-E_X$.
At each owner choose a submultiset of zero through three remaining
exceptional degrees. Three must be a candidate line shape. Two are
impossible for a thirteen-owner. Charge the increments above, using
the smallest right side of (3) over choices of the low site. For two
common sites and odd $X$, allow a deduction of $1/4$ whether or not
the demand is actually served. This accounts for every possible
exceptional partner. Remaining sites of $X$ must fit outside the
owners and pay at least $g(\max(3,r_{X,i}))$ each. All other sites
pay a nonnegative amount.

The checker minimizes over these choices separately according to
whether any owner meets $X$. This gives 76 degree and contact
alternatives. Only the following survive, each with three seven-owners
and **no contact**. The slack is measured from seven.

| $X$ | Degrees | Slack |
|---|---|---:|
| $(7,5)$ | 1222233 | $1/2$ |
| $(8,7)$ | 12333333 | $1$ |
| $(8,7)$ | 22233333 | $0$ |

No owner can have a crossing because $5/3$ exceeds the slack.
The eleven outside sites carry only outside triples. In each row
every ordinary join there costs one. In the first and third rows
all outside degrees must be three. Indeed at most one degree two
could occur, by $g(d)$, and then the sum of degrees is not divisible
by three. For the first row an exceptional line has local interaction
count $c=4$, while global count six must equal $4+3t$ for some
number $t$ of Pasch joins, impossible.

For the other rows, if an ordinary join occurs, only the middle
row is possible and all its outside degrees must be three. The
exceptional 133 line has $c=4$, which cannot reach six by adding
multiples of three and at most one unit. If there is no ordinary
join, the degree increments $d_i-r_{X,i}$ are constant along each
triple of $X$ since every further join is Pasch. The triple system
on $X$ is connected. A degree-three point alone connects seven of
the eight sites and the eighth is covered. In the bottom row
constant increments cannot produce constant degrees. In the middle
row the degree-one site needs a positive increment, making all six
degree-three sites cost at least $g(4)=2/3$ each. This exceeds one.

## No exception

For $s=7-B\le2$ use the preceding [two-unit component argument](plane-external-components.md).
The exact baseline differs from the earlier one only at an
eleven-owner. The only no-exception tuple with such an owner has
sizes $7,7,7,11$ and no outside sites. There use (2) directly.
Each crossing at an eleven-owner costs at least $2/3$ and every
disturbed seven-owner costs at least $5/3$, exceeding its zero slack.

When $s>2$ the only tuple is four seven-owners and four outside sites,
with $s=3$. By the component prices above, at most one lone low
edge can occur. Without a crossing, at most one triple lies among
the four outside sites, leaving an uncovered site costing four.
With a crossing there remains at most $4/3$, so each outside site
needs degree at least two. One crossing and one outside triple supply
at most five of the eight required incidences.

For $s\le2$ the outside components have ten sites each, with at most
one six-site component allowed when $s=2$. Together with the 17
tuples this leaves only the following three cases.

| Owners | Outside | Slack |
|---|---:|---:|
| $9,13$ | 10 | 0 |
| $7,7,9,9$ | 0 | 1 |
| $7,7,7,11$ | 0 | 0 |

At each degree-four site of a nine-owner the projection onto its
23 outside sites requires at least four ordinary three-site planes
as before, unless a five-site plane through it intervenes.
With owners $9,13$, at least twelve ordinary planes would be needed
but only six are available. With owners $7,7,9,9$ and no five-site
plane, at most 22 ordinary planes can occur. Eighteen serve demands
and each such plane contains at most one saturated site. An ordinary
plane beyond these eighteen can contain more than one saturated site.
The additional counting detail below accounts for this.

**Counting extra ordinary planes.** With owners $7,7,9,9$, if a
five-site plane is present, it has type $(5,0)$ and serves two
demands. Indeed $(5,1)$ costs $7/4$, and $(5,2)$ is impossible
with no crossings. Only sixteen ordinary demand partners remain.
The five-site plane uses four low sites, hence affects at most one
saturated site. The other five already need twenty ordinary partners.

In the absence of five-site planes, there are at most four extra
ordinary planes beyond the eighteen chosen for the demands. Each
contains at most one saturated site per nine-owner, since a pair
with a saturated site inside that owner already belongs to a triple.
Thus there are at most $18+2\cdot4=26$ incidences of ordinary planes
with saturated sites. Each of the six sites needs at least four, with
count congruent to one modulo three. Thus each has exactly four.

At each of those sites the projected graph of ordinary pairs is a
simple even graph of four edges, hence a four-cycle. Pairs internal
to one owner can occur only in its unused-pair graph. These graphs
are triangles on seven-owners, and a six-cycle or two triangles on
nine-owners. No four-cycle can lie in a single owner. It follows that
at least two edges of the cycle cross between owners. Each of these
corresponds to an extra ordinary plane, since a demand partner at
a saturated site uses an internal pair. We need at least twelve
extra saturated incidences, but there are at most eight.

**The eleven-owner.** In the last tuple exactly sixteen ordinary
planes occur. Each consists of a demand pair and an exterior anchor.
For a site $i$ in an owner of size $x$ with $r$ incident triples put
$h=x-1-2r$. Let $t_i$ count demands anchored there. Project from $i$,
discarding the $2r$ neighbors on triples through it. There are
$32-x$ outside sites and $h$ remaining owner sites. Remove the
$\binom h2$ internal pairs. The other pairs partition into triangles
from four-site planes and single pairs from ordinary planes. Indeed
any plane counted here that included a discarded neighbor would
have the full triple through $i$ and the neighbor. With two further
sites it would be a plane on at least five sites meeting the owner
and extending outside it. No such plane occurs. The ordinary count
at $i$ is $h+t_i$, giving
$$
t_i\equiv\binom{32-x}{2}+(31-x)h\pmod3.
$$
For $x=7$ this is zero. For $x=11$ it is $h/2$ modulo three with
$h\in\{0,2,4\}$. Thus the eleven-owner receives at least seven
demands, the sum of $h/2$ there. It receives at most nine from the
three seven-owners. The residue forces exactly seven, so every
eleven-site receiver has $t_i=h/2\le2$.

The seven-owners receive the other nine demands in multiples of
three. A seven-owner whose three demand edges have different
anchors at a common vertex must receive an anchor at that vertex.
Indeed take the cross pair joining the vertex to one of those two
anchors. Its pencil contains an even number of odd planes, all
ordinary here. The sole demand from the vertex to this anchor must
therefore be reciprocated. Thus a nonconstant assignment around
a demand triangle needs at least two receiving vertices, costing
at least six received demands. At most one seven-owner can be
nonconstant. A constant one cannot send all three demands to a site
of the eleven-owner, since that site receives at most two. Hence
the eleven-owner receives at most three, contradicting seven.

This finishes the disjoint branch at $D\le7$.

## Replay

    python3 -B scripts/probes/probe_plane_exact_sites.py
    python3 -BO scripts/probes/probe_plane_exact_sites.py

The site identity, incidence implications and geometry are written
proofs. The checker tests the profile census, the finite price and
intersection computations, and the numerical alternatives. It uses
the preceding plane probes and Python's standard library.
