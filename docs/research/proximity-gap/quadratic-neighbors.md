# Counting double intersections after shortening at one site

On an order-sixteen multiplicative coset in characteristic zero or
$p>2^{124}$, at every positive interleaving width, the maximum list of
cubics at six joint agreements satisfies
$$
                         21\le L(6)\le53.
$$
The [construction and real incidence argument](six-cubic-agreements.md)
give the lower bound and an upper bound of 80 for $p>2^{66}$. The
stronger upper bound here uses a computer-assisted argument with the
[five-set rank lemma](five-cubic-agreements.md#transferring-the-entire-pattern-of-agreements).
We can work over the reference prime $P=2^{128}-159$. As in the
[seven-agreement proof](seven-cubic-agreements.md), pack the symbols
into an extension and transfer the whole pattern before shortening.

## What a large list would force

Fix one site $w$ and keep all listed cubics hitting it. Subtract the
received value there from every message and divide by $X-w$ to give
distinct quadratics. Apply the same operations to the other fifteen
received values. Each quadratic agrees at least five times. A change
of variable identifies these sites with $z^i$, $1\le i\le15$, for a
primitive sixteenth root $z$.

**Local claim.** Choose five hits for each quadratic. If one of these
five-sets meets at least eleven others in two sites, the entire
quadratic list has size at most thirteen.

Suppose there are 21 quadratics, passing to a sublist if necessary.
Their chosen sets (blocks) use each site pair twice on average, since
$21\binom52=210=2\binom{15}2$. If $d_A$ counts uses of a pair $A$,
the number of block pairs meeting twice is
$$
              N_2=\sum_A\binom{d_A}2\ge105.
$$
Indeed two distinct quadratics cannot agree three times. The local
claim gives the reverse bound $N_2\le21\cdot10/2=105$. Equality
forces $d_A=2$ for every pair by strict convexity. Below we prove the
local claim, then exclude this $2$-$(15,5,2)$ design separately.
This gives at most twenty cubic hits per original site, whence
$6L(6)\le16\cdot20=320$.

## Why ratios and triangles?

Subtract the quadratic attached to $T$ from the received vector and
all other quadratics. Write $y$ for the residual vector on the ten
sites $E$ outside $T$. A neighbor meeting $T$ twice is
$$
                 cL_A(X),\qquad L_A(X)=\prod_{a\in A}(X-a),
                 \quad A\in\binom T2,\quad c\ne0 .
$$
Its other three selected hits have identical nonzero ratios
$y(x)/L_A(x)=c$. Conversely any such group of three supplies a word.
A group of four or more still supplies only one word.

One way to proceed would be to count possible ratios separately
on each pair of external sites. This loses the fact that the same
$y(x)$ must work for every pair at $x$. We retain that constraint,
but only on a small set of sites at a time. The point of the next
argument is to show that a violating assignment must be obtainable
by adding one site at a time, each time with a **specified** value.

Suppose there are $n=11$ such neighbors. Choose one triangle of
three hits for each. On the ten external vertices take the multigraph
formed by the three edges of each chosen triangle. It has $3n$ edges
with multiplicities and all degrees are even. Each pair of vertices
has multiplicity at most two. Two words sharing the pair must use
disjoint two-sets $A$ in $T$, since otherwise they agree three
times. Only two disjoint pairs fit in $T$.

For a set $S$ of vertices let $e(S)$ count induced edges, with
multiplicity, and $a(S)$ count chosen triangles wholly in $S$.
A triangle not wholly in $S$ contributes at most one edge, so
$$
                     e(S)\le n+2a(S).                  \tag{1}
$$
Group the nonzero ratios on $S$ by $(A,c)$. Define $H(S)$ by adding
zero for groups of size one, one for size two, and three for size
at least three. Let $Q(S)$ count groups of size at least three.
Different chosen triangles use different groups, so
$$
                     e(S)\le H(S),\qquad a(S)\le Q(S). \tag{2}
$$
Only nonisolated vertices need be considered. They have nonzero
symbols.

## A connected deletion order

Use the first row of thresholds $b_s$. We retain the earlier $n=12$
census as a separate control.

| $s$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $n=11$ | 1 | 3 | 6 | 9 | 13 | 17 | 22 | 27 | 33 |
| $n=12$ | 1 | 3 | 6 | 9 | 13 | 18 | 24 | 30 | 36 |

We show that a connected induced graph on $s$ vertices with at least
$b_s$ edges can be reduced to a connected induced graph on $s-1$
vertices with at least $b_{s-1}$ edges. At sizes nine and ten we may use the
structure of the original graph. This proof and the census proceed in
order of increasing $s$, so we can use the restrictions already
verified at smaller sizes.

If there is no cut vertex, remove a vertex of minimum degree.
At size ten some degree is at most six by parity. For $3\le s\le9$
the function $e-\lfloor2e/s\rfloor$ is nondecreasing and at
$e=b_s$ is at least $b_{s-1}$, with one exception. For $n=11$,
$s=9$ and $e=27$, a minimum degree of six would make the graph
6-regular. Here the nine vertices lie in a connected ten-vertex
graph with 33 edges, since a component of size nine would contain
all 33 edges. The missing vertex had degree six. Parity forces all
its incident edges to be doubled. Thus its three triangles use the
three pairs of its three neighbors. Any two triangles share two
external sites, forcing their root pairs in $T$ to be disjoint.
Three pairwise disjoint pairs cannot fit in $T$. Hence a vertex of
degree at most five exists. For $e\ge28$ the usual estimate suffices.

If there is a cut vertex, choose a smallest component $U$ obtained
by removing any cut vertex $v$. Write $t=|U|\le\lfloor(s-1)/2\rfloor$.
Every vertex of $U$ can be deleted without disconnecting the graph.
Otherwise deleting that vertex would produce a smaller component
away from $v$. All its neighbors are in $U\cup\{v\}$, so its degree
is at most $2t$.

* For $s=3,4$ this suffices. The census through size four therefore
  applies to every connected four-set with six or more induced edges.
  It gives $H\le10$ there. A disconnected four-set has at most six
  edges by the multiplicity bound. Thus **every** four-set has at
  most ten edges. Summing over the five four-subsets of a five-set
  bounds its edges by $\lfloor50/3\rfloor=16$.
* For $s=5$ a vertex of degree at most three suffices. If $t=2$,
  the cut splits the graph into two pairs after deleting $v$.
  Every vertex in the two pairs is deletable. If all four have
  degree four, each pair and $v$ form a doubled triangle, so twelve
  edges were present and deleting any of the four still suffices.
* For $s=6$ or $t\le2$ at larger sizes, $2t$ suffices. If $t=3$,
  some degree in $U$ is at most five, since three degrees of six
  would force twelve edges on four vertices. This suffices except
  at $s=7$, $n=11$. Here both triples separated by $v$ consist of
  deletable vertices by minimality of $t$. If all have degree at
  least five, each side including $v$ has at least $15-6=9$ edges,
  subtracting at most six internal edges counted twice. Deleting a
  degree-five vertex leaves at least thirteen edges.
* If $t=4$, then $s=9$ or $10$. The degrees over $U$ sum to
  $e(U)+e(U\cup\{v\})\le10+16=26$, so some degree is at most six.
  At $s=9$, $n=11$, both four-vertex components consist of deletable
  vertices. If all have degree at least six, each side including
  $v$ has at least $24-10=14$ edges. This leaves at least 22 edges
  after deleting a degree-six vertex.

## Finite search

The [verifier](../../../scripts/probes/sixteen_cubics/quadratic.cpp)
uses the following rule. Represent every covered site by its nonzero
symbol and every unassigned site by zero. Rescale each partial vector
so its first covered symbol is one. This does not change any equality
of ratios. Run through all five-sets $T$ up to multiplication of
exponents by an odd residue modulo sixteen, which fixes the shortened
site. Choose the relabeling on the original pattern before transferring
to the reference field and shortening. This uses no automorphism of
the prime field. There are 410 representatives.

Start each connected pair $i<j$ with symbols $1,L_A(x_j)/L_A(x_i)$
for every $A$. At the next site $x$, try all predictions $cL_A(x)$
from existing groups, including singletons and groups already at
three or more. Retain a vector on $s$ sites precisely when
$$
                   H\ge b_s,\qquad n+2Q\ge b_s .
$$
Deduplicate after rescaling, using the full field elements. These
tests are necessary by (1) and (2). Reversing the connected deletion
order proves completeness, since each new site has an edge to an
earlier site and the actual ratio on this edge is among the trials.

Even if the full graph is disconnected, some component must pass one
of the following tests. Each selected triangle lies in one component,
and no two have the same three vertices by quadratic interpolation.

* A component of size eight or nine must carry all $n$ triangles.
* A component of size seven must carry at least $n-1$ since only
  one triangle can fit on the other three vertices.
* A largest component of size six must carry at least $n-3$ since
  the other four vertices have at most ten edges.
* If all components have size at most five, each carries at most
  its number of vertices in triangles, by the four- and five-set
  edge bounds. This gives at most ten in total.

In the first three alternatives the component has at least $b_s$
edges, so the same search must find it. A connected graph on all
ten vertices needs $n$ groups at the last step.

## The exceptional assignments

The two maxima are computed separately. The first two count columns
give normalized assignments for the two thresholds. Both runs give
the same maxima.

| Sites | $n=11$ | $n=12$ | Largest $H$ | Largest $Q$ |
|---:|---:|---:|---:|---:|
| 2 | 181293 | 181293 | 2 | 0 |
| 3 | 1042310 | 1042310 | 6 | 1 |
| 4 | 1409280 | 1409280 | 10 | 2 |
| 5 | 5565787 | 5565787 | 16 | 4 |
| 6 | 5331795 | 5331795 | 20 | 5 |
| 7 | 6238058 | 1411553 | 25 | 6 |
| 8 | 208918 | 27202 | 29 | 8 |
| 9 | 19111 | 119 | 34 | 10 |
| 10 | 9 | 1 | 36 | 12 |

The rows for six through nine exclude all disconnected cases.
At ten sites restore zero at $T$ and interpolate at every triple
of the fifteen sites. Keep distinct full agreement masks of size
at least five. These count the words exactly by interpolation.
For $n=11$ the mask $\sum_{z^i\in T}2^i$ is 5204 for five vectors,
5396 for three and 9316 for one. Eight lists have size twelve.
The remaining vector, on mask 5396, gives thirteen words and also
survives the twelve-neighbor control. This proves the local claim.

## Excluding the design

Every site occurs in $2\cdot14/4=7$ blocks. If $N_j$ counts pairs
of blocks meeting in $j$ sites, then
$N_1+2N_2=15\binom72=315$. Since $N_2=105$, every two blocks meet.

Join two blocks when they meet twice. For the resulting 10-regular
adjacency matrix $D$ and block-by-site incidence matrix $B$ we have
$$
 B^\top B=5I+2J,\qquad BB^\top=4I+J+D,\qquad D^2=4I-3D+6J,
$$
where $J$ denotes an all-ones matrix. The last identity follows by
expanding $(BB^\top)^2=B(B^\top B)B^\top$. Thus adjacent blocks have
three common neighbors, giving $105\cdot3/3=105$ graph triangles.

Among the seven blocks through a fixed site, each block has four
neighbors, one for each other site on it. The complement on those
blocks is a 7-cycle or the union of a 3-cycle and a 4-cycle. These
have respectively seven and six independent triples. Hence at least
$15\cdot6=90$ graph triangles share a site, with no double counting
since only two blocks contain any pair. At most fifteen have no
common site. By averaging, some block $T$ belongs to at most
$\lfloor3\cdot15/21\rfloor=2$ of these.

### A second graph on root pairs

Each of the ten pairs $A\subset T$ determines a unique other block,
with polynomial $c_A L_A$ after subtraction and three selected external
hits. Each external site belongs to exactly three of these ten blocks.
Indeed all seven blocks through it meet $T$ and together use ten pairs
between that site and $T$.

Join root pairs once per shared selected external hit. This multigraph
is 6-regular. Disjoint pairs must be adjacent because all blocks meet.
Edge multiplicity is at most two. A doubled edge requires disjoint
pairs and gives a triangle without a common site through $T$ in the
first graph. There are at most two doubled edges.

Start with any pair and one of its three disjoint pairs joined by a
single edge. Given $k$ vertices inducing $e$ edges, choose a next
vertex with the most edges back. There are $6k-2e$ crossing edges.
The next vertex adds at least $\lceil(6k-2e)/(10-k)\rceil$ edges.
Adding this expression to $e$ is nondecreasing in $e$ through $k=8$,
giving the thresholds below. Nine vertices always induce 24 edges.

The next vertex adds at least two edges at every step. At $k=2$
there are ten crossings. For $k=3,4,5$ use $e\le\binom{k}2+2$ to get
at least $8,8,6$ crossings respectively, more than the remaining
vertices. For $k\ge6$ apply the same edge bound to the complement
of the selected set, using degree six directly for a singleton.

### Searching the scales

Normalize the first scale to one. Try all three disjoint choices
for the second pair and all ten locations of their common hit.
For every subsequent pair $B$, each earlier $A$ and external $x$
predict $c_B=c_A L_A(x)/L_B(x)$. Require at least two predictions
for the scale and one from each earlier pair disjoint from $B$.
Their total number bounds the added edges from above.

At each external site $x$, let $m_x$ be the largest multiplicity of
any value $c_A L_A(x)$ among assigned pairs. At most three assigned
pairs can select $x$, all with the same value. Thus
$\sum_x\binom{\min(m_x,3)}2$ bounds the induced edges from above.
Use this score to test the thresholds, counting just one selected
edge for the initial pair. The verifier also prunes if the previous
bound plus the prediction count falls short of the next threshold.

| Pairs assigned | Required edges | Search paths |
|---:|---:|---:|
| 2 | 1 | 12300 |
| 3 | 3 | 142457 |
| 4 | 5 | 1507380 |
| 5 | 8 | 5833667 |
| 6 | 11 | 11826213 |
| 7 | 15 | 3998981 |
| 8 | 19 | 604494 |
| 9 | 24 | 0 |
| 10 | 30 | 0 |

These counts include repeated orders across all 410 representatives.
No path reaches nine pairs, excluding the design and proving the
upper bound of 53.

## Reproduction

From the repository root run

```sh
cd scripts/probes/sixteen_cubics
python3 -B heights.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror quadratic.cpp -o /tmp/quadratic
/tmp/quadratic
/tmp/quadratic --design
/tmp/quadratic --twelve
```

The verifier checks all field equalities using the same arithmetic
as the five- and seven-agreement proofs. The upper bound is computer
assisted and has not been formalized in Lean.
