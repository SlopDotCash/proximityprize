# Counting double intersections after shortening at one site

On an order-sixteen multiplicative coset in characteristic zero or
$p>2^{124}$, at every positive interleaving width, the maximum list of
cubics at six joint agreements satisfies
$$
                         21\le L(6)\le56.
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

**Local claim.** Choose five hits for each quadratic. Either every one of
these five-sets $T$ meets at most eleven other chosen sets in two sites,
or the entire quadratic list has size at most thirteen.

Grant this claim. If there are at least 22 quadratics, take 22 and count the uses of each
unordered pair of sites by their five-sets. There are 220 uses of 105
pairs. The sum of the binomial coefficients of order two of the use
counts is at least $95\binom22+10\binom32=125$, by balancing. Each
pair of words occurs at most once since different quadratics cannot
agree at three sites. The local claim bounds that sum by
$22\cdot11/2=121$, a contradiction. Thus there are at most 21 hits
at every original site among the listed cubics. Summing over the
sixteen sites gives $6L(6)\le16\cdot21=336$.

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

Suppose there are twelve such neighbors. Choose one triangle of
three hits for each. On the ten external vertices take the multigraph
formed by the three edges of each chosen triangle. It has 36 edges
with multiplicities and all degrees are even. Each pair of vertices
has multiplicity at most two. Two words sharing the pair must use
disjoint two-sets $A$ in $T$, since otherwise they agree three
times. Only two disjoint pairs fit in $T$.

For a set $S$ of vertices let $e(S)$ count induced edges, with
multiplicity, and $a(S)$ count chosen triangles wholly in $S$.
A triangle not wholly in $S$ contributes at most one edge, so
$$
                     e(S)\le12+2a(S).                  \tag{1}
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

Use the following thresholds $b_s$.

| $s$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $b_s$ | 1 | 3 | 6 | 9 | 13 | 18 | 24 | 30 | 36 |

We show that a connected induced graph on $s$ vertices with at least
$b_s$ edges can be reduced to a connected induced graph on $s-1$
vertices with at least $b_{s-1}$ edges. For $s=10$ we use that the
entire graph has even degrees. This proof and the census proceed in
order of increasing $s$, so we can use the restrictions already
verified at smaller sizes.

If there is no cut vertex, remove a vertex of minimum degree.
At size ten some degree is at most six by parity. For $3\le s\le9$
the function $e-\lfloor2e/s\rfloor$ is nondecreasing and at
$e=b_s$ is at least $b_{s-1}$.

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
* For $s=6,8$ the bound $2t$ suffices. For $s=7$ the only concern
  is $t=3$ with all three degrees six. This would force twelve
  induced edges on four vertices.
* For $s=9,10$ it suffices to remove a vertex of degree at most six.
  If $t=4$, the sum of degrees over $U$ is
  $e(U)+e(U\cup\{v\})\le10+16=26$. Some degree is at most six.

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
                   H\ge b_s,\qquad 12+2Q\ge b_s .
$$
Deduplicate after rescaling, using the full field elements. These
tests are necessary by (1) and (2). Reversing the connected deletion
order proves completeness, since each new site has an edge to an
earlier site and the actual ratio on this edge is among the trials.

Even if the full graph is disconnected, some component must pass one
of the following tests. Each selected triangle lies in one component,
and no two have the same three vertices by quadratic interpolation.

* A component of size eight or nine must carry all twelve triangles.
* A component of size seven must carry at least eleven since only
  one triangle can fit on the other three vertices.
* A largest component of size six must carry at least nine since
  the other four vertices have at most ten edges.
* If all components have size at most five, each carries at most
  its number of vertices in triangles, by the four- and five-set
  edge bounds. This gives at most ten in total.

In the first three alternatives the component has at least $b_s$
edges, so the same search must find it. A connected graph on all
ten vertices needs twelve groups at the last step.

## The exceptional twelve-neighbor list

The initial conjecture that at most eleven neighbors are possible
is false. Across the 410 choices of $T$, exactly one normalized
vector reaches the last step. It has twelve groups. Here are all
the level sizes with the two maxima computed separately.

| Sites | Partial assignments | Largest $H$ | Largest $Q$ |
|---:|---:|---:|---:|
| 2 | 181293 | 2 | 0 |
| 3 | 1042310 | 6 | 1 |
| 4 | 1409280 | 10 | 2 |
| 5 | 5565787 | 16 | 4 |
| 6 | 5331795 | 20 | 5 |
| 7 | 1411553 | 25 | 6 |
| 8 | 27202 | 29 | 8 |
| 9 | 119 | 34 | 10 |
| 10 | 1 | 36 | 12 |

The rows for six through nine exclude every disconnected case above.
In the last row the support mask $\sum_{z^i\in T}2^i$ is 5396.
All ten external symbols are now specified. Restore zero at $T$ and
interpolate the quadratic at each of the $\binom{15}3$ triples of
sites. Keep the full agreement sets of size at least five and remove
duplicates. Different quadratics cannot give the same such set, and
every listed quadratic is found. The resulting list has **thirteen**
words in all. This proves the local claim, including its exception.

From the repository root run

```sh
cd scripts/probes/sixteen_cubics
python3 -B heights.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror quadratic.cpp -o /tmp/quadratic
/tmp/quadratic
```

The verifier checks all field equalities using the same arithmetic
as the five- and seven-agreement proofs. A separate implementation
using sorted lists of predictions instead of hashing gave the same
assignment counts. The upper bound is computer assisted and has not
been formalized in Lean.
