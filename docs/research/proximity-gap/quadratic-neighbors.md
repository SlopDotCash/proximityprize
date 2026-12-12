# Counting double intersections after shortening at one site

On an order-sixteen multiplicative coset in characteristic zero or
$p>2^{124}$, at every positive interleaving width, the maximum list of
cubics at six joint agreements satisfies
$$
                         21\le L(6)\le50.
$$
The [construction and real incidence argument](six-cubic-agreements.md)
give the lower bound and an upper bound of 80 for $p>2^{66}$. The
stronger upper bound here uses a computer-assisted argument with the
[five-set rank lemma](five-cubic-agreements.md#transferring-the-entire-pattern-of-agreements).
The rank lemma lets us work in characteristic zero or over the
reference prime $P=2^{128}-159$. As in the
[seven-agreement proof](seven-cubic-agreements.md), pack the symbols
into an extension and transfer the whole pattern before shortening.

## What a large list would force

Fix one site $w$ and keep all listed cubics hitting it. Subtract the
received value there from every message and divide by $X-w$ to give
distinct quadratics. Apply the same operations to the other fifteen
received values. Each quadratic agrees at least five times. A change
of variable identifies these sites with $z^i$, $1\le i\le15$, for a
primitive sixteenth root $z$.

Choose five hits for each quadratic and call these five-sets blocks.
A pair of sites in a block is **private** if no other block contains
it. We prove two local claims. The entire quadratic list has size
at most thirteen if either condition holds.

1. A block meets at least eleven other blocks in two sites.
2. A block has no private pair.

Suppose there are $m\ge14$ quadratics. Write $d_A$ for the number
of blocks containing the site pair $A$. Since distinct quadratics
cannot agree three times, the number of block pairs meeting twice is
$N_2=\sum_A\binom{d_A}2$. The first claim gives $N_2\le5m$, by
summing the bound of ten neighbors per block. The second gives at
least $m$ private pairs. For every nonnegative integer $d$,
$$
 \mathbf1_{d=1}\le (d-2)(d-3)/2=3-2d+\binom d2.
$$
Summing over the 105 pairs and using $\sum_A d_A=10m$ gives
$$
 m\le\#\{A:d_A=1\}\le315-20m+N_2\le315-15m.
$$
Thus $16m\le315$ and $m\le19$. Each site of the original list
therefore contributes at most nineteen incidences. Summing gives
$6L(6)\le16\cdot19=304$, proving the upper bound of 50.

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
survives the twelve-neighbor control. This proves the first local claim.

## An anchor without a private pair

For the second local claim, choose one other block for each pair
$A\subset T$. These ten neighbors are distinct by interpolation.
Repeat the triangle construction with $n=10$, now using **one**
triangle per root pair. Four vertices contain at most two whole
triangles. Indeed, triangles are distinct by interpolation, and any
three triples on four vertices would share edges pairwise, forcing
three pairwise disjoint root pairs in $T$.

Let $m_A$ be the largest multiplicity among the ratios $y(x)/L_A(x)$
on the assigned sites. For this search use
$$
 H=\sum_A\left(\mathbf1_{m_A\ge2}+2\mathbf1_{m_A\ge3}\right),
 \qquad Q=\#\{A:m_A\ge3\}.
$$
Only the largest group per pair is needed to bound the edges and
whole triangles in (2). In fact $H\le10+2Q$, so the single test
$H\ge b_s$ suffices for pruning.

### Deleting a site with ten triangles

| $s$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $b_s$ | 1 | 3 | 5 | 8 | 11 | 15 | 19 | 24 | 30 |

Without cut vertices the usual minimum-degree bound works at every
size since $e-\lfloor2e/s\rfloor\ge b_{s-1}$ for $e\ge b_s$.
Otherwise suppose every deletable vertex has degree at least
$D=e-b_{s-1}+1$. Choose $U,v,t$ as before. In another component
after removing $v$, choose a smallest set $U'$ within that component
which itself occurs as a component after removing some cut vertex.
Such a choice exists using $v$ itself. Its vertices are also deletable
by the same minimality argument. The two sets have no edges between
them. For either set of size $r$, at least
$$
 \max\{rD-e_{\rm internal},\lceil(rD+1)/2\rceil\}
$$
edges touch it, by summing degrees and using at least one edge to its
boundary. The two lower bounds for $U$ and $U'$ add.

* At sizes three and four, $D>2t$ is impossible. The census through
  four now gives at most ten edges on any four vertices, hence at
  most sixteen on five as before.
* At sizes five and six, $D\ge4$ forces $t=2$ and $D=4$.
  A pair costs at least $8-2=6$ edges and a larger set costs at
  least seven. Thus $e\ge12$, forcing $D>4$.
* At sizes seven and eight, $D\ge5$ forces $t=3$. Degree six
  throughout $U$ would force twelve edges on four vertices. Thus
  $D=5$ and $e=15$ or $19$. Each end set costs at least nine edges,
  and a set of four or more costs at least eleven. Only $s=8$,
  $e=19$, $|U|=|U'|=3$ remains. The two boundary vertices must be
  distinct since deleting a common boundary would isolate the eighth
  vertex. Thus the graph consists of two four-sets joined only
  between their boundaries. At most four whole triangles fit, so
  (1) gives $e\le10+2\cdot4=18$.
* At sizes nine and ten, $D\ge6$ forces $t=4$ by the four-site
  bound. The other set has size four or five, and each set costs
  at least $4D-10$ since $5D-16\ge4D-10$. But $e\ge8D-20$ is
  impossible for $D=e-18$ at size nine or $D=e-23$ at size ten.

### Affine representatives and reduction

Allow the puncture to vary. Under $i\mapsto ai+b\pmod{16}$ for odd
$a$, the five-sets $T$ have 47 representatives. As before, relabel
the whole cubic pattern using the rank lemma before shortening.
For each representative, search among the eleven sites outside $T$.
A full assignment uses ten of them and leaves the puncture unused.

Transfer first to characteristic zero. In each connected set,
normalize the first symbol to one. Along every selected edge $ij$
the quotient $y(j)/y(i)$ equals $L_A(j)/L_A(i)$. Thus all normalized
symbols are products of differences of sixteenth roots and their
inverses. They reduce to nonzero elements modulo $q=998244353$
under $z\mapsto3^{(q-1)/16}$, since the image has order sixteen
and satisfies $z^8+1=0$. The verifier checks primality and order.
Equal ratios remain equal, so both scores still bound the required
counts. This step needs no rank comparison at $q$.

As before, try every adjacent prediction and deduplicate after
rescaling. A prediction raises $H$ only by extending a largest
group of size one or two, respectively gaining one or two. Distinct
groups for one pair predict distinct symbols at the same site.
When the current score is below the next threshold, the verifier
can therefore skip predictions with zero gain for their own pair.
Any qualifying value is generated by a positive gain elsewhere.

| Sites | Assignments | Largest $H$ | Largest $Q$ |
|---:|---:|---:|---:|
| 2 | 25371 | 2 | 0 |
| 3 | 167809 | 6 | 1 |
| 4 | 2918117 | 10 | 2 |
| 5 | 6772276 | 14 | 4 |
| 6 | 21647042 | 18 | 5 |
| 7 | 8097444 | 22 | 6 |
| 8 | 1966255 | 26 | 8 |
| 9 | 33507 | 28 | 9 |
| 10 | 19 | 30 | 10 |

A component of size $s\le7$ carrying at least $s$ triangles would
have $3s\ge b_s$ edges or more and $Q\ge s$, excluded by the table
(and trivial for isolated vertices). A component of size eight or
nine must carry all ten triangles, also excluded. Thus all ten
external sites belong to one component and share a normalization.

After restoring zeros on $T$, interpolate on every triple outside
the puncture. The nineteen assignments give five lists of size
eleven, five of size twelve and nine of size thirteen. No agreement
mask has more than six sites. Every original selected five-set still
lies in a reduced agreement mask, since interpolation on three of
its sites involves only invertible grid differences. Two original
five-sets would require at least eight sites in their union. Thus
none can merge in a reduced mask, proving the second local claim.

## What would nineteen quadratics require?

The two local claims also force a particular block in any hypothetical
nineteen-word list. It must have ten neighbors meeting it twice, with
one pair used twice by those neighbors, one omitted and the other
eight used once. Excluding this pattern remains open here.

Indeed, put
$$
 E=\sum_A(d_A-1)(d_A-2)/2=N_2-85,\qquad 0\le E\le10.
$$
For a block $B$ let $h_B$ be ten minus its number of double-intersection
neighbors, and $p_B$ its number of private pairs. The counts above give
$$
 h_B\ge0,\quad\sum_B h_B=20-2E,\qquad
 p_B\ge1,\quad\sum_B p_B\le20+E.
$$
We seek $h_B=0$, $p_B=1$. For $E\ge3$, at least $2E-1$ blocks
have $h_B=0$, whereas at most $1+E<2E-1$ have $p_B>1$.

For $E=1,2$ the only occupancies outside $\{1,2\}$ are zero and
three. If $Z$ pairs are unused, the private-pair count is exactly
$20+E-3Z$ and $E-Z$ pairs occur three times. For $E=1$, this
forces $Z=0$. At most two of the three blocks using the triply
covered pair have more than one private pair. For $E=2$ either
$Z=1$ and every block has one private pair, or two pairs occur
three times. Their union involves at least five blocks, since two
blocks containing both pairs would intersect three times or more.
At most three blocks have $p_B>1$. In all cases a block with one
private pair contains a triply covered pair, forcing $h_B=0$.

Finally suppose $E=0$. All pairs occur once or twice, so $h_B=p_B$.
If $r_x$ counts blocks through site $x$, then $4r_x\le28$ by counting
pairs incident with $x$. The deficits $a_x=7-r_x$ sum to ten. The
number of disjoint block pairs is
$$
 \binom{19}2+85-\sum_x\binom{r_x}2=1-\sum_x\binom{a_x}2\ge0.
$$
The positive deficits are ten ones or one two and eight ones.
For each $B$ the number of other blocks disjoint from it is
$$
 18+(10-h_B)-\sum_{x\in B}(r_x-1)=\sum_{x\in B}a_x-2-h_B\ge0.
$$
Thus each block has deficit sum at least three. Every pair incident
with a zero-deficit site occurs twice. With five zero-deficit sites,
each block can contain at most two of them, allowing only nineteen
uses of pairs among them instead of $2\binom52=20$. With six, only
the five blocks through the unique site of deficit two can contain
three, and none can contain four. This allows at most $14+5\cdot3=29$
uses, fewer than $2\binom62=30$. This rules out $E=0$.

## Independent control excluding the design

The earlier upper bound of 53 uses just the first claim and the
following separate test. If there were 21 quadratics, their blocks
would use each pair twice on average. Convexity gives
$N_2\ge105$, while the first claim gives $N_2\le21\cdot10/2=105$.
Equality forces $d_A=2$ throughout, a $2$-$(15,5,2)$ design.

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
/tmp/quadratic --covered
# Independent controls
/tmp/quadratic --design
/tmp/quadratic --twelve
```

The default and control searches use the reference prime $P$. Only
`--covered` uses $q$. The upper bound is computer assisted and has
not been formalized in Lean.
