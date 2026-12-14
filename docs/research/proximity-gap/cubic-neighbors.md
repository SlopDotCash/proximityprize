# Triple intersections of cubics on sixteen sites

**Update.** The [three-deletion census](six-hit-census.md) gives the exact
maximum of 21 in the characteristic range below. This page records
the earlier bound of 43 and the method used to obtain it.

Let $L(6)$ be the maximum number of distinct messages of degree below
four that agree with one received word on at least six sites of a
multiplicative coset of order sixteen. At every positive interleaving
width, with joint agreements, in characteristic zero or prime
characteristic $p>2^{124}$,
$$
                         21\le L(6)\le43.
$$
The lower bound is the [six-hit construction](six-cubic-agreements.md).
This computer-assisted written proof improves the upper bound of 50
from [quadratic neighbors](quadratic-neighbors.md). It works on the
original sixteen sites. The exact maximum remains open.

## Why fifteen neighbors suffice

Mark six hits of each listed cubic and call each marked set a block.
Two distinct messages share at most three marked hits by the degree
bound. A neighbor of a block is another block meeting it in three
sites. We will prove that **if any block has at least fifteen neighbors,
the whole list has size at most 21**.

Let $m$ be the list size and $d_R$ the number of blocks containing a
given triple $R$. The number $N_3$ of unordered neighboring pairs
satisfies
$$
 N_3=\sum_R\binom{d_R}2
 \ \ge\ \sum_R(d_R-1)=20m-560.
$$
If $m>21$, the local claim gives $2N_3\le14m$. Thus
$26m\le1120$, which gives the asserted integer upper bound.

## From a neighbor to a triangle

Pack interleaved rows as coefficients of a polynomial in an
indeterminate. This preserves distinctness and makes a joint hit a
scalar hit. Scale the argument to identify the sites with $x_i=z^i$
for a primitive sixteenth root $z$. By the
[five-set rank lemma](five-cubic-agreements.md#transferring-the-entire-pattern-of-agreements),
realize the entire agreement pattern over $\mathbb Q(z)$. Indeed the
zero and nonzero five-set interpolation rows determine every full
agreement set of size at least five. Rank preservation and avoidance
of finitely many proper subspaces give a centre over this infinite
field. We can carry along the marked subsets. The same argument
permits relabeling exponents by $i\mapsto ai+b\bmod16$ for odd $a$,
using conjugation and rotation. The verifier enumerates the 84 orbits
of six-site anchors by taking the least bit mask in each orbit.

Fix an anchor block $T$, choose fifteen neighbors and subtract the
anchor cubic from all messages and the centre. The new centre is zero
on $T$. Write $E$ for its ten exterior sites and $y_i$ for the new
ordinate at $i\in E$. Each chosen neighbor has the form
$$
 cL_A(X),\qquad L_A(X)=\prod_{a\in A}(X-x_a),
 \qquad A\subset T,\quad |A|=3,\quad c\ne0 .
$$
Its other three marks form a triangle on $E$ with the same nonzero
ratio $y_i/L_A(x_i)=c$ at all three vertices. For fixed $A$, distinct
neighbors use disjoint exterior triples since their scalars differ.
The resulting multigraph on $E$ has 45 edges with multiplicity
and every degree is even. Isolated vertices are allowed for now.

### A one-way reduction

Use the auxiliary prime $P=998244353$ and send $z$ to
$3^{(P-1)/16}$ modulo $P$. The verifier checks primality by trial
division and checks that the eighth power is $-1$. This defines a
homomorphism on $\mathbb Z[z]$ localized at all site differences
because $z^8+1$ is the cyclotomic polynomial and the reduced sites
are distinct.

On an edge $ij$ the ratio $y_j/y_i=L_A(x_j)/L_A(x_i)$ is a unit
of this ring. Within each nontrivial connected component we can
scale the first ordinate to one. Along paths every normalized
ordinate is then a unit and reduces to a nonzero symbol. This works
on any connected induced subset as well. The scales may initially
depend on the component. All edge equalities persist, and extra
coincidences after reduction are permitted. We use the small prime
only for these necessary conditions until connectivity is proved.

For each exterior pair let $M_{ij}$ be the largest multiplicity of
any value among the twenty reduced ratios $L_A(x_j)/L_A(x_i)$.
An edge can use a particular $A$ at most once, so the actual
multiplicity is at most $M_{ij}$. On every anchor the verifier checks,
with $u_{ij}=(M_{ij}-2)_+$,
$$
 \sum_{i<j}u_{ij}\le5,\qquad
 \max_i\sum_{j\ne i}u_{ij}\le2,\qquad
 \#\{ij:M_{ij}\ge4\}\le1.
$$

## Connected deletion

Let $e(S)$ count edges induced by $S$ with multiplicities. We use
the following thresholds.

| Size $s$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $b_s$ | 2 | 4 | 7 | 11 | 16 | 22 | 29 | 37 | 45 |

From any connected induced set of size $s\ge3$ with $e=e(S)\ge b_s$
one can delete a vertex while preserving connectivity and at least
$b_{s-1}$ edges. In the absence of a cut vertex take a minimum-degree
vertex. At size ten its degree is at most eight by parity. Otherwise
$e-\lfloor2e/s\rfloor$ is nondecreasing and gives the next threshold
at $e=b_s$. A connected pair can always be reduced to one vertex.

Suppose instead there is a cut vertex and every vertex deletable
without disconnecting the graph has degree at least
$D=e-b_{s-1}+1$, rounding $D$ up to even at size ten. Take two
leaf blocks of the block-cut tree of the underlying simple graph,
including bridges as blocks. In each omit its unique cut vertex.
The remaining sets have sizes $1\le t\le r$, with $t+r\le s-1$.
All these vertices are deletable, the two sets have no edges between
them and each has just one possible boundary vertex. A vertex in
the smaller set therefore has degree at most $2t+2$ by the incident
excess bound.

A set of size $j$ here has at least one edge to its boundary, so the
number of edges incident to it is at least $\lceil(jD+1)/2\rceil$.
Also the internal edges of both sets together number at most
$t(t-1)+r(r-1)+\eta$, where
$$
 \eta=\min\left(5,\ f(t)+f(r),\ 1+\binom t2+\binom r2\right),
 \qquad f(1)=0,\quad f(j)=j\ \text{for }j\ge2.
$$
The first bound uses total excess. The second counts internal
excess twice via the vertices. For the third, every multiplicity is
at most four and only one pair may exceed three. Summing degrees and
subtracting internal edges gives two necessary bounds,
$$
 e\ge\left\lceil\frac{tD+1}2\right\rceil+
       \left\lceil\frac{rD+1}2\right\rceil,\qquad
 e\ge t(D-t+1)+r(D-r+1)-\eta .
$$
The verifier checks every $3\le s\le10$, $b_s\le e\le45$ and
$t,r$ above. No tuple satisfies both bounds and $D\le2t+2$.
This proves the deletion claim.

## Extending a connected assignment

On an assigned set $S$ of size $s$ group the reduced nonzero symbols
by $(A,c)$, where $c=y_i/L_A(x_i)$ for each of the twenty choices
of $A$. For each group of size $u$ put
$$
 a(u)=\lfloor u/3\rfloor,\qquad
 h(u)=3a(u)+\mathbf1_{u\bmod3=2}.
$$
Let $Q$ and $H$ be the respective sums over groups. If a group
contains $l$ whole selected triangles and $j$ selected triangles
meeting $S$ in two vertices, then $3l+2j\le u$. This follows from
disjointness at fixed $A$ even if reduction merged several original
ratio groups. Thus $l\le a(u)$ and $3l+j\le h(u)$. For the latter
bound observe that when $l<a(u)$, each missing whole triangle frees
three sites but reduces the edge count by three. Only $l=a(u)$ and
$u\bmod3=2$ can yield $3l+j>3a(u)$. Since each of the fifteen
triangles contributes at most one edge unless wholly retained,
$$
                   e(S)\le H,\qquad e(S)\le15+2Q.
$$

There is a further test before extending $S$. For each $i\notin S$,
let $v_i$ be the largest multiplicity of a prediction $cL_A(x_i)$
among the groups with $u\bmod3=2$, taking zero for an empty set.
Then
$$
                       e(S)\le3Q+\sum_{i\notin S}v_i.
$$
Indeed any group contributing an extra edge over $3a(u)$ must have
a two-site fragment of a triangle. It predicts the third symbol at
some $i$ outside $S$. All such predictions actually using $i$ agree,
since those triangles lie in the component of $S$. This reasoning
only needs the normalized symbols of that component.

Start with each possible singleton assigned one. Try adding any
unassigned vertex with each symbol predicted by an existing group.
Every step in the reverse connected deletion order occurs among
these extensions because it restores at least one edge. A prediction
joining a group of size $u$ increases $H$ by $u\bmod3$ and $Q$ by
$\mathbf1_{u\bmod3=2}$. The verifier sums these increments for all
groups predicting the same symbol and applies the first two bounds
at size $s+1$. It scales the first assigned entry in exponent order
to one and deduplicates the resulting vectors. Unassigned coordinates
are represented by zero. Both tables of predictions resolve hash
collisions by comparison of the exact residues. With at most nine
assigned sites there are at most $20\cdot9$ groups and at most
$20\lfloor9/2\rfloor$ groups predicting a two-site completion.

## The census and disconnected components

The counts are totals across all anchor representatives after
deduplication within each anchor. The maxima are taken separately
before the extra prediction test for the next extension.

| Sites | Threshold | Assignments | Maximum $H$ | Maximum $Q$ |
|---:|---:|---:|---:|---:|
| 2 | 2 | 4079 | 4 | 0 |
| 3 | 4 | 151836 | 8 | 2 |
| 4 | 7 | 1729582 | 14 | 3 |
| 5 | 11 | 7093118 | 20 | 4 |
| 6 | 16 | 11961560 | 26 | 6 |
| 7 | 22 | 4386398 | 32 | 8 |
| 8 | 29 | 294298 | 40 | 10 |
| 9 | 37 | 306 | 48 | 12 |
| 10 | 45 | 4 | 58 | 16 |

A component with $s<10$ vertices and $t$ selected triangles has
$3t$ edges. If $3t<b_s$ then $t\le\lfloor(b_s-1)/3\rfloor$.
Otherwise connected deletion places its normalized assignment in
the table, where $t\le Q$. Components of size one or two contain
no triangle. The resulting bounds $c_s$ are

| Size $s$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $c_s$ | 0 | 0 | 2 | 3 | 4 | 6 | 8 | 10 | 12 |

Starting at $D_0=0$ and taking
$D_j=\max_{1\le s\le\min(9,j)}(D_{j-s}+c_s)$ gives $D_{10}=12$.
A disconnected graph could therefore have at most twelve selected
triangles. Our fifteen force all ten vertices into one component.

## Recounting all cubics

There is now one common scaling for the entire exterior. All four
terminal vectors occur at mask $5397$, with
$T=\{0,2,4,8,10,12\}$. Put zero on these six sites and restore the
ten reduced symbols on the others. Interpolate on every four-set of
the sixteen sites and record the complete hit masks. Four hits
already specify a unique polynomial, so deduplicating masks of
size at least six counts all listed cubics. In each case the verifier
finds exactly 21 such masks, each of size six. Besides the anchor
there are sixteen meeting it in three sites, two meeting it in two
sites and two disjoint from it.

For the transferred list over $\mathbb Q(z)$ after the common scaling,
interpolation on any four marked hits uses only the normalized
ordinates and inverses of site differences. Thus each polynomial
reduces and all six marked hits survive. If two distinct polynomials
merged, the union of their marked blocks would give at least nine
hits on a single reduced polynomial. The recount rules this out.
This proves the local claim and hence the upper bound. No converse
lifting of the four modular vectors is required.

## Reproduction

Compile the [verifier](../../../scripts/probes/ten_lines/cubic_neighbors.cpp)
from the repository root with assertions enabled.

~~~sh
c++ -std=c++17 -O3 scripts/probes/ten_lines/cubic_neighbors.cpp -o /tmp/cubic_neighbors
/tmp/cubic_neighbors
~~~

It checks the pair capacities, connected deletion inequalities, full
census, disconnected bound and four terminal recounts. The initial
transfer uses the separate [five-set height calculation](../../../scripts/probes/sixteen_cubics/heights.py).

## A restriction in the sparse case

If all blocks of a putative 22-word example have at most four
triple-intersection neighbors, [sixteen crossings](sixteen-crossings.md)
force two disjoint anchors with at least sixteen further words determined
by the values on the anchors. The geometric exclusion is still open.
