# Separating genuine four-site events from repetitions

In [the packing theorem](paley-packed-fields.md) with $s=t=1$,
allow a further strengthening of the generic restriction. For any
fixed $0<x<1/9$, the contribution to the probability from
**four distinct labels** is
$$
                            O(m^{-1-x}).                              \tag{1}
$$
This gives a leading constant of two with replacement for $c=1$,
since repetitions contribute exactly $2/m-1/m^2$ in that case.
We assume the same rational truncated Vojta inequality. This proof
uses a fixed graph with only 24 labels. It illustrates the role of
heights in choosing an incidence pattern.

A [longer path construction](paley-walk-witness.md) strengthens (1)
to $O(m^{-2+\eta})$ for any fixed $\eta>0$, upon further restriction.
The argument here keeps the witness size fixed as the exponent
approaches $1/9$.

## The graph

Use disjoint row pairs $R_1,R_2,R_3,T_1,T_2$ and disjoint column
pairs $J,Y_{ij}$ for $1\le i\le3,1\le j\le2$. The determinant graph
has edges
$$
 \bigcup_i R_i\times J
 \quad\cup\quad\bigcup_{i,j}(R_i\cup T_j)\times Y_{ij}.
$$
Its 12 core labels are the ten rows and $J$. They have degree six.
The remaining labels have degree four. Take successful rectangles
$(R_i,J)$, and for each $i,j$ take $Y_{ij}$ either a common neighbor
of $R_i,T_j$ or a symmetric difference of two common neighbors.
Require the auxiliary cross-ratio heights against both corresponding
pairs to be at most twice the largest central height $H$.
Multiplying an odd number, at most 27, of successful tests gives
$[cqF]\in\mathcal H$ with $\operatorname{sf}(q)\le m^{27C}$.
This time the twist survives. It cancels in any relation between
two products indexed by subsets of the same cardinality.

For the [diagonal compactification](paley-four-odd.md#the-boundary-coefficients)
normalize three labels from a central rectangle of height $H$.
Color the labels of the three $R_i$ red and the other core labels
blue. Assign weight $7/20$ to unlike core pairs and $-1/50$ to
like core pairs. For every auxiliary $z\in Y_{ij}$ add $1/2$ on
its four incident edges and subtract $1/4$ on the four pairs
between $R_i$ and $T_j$. Every weighted degree is two.

For a cluster with $i,j$ red and blue labels and $a_z,b_z$ red
and blue neighbors of $z$, its coefficient in $K_X+D/2$ is
$$
 i+j-2-\frac7{20}ij+\frac1{50}\left(\binom i2+\binom j2\right)
 +\sum_z\left(\frac{a_z b_z}4+\mathbf1_{z\in I}
         (1-(a_z+b_z)/2)\right)
 +\frac{e(I)\bmod2}{2}.
$$
Here $D$ is the reduced odd boundary and $e(I)$ counts induced
edges. Each summand is nonnegative, as an included $z$ contributes
$(2-a_z)(2-b_z)/4$. Use complement symmetry to take $i\le3$.
For $i+j\ge3$ the initial term is at least $8/25$ by direct
substitution. Two like labels give $1/50$. An unlike pair shares
two auxiliaries contributing $1/4$ each, or consists of a red label
and a label of $J$. In the latter case an included auxiliary or
the parity term supplies $1/2$. With zero or one core labels the
cluster has at least two sites. Each auxiliary contributes one
when it has no core neighbor and at least half otherwise, with
a further half by parity for a single incident edge.

Thus the coefficient is nonnegative and at least $1/50$ if both
sides have at least two core labels. The actual cluster contains
at most ten core labels, as three were normalized. Representing
the core height divisor $A_c$ by weight $1/11$ on every core pair
therefore proves effectivity up to rational equivalence of
$K_X+D/2-A_c/256$, since $45/(11\cdot256)<1/50$.

The [auxiliary height calculation](paley-four-odd.md#paying-for-the-twelve-auxiliary-coordinates)
still gives $h_a\le109h_c+O(1)$ for the total and core heights.
Apply [product truncation and packing](paley-packed-fields.md#an-exclusion-for-disjoint-copies)
with tolerance $1/(512\cdot109)$. The resulting lower bound on
the log squarefree part of the product is
$\sum h_c/256-O(1)$. There are nine moving core labels per copy,
so $a>768C$ suffices for (3) of that proof with $L=27C$.
Only even numbers of disjoint copies are needed for the injection.
We obtain a set of $O(m^\lambda)$ labels, $\lambda<1/4$, meeting
every such graph, including its transpose. Use a common restriction
for all the finitely many correction exponents used below.

## A bound for the remaining pair graph

Write $E_C(c)$ for the unordered success count and suppose
$E_{2C}(1)\ll m^{3-r}$ with $0\le r<1/9$. At each pair vertex $v$
let $d_v$ be its degree and $s_v$ the largest number of neighbors
containing one particular label. Two neighbors through a maximizing
label give an untwisted success at doubled cost. For fixed $v$
and its chosen label the remaining endpoints recover the neighbors.
Summing on each side gives
$$
 \sum_v s_v^2\ll m^2+E_{2C}(1),\qquad
 S=\sum_v s_v\ll m^u,\qquad u=(5-r)/2.
$$
Deleting the hitting set costs $O(m^\lambda S)$ edges since one
label is charged at most $s_v$ times at the opposite vertex $v$.
These bounds on $s_v$ persist in every subgraph. Put $x=(1+r)/10$.

Repeatedly remove a vertex of maximum current degree and assign
its remaining edges to its side and dyadic degree $D\le d<2D$.
All removals with $D<m^{1-x}$ together cost $O(m^{3-x})$.
In one other group call the removed centers column vertices $Y$,
exchanging sides if needed. In the graph of its $e$ edges, all
nonempty columns have degree in $[D,2D)$ and rows have degree
at most $2D$ by the first removal in that group. Groups with
$e=O(S)$ in total cost $O(S\log m)$, so suppose $e$ exceeds a
sufficiently large constant times $S$.

### Marks and paths

For each two disjoint row pairs $R,T$, mark their first 79 common
neighbors in order of increasing $\max(h(R,Y),h(T,Y))$, with fixed
ties, where $h$ denotes cross-ratio height. Mark all if fewer exist.

For any $W\subseteq N(Y)$ with $|W|\ge K s_Y$ and $K$ a sufficiently
large absolute constant, at least a constant fraction of the pairs
from $W$ are marked at $Y$. Indeed five independent draws have
disjoint labels with probability bounded below, by a union bound.
If no link among such five were marked, make three of them the
central rows including one attaining maximum height, and the other
two the targets $T_1,T_2$. Each required link has 79 earlier choices.
At most 12 column labels have already been used at any step.
The [fresh-pair argument](paley-four-odd.md#why-force-a-sparse-graph)
uses $\binom{12}2+12=78$ to obtain disjoint auxiliary pairs,
allowing symmetric differences, of height at most twice the maximum.
This gives a forbidden witness. A union bound over ten links proves
the assertion for all such $W$.

Orient each marked link at $Y$ from the endpoint of greater height
to the other, resolving ties. Columns failing the size test collectively
cost $O(S)$ incidences. The others supply $\gg eD$ oriented links.
Outdegree is at most $2D$, hence $\gg e$ incidences $(R,Y)$ start
$\gg D$ links each. At each $R$ order these incidences by height.
Two such incidences with disjoint column labels, earlier $Y$ and
later $J$, yield $\gg D$ paths $(J,R,Y,T)$ with
$h(T,Y)\le h(R,Y)\le h(R,J)$. Each incidence loses at most $2s_R$
partners through shared labels. Discard rows with fewer than
$8s_R$ such incidences at total cost $O(S)$, and use Cauchy on the
remaining rows, at most $m^2$ in number. This gives
$\gg De^2/m^2$ paths.

For each ordered $R,T$ with choices, retain just one marked
representative $Y(R,T)$ chosen uniformly. Some choice retains
$P\gg De^2/m^2$ paths by averaging, since there are at most 79
representatives per link. For each $J,T$ let $f_{JT}$ count the
retained rows $R$. Thus $P=\sum f_{JT}$.

### Incompatible pairs

Two rows at $J,T$ are incompatible if they share a label or their
representatives share one. Include coincidences, and let $b_{JT}$
count ordered incompatible pairs. Row intersections contribute at
most $O(m^2\sum_J d_J s_J)=O(m^2DS)$.

For column intersections put $A_{T,z}=\{R:z\in Y(R,T)\}$.
Then $|A_{T,z}|\le2Ds_T$ by the degree bound on representatives,
and $\sum_z |A_{T,z}|\le2m^2$. Fix $T,z$ and write
$t_J=|A_{T,z}\cap N(J)|$. The mark bound for arbitrary $W$ gives
$$
 \sum_{J:\,t_J\ge K s_J}t_J^2\ll |A_{T,z}|^2,
$$
since a pair within $A_{T,z}$ is marked at most 79 times. For the
rest use $t_J^2\le K s_J t_J$. Summing the first estimate over $T,z$
costs $O(m^2DS)$. For the second use $\sum_z t_J\le2d_J$ for each
$T,J$. Thus
$$
                     \sum_{J,T} b_{JT}\ll m^{u+2}D.
$$

### Compatible triples

Let $g_{JT}$ count ordered triples of pairwise compatible rows.
Fix $J,R_1,R_2,R_3$ and one eligible target $T$. Any other eligible
target intersects $T$ or one of its three representatives meets
one of the three old representatives. Otherwise we have the
forbidden witness with the required height ordering. The number
of possible targets is thus $O(m+D\sum_i s_{R_i})$, since for a
fixed row $R_i$ at most $2Ds_{R_i}$ targets use a specified
column label. Summing over $J$ and the three rows, each row lying
in at most $2D$ neighborhoods, gives
$$
 \sum_{J,T}g_{JT}\ll m^3D^3+D^4S\ll m^uD^4
$$
as $D\ge m^{1-x}$.

Every ordered triple is compatible or contains an incompatible
pair. Hence $f^3\le g+3fb$ pointwise, so
$f\ll g^{1/3}+b^{1/2}$. There are at most $em^2/D$ relevant
indices $J,T$. Hölder gives
$$
 \frac{De^2}{m^2}
 \ll (em^2/D)^{1/2}(m^{u+2}D)^{1/2}
    +(em^2/D)^{2/3}(m^uD^4)^{1/3}.
$$
Consequently
$$
 e\ll m^{(u+8)/3}D^{-2/3}+m^{(u+10)/4}D^{-1/4}.
$$
Both terms sum geometrically from $D\ge m^{1-x}$ to $O(m^{3-x})$
because $u+5x=3$. The deletion charges are smaller. Starting
with $r=0$ from the packing theorem at doubled cost and repeating
a fixed number $n$ of times yields $x_n=(1-10^{-n})/9$. Choose
$n$ before fixing the restriction to prove (1).

## Checks

The [finite probe](../../../scripts/probes/probe_paley_marked_paths.py)
checks 531,415 cluster orbits covering 16,777,166 labeled clusters,
counting complements separately. It also tests the four-row
duplication identity in [the divisor list argument](paley-divisor-lists.md#removing-the-height-restriction).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPackedFields.lean)
checks the even relation packing implication, final coefficient
payment, path dichotomy and exponent balance. The geometric and
incidence arguments above are written proofs.
