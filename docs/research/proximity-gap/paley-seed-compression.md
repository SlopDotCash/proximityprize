# Recovering a dense graph of corrected determinants from a few anchors

There is a limitation to the [walk argument](paley-walk-witness.md).
Consider an even simple determinant graph on a bounded number of
labels with at least four sites. If a label has degree two, forget
that label and vary it on a general fiber. The odd boundary meets
the fiber at its two neighbors. The degree of $K_X+D/2$ on this
moving projective line is $-2+2/2=-1$. Thus this divisor cannot
be effective up to rational equivalence. A degree-zero vertex
is worse. A direct certificate of this kind requires minimum
degree at least four.

For any fixed size bound $R$ and $0<\theta<1/2$, there are bipartite
graphs with $m$ vertices per side and at least $m^{3/2-\theta}$
edges having no such subgraph on at most $R$ vertices. Take edge
probability $2m^{-1/2-\theta}$. Concentration gives the size claim.
A fixed candidate on $v$ vertices needs at least $2v$ edges, so
the expected number of copies is $O_R(m^{-2\theta v})$.
Sum over the finitely many candidates. Consequently ruling out
only bounded graphs of this kind cannot improve the exponent
$1/2$ in the single-edge probability.

Here we use a growing number of labels and a height bound. The
argument is unconditional, using [Walsh, Theorem 1.1](https://arxiv.org/pdf/1308.0574#page=1)
on rational points of irreducible projective curves. The key
observation is that the unknown number field and the unbounded
vertex factors need very little information to describe their
effect on a large set of edges.

## Statement

Fix $0<\epsilon\le1$ and $H,B,C>0$. For all large primes $p$
let $A,B_0\subseteq\mathbb F_p$ have sizes at least $p^\epsilon$.
For sufficiently small fixed $\beta>0$, put $m=\lceil p^\beta\rceil$.
There exist disjoint $U\subseteq A,V\subseteq B_0$ of size $m$
preserving the absolute mean of any one prescribed real kernel
bounded by one, up to an additive $O(p^{-\delta})$ loss for some
$\delta>0$. The following holds simultaneously for all choices
made after selecting the restriction.

* Lift every site to a primitive integer pair of sup norm at most
  $p^H$ with the prescribed projective reduction.
* Choose a common number field $K$ of degree at most $m^B$.
  Give each site an arbitrary factor in $K^\times$, denoted by
  $a_x$ and $b_y$ on the two sides. These factors have no height
  bound, and can absorb a common twist.

Draw an edge when, for some $q\in\mathbb Q^\times$ chosen
separately at that edge,
$$
             a_x b_y q [x,y]\in K^{\times2},
       \qquad \operatorname{sf}(q)\le m^C.                           \tag{1}
$$
Brackets are determinants with rows first, and $\operatorname{sf}$
is the product of primes at odd valuation. Then the number of edges
is $O(m)$. In particular the probability of (1) is
$O(1/m)$. This is sharp in order whenever such
lifts exist. An entire spanning tree can be made successful with
$q=1$ by assigning factors recursively from one root.

There is a stronger four-site statement. Take ordered pairs with
distinct entries on each side, with independent factor functions
for the four slots, again fixed before sampling. Count successes
of
$$
  a_1(x_1)a_2(x_2)b_1(y_1)b_2(y_2)\, q
  \prod_{i,j=1}^2 [x_i,y_j]\in K^{\times2},
       \qquad \operatorname{sf}(q)\le m^C.                           \tag{2}
$$
**Only $O(m^2)$ ordered injective samples succeed.**
This too is sharp in order. Fix two specific rows and
use the two corresponding determinants as the factor at each
column, with trivial row factors. Every ordered distinct column
pair then gives a success. Both statements also allow a common
projective change of the original labels before lifting, with the
height bound applied in that chart.

## Recovering a site from square classes

Choose $n\ge4$ so large that $8H/2^{n-2}<\epsilon/8$ and put
$R=2n^2+1$. Consider distinct projective anchors of height at most
$p^H$ and $R$ forms $L_i(X)$, each a determinant with one anchor
or each a product of determinants with two different anchors.
In the linear case the anchors are distinct. In the quadratic
case the **unordered pairs** are distinct but may share endpoints.
Suppose the rational square classes of $L_i(X)/L_1(X)$ are given.
There are at most $p^{\epsilon/8}$ possible rational projective
$X$ of height at most $p^H$ with all forms nonzero, for large $p$.

Indeed assign each form its binary incidence vector on the anchors.
Their linear span has dimension at least $n$. Otherwise the union
of the supports of a basis has size at most $2(n-1)$, too few to
give $R$ distinct vectors of the required weight. Thus relative
to the first vector the differences have rank at least $n-1$.
Retain $n$ forms including the first, with independent differences.
The corresponding ratios are independent modulo squares over
$\overline{\mathbb Q}(\mathbb P^1)$, as their orders at the
anchors already detect independence.

The map $X\mapsto[L_1(X):\cdots:L_n(X)]$ after removing the
common factor has image a line or a conic $W$, and degree at most
two onto its image. This follows from the base-point-free linear
system of degree one or two. Take $D_1=1$ and let $D_i$ be the
signed squarefree representative of $L_i(X)/L_1(X)$. Consider the
preimage of $W$ in $\mathbb P^{n-1}$ under
$$
              [Z_i]_i\longmapsto [D_i Z_i^2]_i.
$$
It is a geometrically integral curve. The coordinate squaring
map is finite flat of degree $2^{n-1}$, by the squarefree
monomial basis on standard charts. Over the algebraic closure
its generic fiber over $W$ is a field, since a square relation on
$W$ would pull back to one among the independent ratios above.
Flatness embeds the affine algebras over the line or conic in this
generic field. The degree of the curve is $2^{n-2}\deg W$ since
the pullback of a hyperplane is a quadric.

For primitive integer coordinates, $L_1(X)L_i(X)/D_i$ is an
integer square, since $D_i$ is also the signed squarefree
representative of the product. Its square root has absolute value
at most $4p^{4H}$. These roots give a rational point of the
preimage curve, determining $X$ up to at most two choices.
[Walsh's uniform estimate](https://arxiv.org/pdf/1308.0574#page=1)
bounds projective points of height at most $N$ on an irreducible
curve of degree $d$ in fixed projective space by $O_d(N^{2/d})$,
with the ambient dimension also fixed. Our choice of $n$ proves
the claim uniformly in all coefficients.

## A restriction with no large set of recoverable labels

Fix a sufficiently small constant $\alpha>0$. Independently sample
$m$ distinct labels from each of the initial sets in order.
Write $s$ for the number of **seed** labels and $k$ for the
number of other labels called targets. We rule out configurations
with
$$
               k\ge m^{1/4},\qquad s\le\alpha k.
$$
Every target would have to satisfy one of the following requirements
in a fixed test system, using just the seeds as its other labels.

1. For (1), it has $R$ distinct seed neighbors.
2. For (2), it occurs in a fixed slot in $R$ successful tests with
   distinct unordered pairs of opposite seeds. Its slot can vary
   between targets. All three remaining labels in each test are
   seeds.

Only one type of test is used per configuration. Require all
sites to be distinct apart from intentional reuses. We claim
that the probability of any such configuration is smaller than
every fixed negative power of $p$, for sufficiently small $\beta$.

### Representing the unknown field without specifying it

Choose a signed squarefree correction of absolute value at most
$m^C$ for each used test. This preserves success modulo squares.
Record the seed positions and lifted coordinates and the common
projective chart, if any. Choose for each target its slot, the
other positions of its $R$ tests and their corrections.

Write the determinant product of test $i$ involving a given target
$X$ as $L_i(X) A_i$. Here $L_i$ has the form in the curve argument
and $A_i$ is known from the seeds, absorbing any ordering sign.
The same slot is used in all tests of this target. Let
$\phi:\mathbb F_2^{4s}\to K^\times/K^{\times2}$ send the formal
seed-slot generators to their actual factors, using dummy generators
if necessary. Dividing test $i$ by the first test cancels the
target factor. The rational number
$$
       w_i=\frac{q_i A_i L_i(X)}{q_1 A_1 L_1(X)}
$$
therefore has image $\phi(v_i)$ in the field, where $v_i$ is the
sum modulo two of the seed-slot incidences of the two tests.
Every $v_i$ has at most six nonzero coordinates. Every $w_i$
has numerator and denominator bounded by $p^{O_{H,C}(1)}$.

Form the binary span $W$ of all pairs $(v_i,[w_i])$, with the
second entry taken modulo **rational** squares. The projection
onto the first component has rank at most $4s$. Its kernel embeds
into the rational square classes that become squares in $K$.
Indeed any relation among the $v_i$ has trivial image under
$\phi$, so its product of $w_i$ is a square in $K$. Independent
rational classes in this kernel generate a multiquadratic subfield.
The degree bound gives
$$
                        \dim W\le4s+B\log_2 m.
$$

Record a basis of $W$ chosen from the actual pairs. Each entry
uses at most six seed-slot indices and a rational of polynomial
height. For each requested $v_i$ there are at most $m^B$ rational
square classes in its fiber in the recorded span. Picking one
determines the class of $L_i(X)/L_1(X)$ by dividing out the known
factors. The description works without recording the number field
or the factors themselves. It is important to store original
pairs. Products along long chains can cost too much to specify
when $s$ is a constant fraction of $k$.

### Counting all descriptions

The global data, including the seeds and a possible projectivity
from fewer than $p^3$ choices, have at most
$p^{O_{H,B,C}(s+\log m)}$ possibilities for $\beta\le1$.
Choose $\alpha$ sufficiently small for this to be at most
$p^{\epsilon k/8}$ for large $m$. This is possible since
$k\ge m^{1/4}$. Per target count its position among $2m$, its
slot, at most $3R$ positions of seed labels, $R$ signed corrections
and at most $R$ fiber choices. These give at most
$m^{R(B+C+6)+5}$ choices for large $m$. Fix
$$
            0<\beta<\frac{\epsilon}{16(R(B+C+6)+5)}.
$$
Together with the curve estimate, each target then has at most
$p^{\epsilon/4}$ possibilities including its actual residue, since
the chart and lifted rational point determine the residue. Here
the original labels are viewed in the projective line, so the
chart is invertible even at its pole.

For any specification of $k$ sampled positions and their labels,
the probability of that specification is at most
$(p^\epsilon-m)^{-k}$. Union bounding over the descriptions and
the polynomially many $k,s$ proves the claim. The probability of
a collision between the two sampled sides is at most $m^2p^{-\epsilon}$.
Orient the original real kernel by its mean sign and condition on
the two good events. Since the unconditioned expected normalized
sum is the original mean and the kernel is bounded by one in
absolute value, some good sample preserves the absolute mean up
to a power-small error. The exclusion holds on every subset
of this restriction.

## Counting edges

Choose a fixed integer $d$ large enough that
$(R+1)/d\le\min(1/4,\alpha/2)$ and set $D=d^2+R$.
If there are more than $3Dm$ edges, delete vertices of degree
below $D$. This costs at most $2Dm$ edges, so the remaining
graph has more than $Dm$ edges and at least $\sqrt m$ vertices.

On a graph of $k_0$ vertices with this minimum degree there is
a seed set of size at most $(R+1)k_0/d$ supplying at least $R$
neighbors to every vertex outside it. Indeed, choose $S$ maximizing
$$
            \sum_x\min(R,|N(x)\cap S|)-d|S|.
$$
Comparison with the empty set gives $d|S|\le Rk_0$. No new
vertex can touch more than $d$ undercovered vertices, by maximality.
Each undercovered vertex has at least $d^2$ neighbors outside
$S$. Double counting these incidences bounds their number by
$k_0/d$. Add them all to $S$. The complement now satisfies the
first forbidden requirement with $k\ge m^{1/4}$ and
$s\le\alpha k$, a contradiction.

## Counting injective four-site tests

Fix the lifts, field and four factor functions. Regard each
successful ordered tuple as an edge on its four labels. Keep its
ordering as data. A link at one label is the family of triples
formed by deleting that label from incident edges.

### Peeling off a label with a small matching

Fix $0<\rho<\min(1/64,\alpha/32)$ and choose a sufficiently
large constant integer $L$ after $\rho,R$. In any induced
subfamily on $h\ge\sqrt m$ labels, some link has no matching
of size $L$. Otherwise, at each label fix a matching of this size,
meaning triples disjoint from one another. At least a quarter
of them have the label in the same slot.

Sample the labels for a seed set independently at rate $\rho$.
Each chosen triple at a particular label is entirely selected
with probability $\rho^3$, independently over its matching.
Take $L$ so that the probability of fewer than $R$ selected
triples in the common slot is below $1/32$. This is possible
by the binomial variance bound. By Markov's inequality on both
counts, some outcome has at most $4\rho h$ seeds and at most
$h/4$ labels failing this test. At least $h/2$ labels outside
the seeds then have $R$ tests using distinct opposite pairs.
This violates the second forbidden requirement.

Repeatedly peel off a label with a small matching. A maximal
matching in its current link gives at most $3L$ labels meeting
every remaining incident edge. Record the directed pairs from
the removed label to this cover. Stop when fewer than $\sqrt m$
labels remain, accounting for at most $m^2$ final ordered tests.
There are at most $6Lm$ recorded pairs. Every earlier test
contains one of them.

For a recorded pair on opposite sides, freeze the two labels and
their slots. All factors except the remaining mixed determinant
are constants or functions of just one remaining label. The
single-edge result gives $O(m)$ choices per slot assignment.
This accounts for $O(m^2)$ tests.

### Recorded pairs on the same side

Consider tests with rows in a list $\mathcal P$ of $M\le Wm$
ordered pairs, using $W=12L$ to allow both orders of every
recorded row pair. Exchange sides for the recorded column pairs.
Choose a fixed constant $A_0$ sufficiently large after $W,\rho,R$.
Suppose more than $4A_0m^2$ tests have rows in $\mathcal P$.
On the individual column labels form a multigraph, one edge per
test, retaining both the ordered row pair and the order of the
columns. Delete vertices of degree below $2A_0m$. More than
$2A_0m^2$ tests remain on some $n_0$ columns. As there are at
most $Mn_0^2$ such tests, $n_0\gg\sqrt m$.

At each remaining column $y$ take its more popular slot. The
$d_y\ge A_0m$ incidences $(P,y')$ in that slot have no repeated
cell. Include columns in the seed set independently at rate
$\rho$. For each $y$ the number of incidences with $y'$ selected
has mean $\rho d_y$ and variance at most $\rho M d_y$ because
each partner has weight at most $M$. The probability of retaining
fewer than $\rho d_y/2$ is at most $4W/(\rho A_0)<1/64$.
By Markov on the two counts, take at most $4\rho n_0$ seed
columns such that all but at most $n_0/8$ columns meet this
lower bound.

For each of these good columns at least $\rho A_0m/(2n_0)$
distinct ordered row pairs now occur with a selected partner.
Select pairs from $\mathcal P$ independently at rate
$\rho\min(1,n_0/M)$. For each good column the mean number of
selected incident pairs with a selected partner is at least
$$
    \frac{\rho^2 A_0m}{2\max(n_0,M)}
             \ge \frac{\rho^2 A_0}{2W}.
$$
Choose $A_0$ so the last quantity exceeds $\max(4R,256)$.
By the binomial variance bound the probability of obtaining
fewer than $2R$ pairs is then below $1/64$. Thus we may keep
at most $4\rho n_0$ selected pairs while losing at most a
further $n_0/8$ good columns. Both endpoints of each selected
pair become seeds, giving at most $12\rho n_0$ seeds in total.

At least $n_0/2$ columns outside the seeds survive both tests.
Each has $R$ distinct unordered opposite pairs in successful
tests using only seeds in the other three slots. There are at
most two orders of a row pair. This contradicts the exclusion
since $12\rho n_0<\alpha n_0/2$ and $n_0/2\ge m^{1/4}$ for
large $m$. This proves the required $O(m^2)$ bound.

## What remains

For the original Paley test the determinant product on four
distinct labels has positive character on at least half of all
samples up to $O(1/m)$, by the fourth trace identity. For any
fixed polynomial height and degree bounds the probability of
explaining a sample by (2) is only $O(m^{-2})$ on those
distinct labels, even with arbitrary slot factors. A hypothetical
discrepancy can still lie in the complement. This proof does
not bound that signed complement.

The choice of $\beta$ matters. For example, on disjoint integer
intervals in $[1,3p^\epsilon]$ for $0<\epsilon<1$ and $H=1$, the edge
correction $q=[x,y]$ and trivial factors explain every pair as
soon as $\beta C>\epsilon$ and $p$ is sufficiently large. This
prevents raising the budget after fixing the restriction.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleySeedCompression.lean)
checks the deterministic seed lemma, several square-class and
ratio identities, the degree-weight inequality used in the
variance bound, and the charge for recorded pairs. The application
of Walsh's theorem, the counting of descriptions and the
probabilistic arguments are written deductions.
