# Routing a square-class witness through a random walk

The [marked path argument](paley-marked-paths.md) bounds successful
four-site tests using a prescribed pattern of short paths. What if
we let the length depend on how much saving we want? Long paths
create vertices of degree two in the graph of pairs. In the graph
of **determinants**, each such vertex becomes two labels of degree
four. These cost no negative boundary coefficient, provided the
height of each new site is controlled. A walk gives a way to
control these heights and to find disjoint paths at the same time.

The arithmetic input throughout is the rational, truncated
[Theorem A of the Vojta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex).
We assume that result. The proof below is conditional.

## Claims at a prescribed prime

Fix $\epsilon,B,C>0$, $0<\eta<1/2$ and a finite collection of simple
bipartite graphs $G$. Use the [generic selection](paley-packed-fields.md#uniformity-and-the-sample-size)
on any two sets of size at least $p^\epsilon$, with $\beta>0$
sufficiently small for these parameters. We retain the normalized
absolute bias up to $O(p^{-\epsilon/2})$. Write $m=\lceil p^\beta\rceil$
for each selected side.

Choose arbitrary rational projective lifts with the prescribed
reductions, a number field $K$ of degree at most $m^B$, a twist
$c\in K^\times$ and for each vertex a function $a_v$ of its label
with values in $K^\times$. Draw all labels independently and
uniformly from their respective sides. Call a sample successful if
$$
  c q \prod_v a_v(x_v)\prod_{uv\in E(G)}[x_u,x_v]\in K^{\times2}
       \quad\text{for some }q\in\mathbb Q^\times,\quad
                 \operatorname{sf}(q)\le m^C.                         \tag{1}
$$
Here $[x_u,x_v]$ is a determinant ordered from row to column and
$\operatorname{sf}$ multiplies the primes of odd valuation. The
selection works for all fixed choices above, without a height bound.
Only $q$ may depend on the entire sample.

| Success event | Upper bound on probability |
|---|---:|
| A single edge | $O(m^{-1/2+\eta})$ |
| At least two edges | $O(m^{-1+\eta})$ |
| Four-cycle with four distinct labels | $O(m^{-2+\eta})$ |
| Four-cycle, allowing repetitions | $2/m-1/m^2+O(m^{-2+\eta})$ |
| Any longer even cycle, allowing repetitions | $O(m^{-2+\eta})$ |
| Graph containing a cycle, requiring all labels distinct | $O(m^{-2+\eta})$ |

The probabilities for distinct labels include the distinctness
event. For the four-cycle with trivial factors and twist, repeated
sites always succeed. Thus the first two terms in the bound with
replacement have an exact explanation.

## Routing lemma

Let a finite undirected graph have at most $2m^t$ vertices, each
carrying a tuple of $t\ge2$ distinct labels. Assume it has an edge,
and at every nonisolated vertex $u$, for each label $z$,
$$
 \#\{v\sim u:z\in v\}/\deg u\le m^{-\gamma}                           \tag{2}
$$
for some fixed $\gamma>0$. Different labels are assigned distinct
rational projective points. For all sufficiently large $m$ there
is a subdivision of $K_{4,4}$ whose vertices use pairwise disjoint
labels. All sixteen paths have length between $\max(3,t)$ and a
constant depending only on $t,\gamma$. After normalizing three
of the $8t$ core labels, the sum $h_a$ of all moving logarithmic
heights and the corresponding sum $h_c$ for the core satisfy
$$
                         h_a\le L_0 h_c+O(1)                         \tag{3}
$$
with a uniform constant. The eight core vertices are the original
vertices of the subdivided graph.

### A walk with no forced internal labels

Use stationary simple random walk $X_0,X_1,\dots$ on the nonisolated
vertices, with stationary probabilities proportional to degree.
Write $h_s=H(X_s\mid X_0)$ in natural units. Stationarity and data
processing make $h_s$ nondecreasing, and $h_s\le\log(2m^t)$. For
some bounded integer $r>2t+20$,
$$
               h_{4r}-h_{\lfloor r/2\rfloor}\le(\gamma/1000)\log m .
$$
Indeed start at a fixed even integer and multiply by eight at
each step. These increments telescope, so a fixed number of trials
larger than $1000(t+1)/\gamma$ suffices.

On a walk of length $4r$ call the following pairs eligible, together
with their time reversals.
$$
                 0\le i\le2r+3,\qquad 4r-3\le j\le4r.
$$
For each eligible pair and each pair of endpoint values prescribe
a list of at most $L=100rt$ labels. With positive probability
all tuple labels along the walk are distinct and **every** eligible
subpath avoids its assigned list internally.

The chance of any label collision is $O_{r,t}(m^{-\gamma})$ by (2).
Fix $j$ near the right end. For a hit at $i<k\le3r$, compare the
joint law of the prefix through $3r$ and $X_j$ with the law obtained
by resampling $X_j$ independently of the rest of the prefix given
$X_0$. The relative entropy is
$$
 I(X_j;X_1,\dots,X_{3r}\mid X_0)=h_j-h_{j-3r}.
$$
In the comparison law the probability of **any** of these hits
for this $j$ is $O_{r,t,L}(m^{-\gamma})$. Indeed one can reveal
$X_j$ at the start, and every next step still satisfies (2).

For hits at $3r<k<j$, make the prefix through $2r+3$ independent
of the segment from $3r$ to $j$ given $X_j$. The relative entropy
is the conditional mutual information between those two blocks
given $X_j$. By the Markov property in reverse time this equals
$$
       h_{j-(2r+3)}-h_{3r-(2r+3)} .
$$
Reveal the resampled prefix and run from $X_j$ backwards. Reversibility
gives the same probability bound in the comparison law. Both entropy
costs are at most $(\gamma/1000)\log m$.

For any such event $E$ with actual and comparison laws $P,Q$, put
$T=(\gamma/2)\log m$. Then $Q(E)e^T\le1$ for large $m$. Apply
$\log u\le u-1$ to $u=Q(x)e^{T\mathbf1_E(x)}/P(x)$ on the support
of $P$ and sum with weights $P(x)$. This gives
$$
                T P(E)\le D(P\Vert Q)+1,\qquad P(E)<1/100.
$$
The comparison law is positive throughout that support. There
are four choices of $j$, two portions, and two time orientations.
These sixteen bounds and the collision bound leave positive
probability.

Start with the finite family of walks using distinct labels.
Whenever all remaining walks with a particular eligible position
pair and endpoint values meet some list of size at most $L$ on
the interior of that subpath, remove that nonempty class of walks
and record the list for this specification. Each specification
can be removed at most once. If all walks disappeared, the
recorded lists would contradict the preceding estimate. In the
surviving family, each occurring specification has an internal
route avoiding any prescribed $L$ labels.

### Bounding heights without a height cutoff

Among four-consecutive-position windows of surviving walks,
maximize the height $H$ of any ordered cross-ratio of four distinct
labels in a window. Use that window as four core vertices. Take
the four positions at the far end of the same walk for the other
four. For a window starting at or before $2r$ use the right end,
otherwise the left end. Every cross-group pair is eligible. Route
the paths greedily, avoiding all core and earlier internal labels.
The choice of $L$ suffices since the total used is at most
$(8+16\cdot4r)t$. The lengths are between $2r-6$ and $4r$.

Normalize three labels of the maximizing cross-ratio, so $H\le h_c$.
On any routed path temporarily normalize three labels in its first
two tuples. In this temporary chart all other labels of those two
tuples have height at most $H$. Each new tuple can be measured
against three labels in the preceding two tuples, since $t\ge2$.
The height in this local chart is at most $H$ by the window
maximum. The three-point projectivity formula bounds the height
back in the temporary chart by this height plus a constant times
the heights of the three known labels, plus $O(1)$. Induction
along the bounded path gives $O_{r,t}(H+1)$ for every temporary
height. To change back to the core chart use three labels from
the **two endpoint tuples**, whose heights are controlled in both
charts. This proves (3).

## Arithmetic obstruction to a routed family of tests

Apply the lemma to a bipartite graph between ordered injective
$t$-tuples of rows and of columns. Edges are successful tests (1)
for a fixed $2t$-cycle on the slots. For $t=2$ this is a four-site
test. Replace each step of the subdivision by the actual determinant
edges of its cycle. All core labels now have degree eight, and
all internal labels have degree four. The number of steps of the
subdivision is even, by summing the even degrees on one side of
the bipartition. Multiplication of the successful tests cancels
the twist and each vertex factor modulo squares in $K$. A vertex
can occur in different steps but uses the same slot factors.

Let $F_W$ be the actual determinant product. If the correction
exponent was $C_0$, the resulting relation places the rational
class of $q_W F_W$ in the field kernel, with
$\operatorname{sf}(q_W)\le m^{64rC_0}$.

### The boundary calculation

On the [diagonal compactification](paley-four-odd.md#the-boundary-coefficients)
write $D$ for the reduced odd boundary of $F_W$ and $A_c,A_a$ for
the sums of the moving core and all moving coordinate hyperplanes.
Assign weight $1/2$ to every actual edge and subtract $2/(8t-1)$
on every unordered pair of core labels. This gives weighted degree
two everywhere, representing the anticanonical class before blowups.
For a cluster $I$ write $e(I)$ for the induced edge count and $W(I)$
for the sum of weights crossing the cut. Its coefficient in
$K_X+D/2$ is
$$
                 W(I)/2-2+(e(I)\bmod2)/2.                            \tag{4}
$$
This is invariant under complement by even degrees and even total
edge count. Orient the cut so that $h$, the number of selected
core labels, is at most $4t$.

Across a cycle step whose two tuples contain $a,b$ selected labels,
half the actual cut size is at least $|a-b|$ by degree two.
A nonconstant step also costs at least one by connectivity.
Thus a path with endpoint counts $a,b$ costs at least
$\min(a+b,2t-a-b)$ before the core subtraction. Indeed, if it
meets an empty or full tuple, sum the changes in counts. Otherwise
all steps cost at least one and the length is at least $t$.
The minimum is at least $a+b-2ab/t$.

The product of the two groups' selected core counts is at most
$h^2/4$. Summing over the sixteen paths and subtracting the
core-pair adjustment gives
$$
 W(I)\ge4h-h^2/(2t)-2h(8t-h)/(8t-1)
       =\frac{h(8t-h)(4t-1)}{2t(8t-1)}.
$$
For $3\le h\le4t$ this is at least $4+4/(8t-1)$, by substitution
at three and monotonicity. For $h=2$ use $a+b\le2\le t$ on each
path to omit the quadratic loss and obtain the same conclusion.

For $h=0,1$ consider runs of nonempty internal tuples. Between
empty endpoints a run containing a full tuple costs at least $2t$.
A run of partial tuples costs at least the two endpoint counts
of the run plus one per internal step. Hence when $h=0$ and
$|I|\ge2$, cost below four requires two adjacent singletons
joined by an edge. Their cost is three and $e(I)$ is odd.

For $h=1$ the core singleton alone gives $W=2$. A path from the
singleton to an empty endpoint ordinarily costs one. If it has
any nonempty internal tuple it costs at least two, and at least
three if it reaches a full tuple. Cost two requires just a
singleton next to the selected core label and adjacent to it by
an actual edge. An additional run elsewhere costs at least two.
Thus if the extra cost is just one, $e(I)$ is odd again. This
handles every cluster with at least two labels on each side.

Consequently (4) is nonnegative and is at least $2/(8t-1)$ when
both sides have at least two core labels. The representative of
$A_c$ assigning weight $1/(8t-1)$ to every core pair costs at
most $4t$ per cluster, and zero on clusters with at most one
core label. The actual cluster contains at most one of the three
fixed core labels. Therefore
$$
              K_X+D/2-A_c/(64t^2)
$$
is rationally equivalent to an effective divisor.

### Product counting

Take $\kappa=1/(64t^2)$. As in the [packing argument](paley-packed-fields.md#an-exclusion-for-disjoint-copies),
apply truncated Vojta on products of $j\le2l$ copies of one shape
with the external sum of the big bundles $A_a$ and tolerance
$\kappa/(2L_0)$. Equation (3) gives
$$
 \log\operatorname{sf}\Big(\prod_i F_{W_i}\Big)
             \ge \kappa\sum_i h_{c,i}-O(1)
$$
off the fixed exceptional locus. The number of possible shapes,
orderings and normalizations is bounded in terms of $t,\gamma$.
For disjoint copies the normalization maps are jointly dominant.
Include all their exceptional polynomials in the selection. Take
coefficient height $M=\lceil m^a\rceil$ with
$a\kappa(8t-3)>64rC_0$ for every allowed length parameter and
correction exponent. Each moving normalized core label has height
at least $\log(M/4)$, as in the [four-site height tests](paley-odd-boundary.md#excluding-all-exceptional-configurations-at-once).
Only then choose $\beta$ sufficiently small.

For every shape, disjoint copies have independent corrected classes
up to relations of length $2l$. By the subset-product injection,
a packing has size $O_l(m^{B/l})$ per shape.

On the other hand a graph satisfying (2) supplies
$\gg m^{\gamma/2}$ disjoint witnesses. After removing the labels
of earlier witnesses, as long as fewer than $m^{\gamma/2}$ labels
have been deleted, each vertex outside them loses at most an
$m^{-\gamma/2}$ fraction of its neighbors. Some nonisolated vertex
survives, since even in an original neighborhood the deleted
labels cannot cover all choices. Use the routing lemma with
$\gamma/2$ throughout. Each witness uses a bounded number of
labels. Choosing $l>2B/\gamma$ therefore rules out **every**
nonempty subgraph satisfying (2).

## From paths to counts

The same obstruction works when every step carries a full
$K_{t,t}$ product with even $t$, using its spanning cycle just
for the weights. Take the odd boundary of the full product.
All degrees and the total edge count stay even, so the parity
correction in (4) is still invariant under complement. With at
least two core labels on each side the proof never needed that
correction. In the two remaining cases it was needed only for a
pair joined by a cycle edge. Such a pair still has one induced edge.

For either kind of test let $N$ be the number of successful edges
on injective tuples. Let $s_u$ be the maximum number of neighbors
of $u$ containing a given label, maximized separately at each $u$.
The obstruction gives
$$
                          N\le m^\gamma\sum_u s_u .                  \tag{5}
$$
Otherwise repeatedly delete vertices of current positive degree
less than $m^\gamma s_u$, using the original $s_u$. Fewer than
$N$ edges disappear. The remainder satisfies (2), a contradiction.

### A collision inequality

Work in $K^\times/K^{\times2}$ and write $S_D$ for the image of
the rational corrections at exponent $D$. Thus
$S_D S_D\subseteq S_{2D}$. For independent finite samples $Y,Z$
and any subevent $E$ of $f(Y)g(Z)\in c S_D$, let $d_Y,d_Z$ be
its degrees, normalized with respect to the opposite probability
measure. Write $P_Y,P_Z$ for the probabilities of
$f(Y)f(Y')\in S_{2D}$ and $g(Z)g(Z')\in S_{2D}$ using independent
copies. Then
$$
 \Pr(E)^2\le
 \mathbb E\big[\mathbf1_E d_Y/d_Z\big]\,
 \mathbb E\big[\mathbf1_E d_Z/d_Y\big]\le P_Z P_Y .                  \tag{6}
$$
The ratios are used only on edges. The first inequality is Cauchy.
For the second, fix $Z$. At each incident $Y$ all its $Z'$-neighbors
collide with $Z$. Thus $d_Y$ is bounded by the collision probability
conditional on $Z$. Averaging over incident $Y$ accounts for $d_Z$
in the denominator. Exchange the roles for the other factor.
If only half the neighbors are guaranteed to give an allowed
collision, a factor two suffices in the corresponding estimate.

### Sharp leading term on complete even grids

For $K_{2s,2s}$ let $P_s(C)$ be the supremum of the probability
in (1) and $B_s(C)$ its counterpart requiring nonempty
odd-multiplicity supports on **both** sides. Lifts, field, twist
and vertex functions may all vary in the supremum. Set $P_0=1$.
We prove
$$
 B_s(C)\ll m^{-s-1+\eta},\qquad
 P_s(C)\le 2(2s-1)!!\,m^{-s}+O(m^{-s-1+\eta}).                       \tag{7}
$$
For the second inequality a side with empty odd support consists
of pairs. The configurations with exactly $s$ different labels
give $(2s-1)!!\,m^{-s}+O_s(m^{-s-1})$ in probability, and all
other paired configurations have probability $O_s(m^{-s-1})$.
For trivial factors and twist the leading term is attained.

Put $t=2s$. Fix an injective row tuple $u$ and prescribe the most
popular column label at a given slot. Divide the remaining column
slots into $Y,Z$ of sizes $s-1,s$. Keep injectivity and success as
an incidence graph on these samples. With the row tuple and one
column fixed, the remaining determinant product and factors split
as $f_u(Y)g_u(Z)$ times a constant. The two functions are independent
of the prescribed column label.

Delete $Y$-vertices with at most $2(s!)$ neighbors. This costs
$O_s(m^{-s})$ in normalized mass. On each remaining edge at
least half the neighbors of $Y$ have a different underlying set
from $Z$. Apply (6) with this extra requirement in the $Z$ collision.
Averaged over the uniform row tuple with its injectivity indicator,
the $Z$ collision costs at most $B_s(2C)$. Indeed the two $Z$
sets are distinct and the combined odd support is nonempty.
The $Y$ collision costs at most $P_{s-1}(2C)$ by freezing two
row positions and absorbing their determinants into column
factors. The slot functions are fixed across the row tuples.
Averaging the square root by Cauchy, summing over the bounded
number of slots and exchanging sides gives
$$
 \frac{\sum_u s_u}{m^{4s}}
   \ll_s m^{-1}\left(m^{-s}+\sqrt{P_{s-1}(2C)B_s(2C)}\right).
$$
The factor $m^{-1}$ is the probability of the prescribed label
in its slot. No sum over its possible values is needed.

If a tuple has a repeated site, impose one specified equality,
at cost $1/m$, and remove those two positions. On the other
side remove two positions preserving nonempty odd support, a
repeated pair if possible and otherwise any two. Freeze the
removed positions and absorb their contributions. For $s\ge2$
this costs $O_s(m^{-1} B_{s-1}(C))$ in total by summing over
positions. For $s=1$ repetitions are impossible in $B_1$.

Combine these bounds with (5). Induct on $s$ with the preceding
level taken at loss $\eta/4$. Set $T_s(C)=m^{s+1} B_s(C)$ and
$\gamma=\eta/4$. We obtain
$$
                  T_s(C)\ll m^{\eta/4}(1+\sqrt{T_s(2C)}).
$$
After $k$ iterations, using $T_s(2^k C)\le m^{s+1}$, the exponent
is at most $\eta/2+(s+1)/2^k$. Choose $k$ sufficiently large.
This proves (7) with a finite set of exponents chosen **before**
the generic restriction. For $s=1$ the empty-support union has
probability exactly $2/m-1/m^2$.

The exponent on $B_s$ is sharp up to the stated loss. Fix distinct
rows $a,b$ and give each column factor the value $[a,y][b,y]$.
With trivial remaining factors, require $s-1$ specified row pairs
to agree and the two remaining rows to equal $a,b$ respectively.
This costs $m^{-s-1}$ and makes the product square. The columns
have nonempty odd support with probability $1-O_s(m^{-s})$.

### Single edges and longer cycles

For a single edge let $e$ count successes in the $m$ by $m$ grid.
Each complete four-cycle of successes is a successful untwisted
four-site test at exponent $4C$, by multiplying the four relations.
If $e\ge4m^{3/2}$ then at least a constant times $e^4/m^4$
ordered distinct four-cycles occur. Indeed the sum $A$ of the
common-neighbor counts over ordered distinct rows is at least
$e^2/m-e$ by Cauchy. A second application gives at least
$A^2/m^2-A$ distinct four-cycles. By (7) with $s=1$ there are
$O(m^{2+\eta})$, proving the claimed single-edge estimate.

In a simple bipartite graph with at least two edges, choose two
nonisolated vertices on one side. Freeze all others and apply
(6) to the two vertex variables, bounding the geometric mean
by the arithmetic mean. For a vertex of degree at least two,
the self-collision averaged over the remaining labels is bounded
by the four-site probability. Freeze all but two neighbors and
absorb the remaining factors into the two copies of the vertex.
For a vertex of degree one, the self-collision requires
$$
                     a(x)a(x')[x,y][x',y]\in S_{2C}.
$$
For $x\ne x'$ let $d_{x,x'}$ count such $y$. Two distinct choices
give a successful untwisted four-site test at exponent $4C$.
Thus $\sum_{x\ne x'}d_{x,x'}(d_{x,x'}-1)\ll m^{2+\eta}$.
Cauchy gives $\sum_{x\ne x'}d_{x,x'}\ll m^{2+\eta/2}$.
Restoring the diagonal and dividing by $m^3$ proves the asserted
bound for at least two edges.

For a $2t$-cycle with $t\ge3$, apply (5) to injective tuples.
Fix the most popular label in one slot as before. Apply (6) to
two of the remaining slots after fixing the others, relaxing
injectivity for this upper bound. Both self-collisions depend
only on the opposite tuple and the indicated slot functions.
Each costs $O(1/m)$ by the four-site estimate after averaging
over the opposite tuple. Again the most popular label can vary
with that tuple, since it disappears from the collision bounds.
Hence $\sum_u s_u\ll_t m^{2t-2}$. Equation (5) gives the asserted
bound with $\gamma=\eta$.

A specified repeat on one side costs $1/m$. Identifying those
two vertices and cancelling doubled edges modulo squares leaves
a simple bipartite graph with at least two edges. The preceding
bound for such graphs handles all repetitions by a union bound.
Finally, any graph containing a cycle has a shortest cycle with
no chord. Fix the variables outside that cycle, absorbing all
other terms into its twist and vertex functions. Requiring all
labels distinct in the original graph implies distinctness on
the cycle, as required.

## Implication at the original prime

For any $L$ fixed explanations, each with its own lifts, field,
twist and slot functions, remove every injective four-site sample
explained by any one of them. For the Paley matrix write $\delta$
for the absolute bias on the restriction, and $R$ for the remaining
injective samples. The signed fourth trace and (7) give
$$
 \delta^4\le\mathbb E\,\mathbf1_R\chi_p(F)
              +2/m+O(Lm^{-2+\eta}).
$$
Thus the bias survives removing even $m^{2-2\eta}$ explanations,
in the sense of a power-small additive error in this inequality.
The signs are unchanged by all projective rescalings of the lifts.
At the designated prime the quadratic character has a kernel of
index two. It can kill arbitrarily many independent rational
classes, so the field-packing bound supplies no contradiction
there. Bounding the remaining signed average is the open step.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyWalkWitness.lean)
checks the entropy increment and change-of-measure inequalities,
the union arithmetic, path and core cut inequalities and a
common-neighbor estimate. The routing lemma, divisor calculation,
asymptotic counting and uses of the external theorem are written
arguments.
