# Recovering Paley products after independent multiplication

If we know only $W=R P(Z)$ and the multiplier $R$ is unknown,
how many ordered tuples $Z$ are needed to explain almost all
observations? The [first entropy bound](paley-product-fibers.md)
loses $H(R)/\ell$ by taking products of $\ell$ independent copies.
For polynomial-size supports the loss can be made constant, with
an exact formula for the best constant.

The reason for a list is already visible on a single edge. Let
the multiplier itself be the product from an independent edge.
Even if we recover both edges from the observation we do not
know which was the input. A product of several edges gives more
choices. The proof shows why copying entire connected components
is optimal. A multiplier that could consistently exchange just
one vertex of a component would produce many short walks with
partially overlapping labeled graphs. Such walks would reveal
more distinct labels than their endpoints can encode.

## Statement

Use the [same selection model](paley-product-fibers.md#statement)
over an odd prime field with $0<\epsilon\le1$, fixed $B,D>0$ and a
fixed simple bipartite graph $G$ with $d$ slots and no isolates.
Rows and columns come from disjoint restrictions of size
$m=\lceil p^\beta\rceil$ on each side. Take $\beta>0$ sufficiently
small after all fixed parameters. Write $\mathcal Z$ for the set
of ordered injective assignments, $M=|\mathcal Z|\sim m^d$, and
$Z$ for a uniform member. Suppose
$$
 z(u)^k=q_u\prod_i a_i(u_i)\prod_{ij\in E(G)}(u_i-u_j),
 \qquad u\in\mathcal Z.
$$
Edges point from rows to columns. The slot functions are nonzero
and arbitrary, $q_u$ belongs to a dictionary of at most $m^B$
nonzero values fixed before sampling, and $k$ is any common
positive integer. We assume the indicated roots exist and fix
one choice for each tuple. One can always take $k=1$.

Group the connected components into side-preserving isomorphism
types $i$ with multiplicities $h_i$ and sizes $d_i$ in vertices.
Let $g$ be the number of side-preserving automorphisms of $G$,
including permutations of equal components. Put
$$
 K= g \max_{\substack{k_i\in\mathbb Z_{\ge0}\\\sum d_i k_i\le D}}
                      \prod_i \binom{k_i+h_i}{h_i}.                  \tag{1}
$$

| Graph | List size $K$ |
|---|---|
| Edge | $\lfloor D/2\rfloor+1$ |
| Connected graph | $g(\lfloor D/d\rfloor+1)$ |
| Four-cycle | $4(\lfloor D/4\rfloor+1)$ |
| Matching of $\ell$ edges | $\ell!\binom{\ell+\lfloor D/2\rfloor}{\ell}$ |

There is a single selection preserving a prescribed bounded
kernel mean up to a power error, as in the earlier note. On it
the following holds simultaneously for all allowed choices and
every independent nonzero field multiplier $R$ supported on
$n\le m^D$ points. For some $c>0$ depending only on the fixed
parameters, a list of at most $K$ tuples per output $W=Rz(Z)$
misses with probability $O(m^{-c})$. In particular
$$
 \begin{aligned}
 H(Z\mid W)&\le\log K+O(m^{-c}\log m),\\
 H(W)-H(R)&\ge\log M-\log K-O(m^{-c}\log m),\\
 |\operatorname{supp}W|&\ge (1-O(m^{-c})) nM/K .
 \end{aligned}                                                     \tag{2}
$$
The constant $K$ is optimal. The result also holds on any
fixed positive-density subset of $\mathcal Z$, with constants
depending on its density. Uniform sharpness refers to the
full domain.

## Which short relations matter?

Fix a power of two $t>\max(1,D)$ and let $h=4t^2$. A relation
of length at most $h$ is an equality of products of values
$z(u)$ with at most $h$ terms in total, allowing repeats.
The signed edge count of a relation is the number of occurrences
of each actual labeled edge on the left minus those on the right.
We can remove $O(m^{d-\gamma})$ tuples, for a fixed $\gamma>0$,
so **every** surviving short relation has zero signed edge count.
The deleted set can depend on the chosen array.

Here are the details. Raise to the common $k$-th power. Mark
every actual edge with nonzero count in some relation. Write
$b=hd$, $\gamma=1/(10b^2)$. If there are at least $m^{2-\gamma}$
marked edges then at least $m^{1-\gamma}/2$ rows each have at
least $m^{1-\gamma}/2$ marked neighbors, by counting edges.

For each such row $x$, choose one witnessing relation per
marked neighbor. Its label support has size at most $b$ and
contains the neighbor. At most $b$ choices give the same
support. Keep one per support, pass to constant size and use
the [sunflower bound](paley-product-fibers.md#finding-many-comparisons).
This gives $\gg m^{(1-\gamma)/b}$ witnesses with the same
pairwise intersection, called the core. It contains $x$. Drop
the at most $b$ witnesses with marked neighbor in the core.
Fix the signs, tuple positions, repetitions, marked edge and
core roles by pigeonholing among boundedly many patterns.
The labels outside the core are disjoint lists of a fixed
length $r\ge1$, one list per witness.

If all those outside labels and their slot scalars are known
for a witness, it gives a known evaluation at its list of a
single rational function
$$
 F(T_1,\ldots,T_r)=C\prod_{j=1}^r\prod_{v\text{ in core}}
                                   (T_j-v)^{e_{jv}} .
$$
Indeed the core-only factors and scalars form one constant $C$.
The outside-only factors, outside scalars and all corrections
go on the known side. Signs from reorienting differences are
fixed by the pattern. The integers $e_{jv}$ are counts on
crossing edges. For the marked neighbor index $j$, $e_{jx}\ne0$.
This uses the single orientation on each actual pair.

Numerator and denominator have degree at most $a=h|E(G)|$.
Require invertibility of the degree-$2a$ evaluation matrices
on any $L_r=\binom{r+2a}{2a}$ disjoint lists, by the
[determinant argument](paley-product-fibers.md#cost-of-the-stronger-selection).
A choice of $L_r$ such evaluations determines $F$ by cross
multiplication. As a function of $T_j$ it has a zero or pole
at $x$. Distinct core labels give distinct factors. There are
at most $2a$ candidates for this label, without specifying any
of the core scalars or even the other core labels.

Independently sample sites at rate $m^{-2\gamma}$. Each target
has expected number of fully sampled outside lists at least
a constant times
$m^{(1-\gamma)/b-2\gamma b}$, a positive power. The trials for
a fixed target are independent. By the variance bound the
probability of fewer than $L_r$ successes tends to zero.
By averaging there is a sample of $O(m^{1-2\gamma})$ seeds
recovering $\gg m^{1-\gamma}$ targets outside it. This is
excluded by exactly the earlier counting principle. For $s$
seeds and $q$ recovered targets, the union bound is
$$
 (2m)^s p^{(d+1)s} m^{C_0 q}(p^\epsilon-m)^{-q}
$$
for fixed $C_0$ depending on $h,G,B$. Per target record the
slot pattern, seed positions in the bounded list of witnesses,
their corrections, the target position and a candidate index.
For $q\ge1$ and $s/q$ sufficiently small, choose $\beta$ so
that this is at most $p^{-2\epsilon q/3}$. Summing over $q,s$
costs $O(p^{-2\epsilon/3})$. The selection still preserves
the mean. Thus there are fewer than $m^{2-\gamma}$ marked
edges. Removing every tuple containing one proves the claim.

### Stronger deletion for a single edge

For an edge we can delete just $O(m)$ edges meeting all
nontrivial relations. Cancel identical terms first. Each
remaining label is an endpoint of an edge with nonzero count.
On any nonempty set of $N$ sites consider the graph of edges
in reduced relations entirely inside these sites. Some site
has bounded degree. Otherwise take one relation per neighbor
at every site and repeat the sunflower argument with a large
constant number of petals. Sample the $N$ sites at a small
constant rate $\rho$. With sufficiently many petals the failure
probability at each site is below $1/16$. We recover at least
$N/2$ targets from at most $4\rho N$ seeds for some sample,
contradicting the same exclusion. The argument also works for
a column target by absorbing signs. Peel the site and delete
its edges in surviving relations, down to the last site. This order is sharp by
normalizing a row to one.

## From short relations to a small list

Fix a set $S$ of $n\le m^D$ possible multipliers. Form a bipartite
multigraph with an incidence from $r\in S$ to $w=r z(u)$ for
each retained tuple $u$. Parallel incidences count separately.
For each output $w$, let $b_w$ denote its degree. We claim
$$
                   \sum_w(b_w-K)_+\le \eta n M,\qquad
                   \eta=m^{-\theta},                                \tag{3}
$$
for all large $m$. Take $\theta>0$ small enough that
$$
 t(1-\theta)>D,\qquad \lfloor D\rfloor+1-t\theta>D .
$$

If (3) fails, restrict to outputs of degree greater than $K$.
The incidence count exceeds $K$ times the number of these
outputs plus $\eta nM$. Repeatedly prune every left vertex
of degree at most $\eta M/2$ and every right vertex of degree
at most $K$. The displayed budget leaves a nonempty graph
in which all remaining degrees exceed their thresholds.

Start at a left vertex drawn proportionally to its remaining
degree. At each vertex choose a uniform remaining incidence,
independently given the vertex. Write $e_i$ for the forward
tuple and $f_i$ for the return tuple of step $i$. In stationarity
the reversed walk has the same law, interchanging the directions.
Two observations control this walk.

* Conditional on the forward past at a left vertex, specifying
  $s$ slots of the next forward tuple costs at most
  $C/(\eta m^s)$ in probability. At most $m^{d-s}$ tuples
  satisfy the specification. The same statement holds for
  the returns in reverse time.
* Two walks of at most $t^2$ steps with the same initial and
  terminal vertices have identical signed edge counts. Indeed
  the ratio of the endpoints is $\prod_i z(e_i)/z(f_i)$.
  Equating these ratios gives a relation of length at most $h$.
  Thus for each pair of endpoints there is a fixed list of
  $O_{t,G}(1)$ labels containing every endpoint of an edge
  with nonzero signed count.

## Counting components before the walk can hide them

Except with probability $O_{t,G}(1/(\eta m))$, all forward
tuples on a $t$-step walk are mutually disjoint, all return
tuples are mutually disjoint, and each new forward tuple avoids
all earlier returns. For the first and third claims expose in
forward order, using the one-slot bound. For the second expose
the walk backwards. The third condition matters because a
return could otherwise use a label before its first appearance
in a forward tuple.

At a given prefix call a forward component **intact** if no
return has touched any of its labels. Call it **unmatched** if
no return has reproduced it as an entire identical labeled
component. An intact component is unmatched. Two observations
handle the possibility of partial overlap.

1. An unmatched component contributes at least one of its
   forward labels to the support of the signed edge count.
   Otherwise the union of returns has exactly the original
   neighbors at all its vertices. Connectedness and disjointness
   within the returns force an identical component. An intact
   component contributes every vertex, since there are no isolates.
2. A partially touched component can never be reproduced by a
   later return, since the return tuples are mutually disjoint.

Stop if the intact components contain more than $D$ vertices.
Otherwise let $k_i$ count the intact components of type $i$
before the next step. Insert its forward tuple. Among the
return incidences at this output, at most
$$
               g\prod_i\binom{k_i+h_i}{h_i}\le K
$$
can be assembled entirely from the intact components and the
new forward tuple. For each choice of components there are $g$
orderings and for each tuple the output determines the returning
multiplier. A return outside this list reproduces fewer than
$\sum_i h_i$ forward components by observation 2. Thus it
increases the number of unmatched components by at least one.

Without conditioning on the good events, require a return
outside this list at each step until stopping. Stop imposing
the requirement if a prefix has already violated the disjointness
conditions. The conditional probability at each required choice
is at least $1/(K+1)$ by the right degree. Thus with probability
at least $(K+1)^{-t}-O_{t,G}(1/(\eta m))$ all the good events
hold and the requirement is met. Some prefix now reveals at
least $s=\lfloor D\rfloor+1$ distinct forward labels. Either
we stopped with enough intact vertices or we accumulated at
least $t$ unmatched components.

Fix the initial vertex. Guess the prefix length and terminal
vertex. There are boundedly many ways to place $s$ distinct
labels from the resulting fixed list in forward slots.
Group the prescriptions at each step and expose in order,
without conditioning on the terminal vertex. This bounds
the probability by
$$
                   O_{t,G}(n\eta^{-t}m^{-s})=o(1).
$$
The contradiction proves (3).

### How often can partial overlaps occur?

There is also a structural estimate for the walk which only
needs the left degree bound. Call a $t$-step block bad when
some label occurs in both directions in the block and is incident
to an edge with nonzero signed count there. Mark one such label.
Let $\zeta$ be the probability of a bad block in stationarity.
This event is invariant under reversal.

Run $t$ successive blocks. The probability that all are bad is
at least $\zeta^t$. To see this, double the number of blocks
at a time. Given the midpoint vertex, the two halves are
independent and the conditional probabilities that all their
blocks are bad agree by reversibility. Averaging the square
gives at least the square of the average. This is the reason
for choosing a power of two.

Except with probability $O_{t,G}(1/(\eta m))$, the forward
tuples in the entire walk have pairwise disjoint labels, and
the same holds separately for the return tuples. This follows
by exposing forwards in chronological order and returns in
reverse order, using the first observation. On this event
every mark is exclusive to its block, since it occurs once
in each direction there. Its net incident edge survives across
the whole walk.

Fix the initial vertex and guess the terminal vertex. For
all marks to belong to its fixed list, some forward tuple
in each block must hit the list. Sequential forward exposure
bounds this probability by $(C_{t,G}/(\eta m))^t$ for the fixed
list. We have not conditioned the walk on its terminal vertex.
Summing over terminal choices gives
$$
        \zeta^t\ll_{t,G}(\eta m)^{-1}+n(\eta m)^{-t}=o(1).
$$

Consequently, with probability $1-o(1)$ a single block has
disjoint forward tuples, disjoint return tuples and no partial
component intersection. Indeed every shared label must have
identical neighbor sets in the forward and return unions.
Every neighbor is then also shared. Propagating along edges
gives a whole common connected component.


## Arbitrary multiplier laws and sharpness

Restore the deleted tuples. This adds $O(n m^{d-\gamma})$
incidences. Thus the fraction of representations in excess of
$K$ is $O(m^{-c})$ for $c=\min(\theta,\gamma)$. The same proof
works with the original tuple domain replaced by a fixed
positive-density class, since the forward degree bound changes
by only a fixed factor.

Order the multipliers by probabilities $p_1\ge\cdots\ge p_n$,
setting $p_{n+1}=0$. At each output keep its first $K$
representations in this order, breaking ties consistently.
A tuple and an output determine the multiplier, so these are
distinct tuples. Let $a_i$ count the discarded representations
from multiplier $i$. On each prefix of size $j$ the retained
list is still optimal in cardinality, thus the same bound gives
$\sum_{i\le j}a_i\ll jm^{-c}M$. The weighted miss probability is
$$
 \frac1M\sum_i p_i a_i
 =\frac1M\sum_j (p_j-p_{j+1})\sum_{i\le j}a_i
 \ll m^{-c}.
$$
Encode the miss flag and allow any tuple on a miss. This gives
the conditional entropy estimate in (2). The second follows
from $H(W\mid Z)=H(R)$, and the support estimate counts retained
incidences for the uniform law on the same support.

For equality take $k=1$, all factors and corrections one, and
an optimizing vector $(k_i)$ in (1). Independently sample
$k_i$ extra copies of each type using uniform ordered injective
assignments to all the extra slots together. Let $R$ be their
product. Its support has size at most $m^{\sum_i d_i k_i}$.
With probability $1-O(m^{-1})$ the extra labels are disjoint
from the original ones. Given the union of labeled edges on
this event, the $K$ choices of the original tuple are equally
likely. Indeed each has the same number of orderings of the
complement. Since $W$ is a function of the union on this event,
$H(Z\mid W)\ge (1-O(m^{-1}))\log K$. Even a list of $K-1$
tuples misses with probability at least $(1-O(m^{-1}))/K$.

For support equality we may include the extra graph and the
union in the selection and require different edge sets to have
different unscaled products. For boundedly many slots this
costs a power-small failure probability. The difference of
two products of distinct multisets of directed linear factors
is a nonzero polynomial by unique factorization, and we use
the same sampling root bound. If $g'$ is the automorphism
count of the extra graph then
$n\sim m^{\sum d_i k_i}/g'$. The automorphism count of the
union is $g'K$. The overlapping assignments contribute at
most $O(m^{d+\sum d_i k_i-1})$ additional outputs. This proves
$|\operatorname{supp} W|\sim nM/K$, with empty products and
empty automorphism counts taken as one.

## Why this still leaves the quadratic character

Take $Q=\{1,\nu\}$ for any nonsquare $\nu$, $k=1$ and choose
$q_u$ so that every product is a square. The entire proof above
applies. Even the sharp equality construction can be placed
inside the squares. On each edge multiply the difference by
$\nu$ when it is a nonsquare. Use the product of these edge
corrections as the tuple correction, from the fixed dictionary
of powers $\nu^j$ for $0\le j\le |E(G)|$. Distinct edge sets
still give distinct products under the generic exclusion, now
including bounded powers of $\nu$ as possible proportionality
constants. The same component symmetry and counting apply.

This rules out deriving a bound on the designated sign from
sharpness of the list theorem. For actual uncorrected edges we
would need near-maximal growth with the multiplier uniform on
all nonzero squares. The selection exponent depends on $D$.
Taking $D$ large after choosing $\beta$ would reverse the
quantifiers. In fact a list covering even half the incidences
of a uniform input multiplier must satisfy
$K\ge nM/(2(p-1))$ by counting outputs. For the square subgroup
this already requires $K\ge M/4$.

## Proof status

[PaleyRelationDeletion.lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRelationDeletion.lean)
checks finite deletion from the induced degree condition, the
two-sided incidence pruning lemma and the midpoint inequality.
The [sunflower file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProductFibers.lean)
supplies the combinatorial sunflower theorem. The generic
selection, rational-function reconstruction, walk estimates,
sharp list theorem and entropy claims are written proofs.
The unrestricted prime-field discrepancy problem remains open.
