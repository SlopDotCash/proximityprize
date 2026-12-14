# Multiplicity of products in the original prime field

The [anchor method](paley-seed-compression.md) counts rational
square-class coincidences under a height bound. There is a
different coincidence that can be tested **in the prime field**.
Even after unrestricted rescaling at each vertex, can a few field
values represent most products of differences?

For all but $O(m^{d-1})$ of the roughly $m^d$ ordered samples
on a suitable restriction, a product determines the entire set
of labeled edges. See [the sharp bound](#determining-the-entire-labeled-graph)
below. We first give an elementary tail estimate with an explicit
range of sampling exponents. Both results apply to every
fixed simple bipartite pattern without isolated vertices. For a
matching it gives almost maximal entropy gain in multiplication
by a modular root, even on a dense set of edges selected by their
quadratic sign.

## Statement

Fix $0<\epsilon\le1$, $B>0$, an integer $d_0\ge2$ and sufficiently small
fixed $\beta>0$ depending only on these parameters. Put
$m=\lceil p^\beta\rceil$. Let $A,B_0\subseteq\mathbb F_p$ be arbitrary
sets of sizes at least $p^\epsilon$. Before sampling, fix any set
$Q\subseteq\mathbb F_p^\times$ of size at most $m^B$. It can, for
example, be a set of residues of small fractions. One can include
all members of all subgroups of order at most $m^b$ at cost
$O(m^{2b})$ by taking the union of the roots of $X^k-1$.

We can select disjoint $U\subseteq A,V\subseteq B_0$ of size $m$ per
side. The selection preserves the absolute normalized sum of a
prescribed real kernel of modulus at most one up to an additive
$O(p^{-\epsilon/2})$ loss. The following bounds hold on the
**same** selection, simultaneously for

* every simple bipartite graph $G$ with $2\le d\le d_0$ labeled
  slots, all of positive degree,
* arbitrary functions $a_i$ on the corresponding side taking
  nonzero field values, one per slot,
* arbitrary choices $q_z\in Q$ depending on the entire tuple.

Use ordered injective tuples $z$ from the prescribed sides. Write
$$
 P(z)=q_z\prod_i a_i(z_i)\prod_{ij\in E(G)}(z_i-z_j),
 \qquad M(z)=\#\{w:P(w)=P(z)\},
$$
with each edge directed from the row side to the column side.
For uniform $z$, and every $T\ge1$,
$$
                 \Pr(M(z)\ge T)\ll_{\epsilon,d_0} T^{-1/(4d^2)}.              \tag{1}
$$
The threshold for sufficiently large $p$ may depend on all fixed
parameters. In particular
$$
      \mathbb E\log M(z)=O_{\epsilon,d_0}(1),\qquad
      H(P(z))=d\log m-O_{\epsilon,d_0}(1).                                    \tag{2}
$$
The entropy is in natural units. To see (2), integrate (1) at
$T=e^u$ over $u\ge0$ and use the uniform law conditional on
each fiber.

## What the selection excludes

Choose a small fixed $\alpha>0$. We will exclude the following
configuration of $k\ge m^{1/2}$ distinct target labels with at most
$\alpha k$ additional labels called seeds. Fix $G$ and the slot
functions. For each target $x$ there are two identities
$$
                  P(z)=P(w),\qquad P(z')=P(w').                      \tag{3}
$$
In both $z,z'$ the target occurs in the same slot $i$. All other
labels in (3), including all of $w,w'$, are seeds. The partners
of slot $i$ in the two primary tuples are disjoint. No disjointness
between different targets' seed lists is required.

Indeed, specify the seed labels, their positions and the values
of every slot function on them. In (3) all quantities except
$x,a_i(x)$ are now known once we choose the positions of the
four tuples and their four corrections. This gives
$$
        a_i(x)\prod_{y\in Y}(x-y)=c,\qquad
        a_i(x)\prod_{y'\in Y'}(x-y')=c',
$$
where $c,c'$ are known and nonzero, absorbing the sign for a column
target. The sets $Y,Y'$ are nonempty and disjoint. Eliminating the
scalar gives a polynomial of degree at most $d-1$, nonzero by
evaluation at any element of $Y$. Thus there are at most $d-1$
choices for $x$. This is the reason to require positive degrees.

Sample both sides independently without replacement. If $s$ seeds
are used, the global data cost at most $(2m)^s p^{(d+1)s}$ choices
times a bounded number of patterns. The seed values need to be
recorded only once even for completely arbitrary functions.
Each target needs at most $d^2(2m)^{4d+1}m^{4B}$ choices, including
its position, slot, corrections and root index. Choose
$\alpha<\epsilon/(16(d_0+2))$ and then
$\beta<\epsilon/(32(4d_0+4B+3))$. For large $p$ the total count
for given $k,s$ is at most $p^{\epsilon k/2}$. Each specification
of the target positions and values has probability at most
$(p^\epsilon-m)^{-k}$. Summing gives failure probability smaller
than any fixed negative power of $p$.

The probability of an intersection between the sides is at most
$m^2 p^{-\epsilon}$. Orient the given kernel by the sign of its
mean. Its expected sample mean before conditioning is the original
mean. Conditioning on both good events costs $O(p^{-\epsilon/2})$
since the kernel is bounded. Choose a sample attaining at least
this conditional mean.

## Finding many comparisons

Here is the elementary sunflower bound we use. In a family of
more than $d!k^d$ distinct $d$-sets, one can find $k+1$ whose
pairwise intersections are all the same set, called the core.
The parts outside the core are the petals. For the proof use
induction on $d$, starting with the empty set. If there are
$k+1$ disjoint members we are done. Otherwise the union of a
maximal disjoint family has size at most $dk$ and meets every
member. Some element lies in more than $(d-1)!k^{d-1}$ members.
Remove it, apply induction and put the element back into the
core.

Assume $T$ exceeds a sufficiently large constant and $T\le m^d$,
as the other cases in (1) are immediate. In each fiber of size
at least $T$, repeatedly take a sunflower of $k+1$ distinct
supports and retain one tuple on each of these supports, removing
the retained tuples from further consideration. Use
$$
 k=\left\lfloor (T/(2(d!)^2))^{1/d}\right\rfloor,\qquad
 \rho=k^{-1/(2d)},\qquad \tau=\sqrt\rho .
$$
Each support carries at most $d!$ ordered tuples. Thus at most
$(d!)^2 k^d\le T/2$ tuples remain uncovered in any such fiber.
All petals are nonempty because the sets have equal size and
are different.

In every retained tuple mark one position in its petal. Within
its sunflower this label is absent from every other tuple.
Suppose that more than $8d\tau m^d$ tuples have multiplicity
at least $T$. Then some fixed slot $i$ is marked in more than
$4\tau m^d$ retained tuples. Use only those as primary tuples.

**First seed sample.** Select sites independently at rate $\rho$.
For a given primary tuple the probability that none of the $k$
other petals in its sunflower is fully selected is at most
$$
                   (1-\rho^d)^k\le e^{-\sqrt k}.
$$
The petals are disjoint, and we have made no requirement yet on
the core. By Markov's inequality there is a first sample of size
at most $8\rho m$ where at least half the primary tuples have
another petal entirely selected. Fix one such alternative tuple
for each surviving primary tuple.

At least $\tau m$ target labels at position $i$ each occur in
at least $\tau m^{d-1}$ surviving primary tuples. Indeed the
others together contribute at most $\tau m^d$, and one label
contributes at most $m^{d-1}$. For each such target fix a
collection of its primary tuples disjoint outside the target.
Greedy packing supplies at least
$\tau m/(d-1)^2$ of them. Each choice rules out at most
$(d-1)^2m^{d-2}$ tuples by shared labels in the remaining slots.

**Second seed sample.** Independently select sites again at rate
$\rho$. For each chosen target, the number of its packed tuples
with all other labels selected has mean at least
$$
  \frac{m\rho^{d-1/2}}{(d-1)^2}\ge
       \frac{m^{1/2+1/(4d)}}{(d-1)^2},
$$
since $k\le m$. These trials are independent for a fixed target,
so the variance is at most the mean. For large $m$ the chance
of obtaining fewer than two tuples is less than $1/16$ per
target. By Markov there is a second sample of size at most
$8\rho m$ for which at least half the chosen targets have two
such tuples.

Take the union of the two samples and discard targets in that
union. For sufficiently large $T$ we still have at least
$\tau m/4\ge m^{1/2}$ targets, and at most $16\rho m$ seeds,
fewer than $\alpha$ times the number of targets. The second sample
supplies all labels in each primary tuple other than its target,
including every core label. The first sample supplies the rest of
its alternative. The two primary tuples have disjoint partners.
This is precisely (3), which the selection excludes. Since
$\tau\ll_d T^{-1/(4d^2)}$ and the number of injective tuples is
asymptotic to $m^d$, this proves (1).

## Determining the entire labeled graph

For a possibly smaller fixed $\beta$ we get the following sharper
statement. Write $E_z$ for the set of ordered pairs of actual labels
on the edges of $G$ in tuple $z$. Then
$$
 \#\{z:\ \exists w,\ P(w)=P(z),\ E_w\ne E_z\}
                  \ll_{\epsilon,d_0} m^{d-1}.                       \tag{4}
$$
In particular, off the exceptional set there are at most
$g=|\operatorname{Aut}_{\rm bip}(G)|$ preimages. Indeed the
edges recover every label since there are no isolated slots.
Two orderings with the same labeled edges induce a side-preserving
automorphism of the slots. Slot functions and corrections need
not respect those automorphisms.

We give an independent proof of (4). The problem with just taking
pairs of tuples in a fiber is that the second tuple may reuse the
first target, or may always bring the same new unknown label with
it. We handle these two cases by different tests.

### Two recovery tests

Call one equality of two products a witness. In the first test
all labels except the target $x$ are seeds. Fix the slots in
which $x$ occurs in the two tuples, allowing it to be absent in
one. Cancel common neighbors if $x$ occurs in both. Assume the
remaining neighbor sets differ. After choosing the orientation
and absorbing column signs, the equation has the form
$$
 c\prod_{u\in I_e}(x-u)=D_e\prod_{v\in J_e}(x-v),                     \tag{5}
$$
where $D_e$ is known from the seeds and corrections and $c$
is a nonzero unknown scalar common to all witnesses of these
roles. The sets $I_e,J_e$ are disjoint and at least one is
nonempty. Two witnesses with disjoint remaining neighbor supports
determine $x$ up to at most $2d$ choices. Eliminate $c$ and
evaluate the cross product difference at a neighbor private to
one of the two sides. This gives a nonzero polynomial.

For the second test, $x,w$ are distinct unknowns exclusive to
opposite tuples. Use the same slots for them across witnesses.
Both have nonempty neighbor sets. Enumerate the union of their
neighbors as $u_1,\ldots,u_r$ in each witness, with a fixed
pattern $I,J\subseteq [r]$ of indices. We allow any overlap.
The equations are now
$$
 c\prod_{i\in I}(x-u_i)=D_e\prod_{j\in J}(w-u_j).                    \tag{6}
$$
Use $L_r=\binom{r+2d}{2d}$ witnesses with pairwise disjoint
neighbor supports. Require their evaluation matrix on monomials
of total degree at most $2d$ to be invertible. A second solution
$x',w',c'$ with the same constants and nonzero scalars gives
$$
 c\prod_I(x-u_i)\prod_J(w'-u_j)
    = c'\prod_I(x'-u_i)\prod_J(w-u_j)
$$
on every one of the $L_r$ test points. This is therefore an
identity in the $r$ indeterminates. Set every indeterminate
equal to $x$. Since $w\ne x$ we get $x'=x$. Setting all equal
to $w$ gives $w'=w$. We need only record enough to recover $x$.

### Cost of the stronger selection

Require invertibility for **all** such lists of disjoint ordered
points. For any fixed positions the determinant as a polynomial
in the sampled labels is nonzero over every prime field. The
monomials in its expansion are distinct since different rows
use disjoint indeterminates. Its degree is at most $2dL_r$.
The probability of vanishing is at most $2dL_r/(p^\epsilon-m)$,
by the polynomial root bound applied successively to positions
sampled without replacement. More explicitly, induct on the
number of variables by first bounding the probability that the
leading coefficient in the last variable vanishes. Conditional
on earlier positions, each remaining atom has mass at most
$1/(p^\epsilon-m)$. There are at most $(2m)^{rL_r}$ lists.
As $r\le 2d$ we can shrink $\beta$ so total failure probability
is $O(p^{-\epsilon/2})$.

Also exclude $k\ge m^{1/3}$ distinct targets outside at most
$\alpha k$ seeds, each recoverable by either test using those
seeds. Require the stated invertibility in the second test.
The auxiliary unknown $w$ need not itself be recovered elsewhere.
It can even be another target. The earlier counting proof works
unchanged except that the per-target cost is now at most
$m^{C(d_0,B)}$ for a fixed constant. Indeed a bounded list of
pairs of ordered tuples of positions, their corrections, the
target position and a bounded root index suffice. There is no
cost for the value of $w$ or the unknown scalar. With the same
$\alpha$ take $\beta$ small enough that this per-target cost
is at most $p^{\epsilon/4}$. Again the failure probability is
smaller than any fixed negative power. These additional conditions
preserve the claimed sample-mean guarantee.

### Counting distinct images in a fiber

For each product value take one representative tuple per distinct
edge set. Arbitrarily pair those representatives, leaving at most
one unmatched in each fiber. A fiber with $h\ge2$ distinct images
has at most $gh\le3g\lfloor h/2\rfloor$ tuples. It suffices to
bound the total number of pairs. Each ordered tuple occurs in at
most one of them.

In each pair pin all labels present in both tuples with identical
sets of actual neighbors. Group pairs by the identities of those
labels and the slots they occupy on each side of the equality.
There are $O_d(m^{d-n})$ groups with $n$ slots left per tuple.
A label exclusive to one tuple has no pinned neighbor, since such
a neighbor would see it in both. A shared unpinned label has
different neighborhoods even after removing all pinned labels,
since its pinned neighbors are the same. In particular $n\ge2$.
With only one slot left a shared label would be pinned and an
exclusive one isolated.

Fix one group. On any $N\ge\sqrt m$ of the unpinned sites keep
only pairs with all remaining labels in these sites. We claim
some site belongs to at most $C N^{n-2}$ retained pairs for a
large fixed $C$. Suppose otherwise. For each site $x$ we will
obtain as many witnesses of a single test type as desired in
advance, disjoint outside the unknowns and pins.

* For each pair incident to $x$ take its remaining support after
  deleting $x$ and the pins. If there are at least $K$ disjoint
  such supports, fix the slots of $x$ by pigeonholing. We can
  use (5), since $x$ has a neighbor left over after cancellation.
* Otherwise a maximal packing gives a cover of at most $2dK$
  sites. Some $w$ occurs with $x$ in more than
  $C N^{n-2}/(2dK)$ pairs. Only $O_d(N^{n-2})$ pairs use $x,w$
  in the same tuple. Indeed specifying these two slots and the
  other $n-2$ labels fixes the tuple, and it is used only once.
  In all other pairs $x,w$ occur exclusively on opposite tuples.
  Each additional fixed site accounts for $O_d(N^{n-2})$ such
  pairs by the same argument with either $x$ or $w$. Thus greedy
  packing gives disjoint supports after deleting both unknowns
  and the pins. Fix their slots and the overlap pattern of
  their neighbors by pigeonholing. These are witnesses for (6).

To make the constants precise in order of choice, take
$0<\rho<\alpha/32$ and an integer $R$ large enough that
$(1-\rho^{2d})^R < 1/(16L)$ where
$L=\max(2,\max_{r\le2d} L_r)$. Require $RL$ packed witnesses
after fixing roles. Choose $K$ large enough for the first case
and finally $C$ large enough for the second.

Sample unpinned sites independently at rate $\rho$. At each
target divide its witnesses into $L$ batches of size $R$.
The chance some batch has no fully selected remaining support
is below $1/16$. There is a choice with at most $4\rho N$
selected sites and at most $N/4$ failed targets by Markov's
inequality. Include the pins as seeds. At least $N/2$ nonseed
targets admit recovery, with at most $4\rho N+d$ seeds. For
large $m$ this contradicts the stronger selection. This proves
the claim.

Peel one such site at a time, charging at most
$C N^{n-2}$ pairs at each step. Below $\sqrt m$ sites there
are at most $m^{n/2}$ pairs from the remaining ordered tuples.
The total is $O(m^{n-1})$ since $n\ge2$. Summing over the
groups proves (4).

The exponent is sharp already for one edge. Fix a row $x_0$
and take the column factor at $y$ to be $(x_0-y)^{-1}$, all
other factors and corrections one. The entire row has product
one. The same construction on one slot pair of a matching,
holding all other edges fixed while changing that column, gives
$\gg_d m^{d-1}$ exceptional tuples. Also the dictionary must
precede selection. With $m^2$ adaptive entries one could just
include every inverse difference.

The order is sharp also for a four-cycle with independent slot
factors. Choose distinct rows $a,b$ and split the columns into
two nearly equal parts $V_0,V_1$. On $V_0$ take the two column
factors to be $(a-y)^{-1},(b-y)^{-1}$ in that order and on
$V_1$ interchange them. For $x\notin\{a,b\},y\in V_0,z\in V_1$,
with unit row factors and corrections,
$$
          P(a,x;y,z)=(x-y)(x-z)=P(b,x;z,y).
$$
Both row orders count on each side, giving at least
$4(m-2)\lfloor m^2/4\rfloor$ exceptional tuples.

## Matching products and independent multiplication

Take any subset $\mathcal E$ of at least $\lambda m^2$ edges
for fixed $\lambda>0$, and fixed nonzero row and column factors.
For each edge choose $q_{xy}\in Q$ and any $z_{xy}$ with
$$
              z_{xy}^k=q_{xy}a(x)b(y)(x-y),
$$
where $k$ is a common positive integer and the roots are assumed
to exist. Let $E_1,\ldots,E_\ell$ be independent uniform edges
of $\mathcal E$ and $Z_j=z_{E_j}$. For fixed $\ell$, include
the dictionary $Q^\ell$ of products in the selection by allowing
exponent $B\ell$ and take $d_0\ge 2\ell$. Then
$$
 H(Z_1\cdots Z_\ell)\ge \ell\log|\mathcal E|-\log(\ell!)
                        -O_{\ell,\lambda,\epsilon}((\log m)/m).       \tag{7}
$$
Indeed, a repeat among the vertices or an exception in (4) has
probability $O_{\ell,\lambda,\epsilon}(1/m)$. Off this event the
$k$-th power determines the matching, leaving at most $\ell!$
orders. Encode the event flag at binary entropy cost
$O((\log m)/m)$, and on the event allow all edge lists.

Let $R$ be independent of the edges and take values in the
multiplicative group. The increments in $H(RZ_1\cdots Z_j)$
are nonincreasing. Each equals the mutual information of the last
factor with the running product. By exchangeability take the
first factor instead, and apply data processing under another
independent multiplication. Also conditioning on $R$ gives a
lower bound (7) for the final entropy. Hence
$$
 H(RZ_1)-H(R)\ge\log|\mathcal E|-
      \frac{H(R)+\log(\ell!)}{\ell}-O((\log m)/m).
$$
For example $H(R)\le D\log m$ and $\ell>D/\xi$ give a gain of
at least $(2-\xi)\log m$ for large $m$ if the selection exponent
is chosen after $\ell$.

## The uncorrected four-cycle

Put $a_i=q_z=1$ and $G=K_{2,2}$. Let $\mathcal S$ consist of
products from injective tuples determining a unique labeled edge
set. There are exactly four orderings of each, so
$$
 |\mathcal S|=m^4/4+O(m^3),\qquad
 \left|\mathbb E_{U\times V}\chi(x-y)\right|^4
   \le \frac4{m^4}\sum_{s\in\mathcal S}\chi(s)+O(m^{-1}).
$$
Here $\chi$ is the quadratic character. Apply Cauchy–Schwarz
twice to bound the fourth power by the mean four-cycle sign
with replacement. Remove the $O(m^3)$ repetitions and exceptions.
This isolates a particular nearly full list of distinct values.
A power saving in its signed sum would give the desired saving
on the original sets.

**Failed inference.** A uniform reconstruction bound cannot give
this cancellation by itself. Fix a nonsquare $\nu$ before sampling.
With $Q=\{1,\nu\}$ every prescribed tuple sign is obtained by
switching the correction when needed. Even with no corrections,
a class of at least half the edges has constant sign and still
satisfies (7). Neither construction supplies an uncorrected
biased rectangle.

For a direct comparison, let $S$ be uniform on all nonzero
squares, independent of a uniform pair $(X,Y)$ from $U\times V$.
Set $b=\mathbb E\chi(X-Y)$. The law of $S(X-Y)$ is uniform
inside each quadratic coset, with coset masses $(1\pm b)/2$.
Consequently
$$
 \log 2 - \big[H(S(X-Y))-H(S)\big]
    = \log 2-h((1+b)/2)\asymp b^2,
$$
where $h$ is binary entropy in natural units. We would need a
power-small deficit for this specific large multiplier. The
small-entropy estimate above loses its force at that scale.

## Verification scope

[PaleyProductFibers.lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProductFibers.lean)
proves the finite sunflower and cover bounds, fresh-label lemma,
linear recovery, diagonal specialization for the two unknowns,
and numerical inequalities for sampling, peeling and entropy
increments. The selection, interpolation, incidence argument,
probability estimates and applications are written mathematics.
The unrestricted Paley discrepancy estimate remains open.
