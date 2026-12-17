# A limit on exact joint sampling through common inversions

The [sign-cell selection theorem](paley-sign-cells.md) allows
any fixed marginal order $d$ on each side if the target size
$m$ is a sufficiently small power of the prime $p$. Here we
show that the permissible order **must** depend on that power.
The example uses the genuine quadratic character and permits
arbitrary adaptive choices of the poles and retained labels.

Fix $0<\beta<1/2$ and a positive integer $d$ with $\beta d>1/2$.
Take $\gamma>0$ with $\beta+\gamma\le1/2$, and write
$$
      m=\lceil p^\beta\rceil,\qquad k=\lfloor\gamma\log_2p\rfloor,
                         \qquad n=2^k m.
$$
For all sufficiently large primes there are disjoint $n$-sets
$X,Y$ for which **no** law on $m$-subsets $U,V$ can both
preserve each edge sign under $k$ distinct common inversions
and have the exact joint inclusion probabilities of independent
uniform subsets through order $d$ per side. No restriction on
the multiplicative covers is needed.

## A score detecting the chosen poles

Let $\tau=\chi(-1)$ and define
$$
 J(A,B)=\tau^d\sum_{r\in\mathbb F_p}
       \mathbb E^*_{\mathbf x\in A^d,\mathbf y\in B^d}
                  \prod_{j=1}^d\chi(x_j-r)\chi(y_j-r),
$$
using independent uniform ordered tuples with distinct entries
on each side. The required marginals would imply
$\mathbb E J(U,V)=J(X,Y)$ by expanding this score. We
construct parents with $J(X,Y)=o(1)$ for which **every**
permitted restriction satisfies $J(U,V)=k+o(1)$.

Sign preservation forces all retained rows to have a common
sign at each pole, with column sign $\tau$ times that sign.
Thus for a fixed set $R$ of $k$ poles and choices of the row
signs, the two retained sets come from prescribed sign cells
outside $R$. Each pole in $R$ contributes exactly one. We
bound the contribution of the others uniformly over the choices.

## Three bounds for the remaining poles

Write $D=2d$. Give each coordinate $i$ the uniform measure on
its prescribed field cell $C_i$ and denote averaging in it
by $M_i$. For $r\notin R$,
$$
 |C_i|=p2^{-k}+O((k+1)\sqrt p),\qquad
 |M_i\chi(z_i-r)|\le u,\qquad u=C_d(k+1)2^k/\sqrt p.
$$
These follow by expanding the sign indicators and applying
the [complete tuple bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean).
On inputs with all $D$ labels distinct put
$$
        K(\mathbf z)=\tau^d\sum_{r\notin R}
                               \prod_{i=1}^D\chi(z_i-r)
$$
and set it to zero on collisions. With $Q=2^k$ and $M_I=\prod_{i\in I}M_i$
we have
$$
 \|K\|_\infty\ll_d\sqrt p,\qquad
 \|M_IK\|_\infty\ll_d Q u^{|I|-2}\quad(|I|\ge2),\qquad
 \|M_j|M_i K|\|_\infty\ll_d 2^k\quad(i\ne j).                       \tag{1}
$$
The first bound follows by completing the pole sum. For the
second, expand the distinctness conditions by inclusion-exclusion
before summing over $r$. If all the integrated labels are free
singletons, sum two of their character means by Cauchy–Schwarz.
Each has squared sum at most $p/|C_i|\ll Q$ by the complete
character matrix norm. Bound every other mean by $u$.

If some $l\ge2$ integrated labels are forced equal, this
costs $O_d((Q/p)^{l-1})\ll_d (Q/p)u^{l-2}$ at each pole.
The $p$ choices of pole now give the desired bound, charging
each remaining label a factor of $u$ since $Q/p\le u^2$.
A group of $l$ labels pinned to a fixed label costs
$O_d((Q/p)^l)$, sufficient if two or more labels are pinned.
With just one pinned label and no other collisions the cost
is $O_d(Q u^{|I|-1})$ after summing over poles. This proves
the estimate even when the cells coincide.

For the last inequality fix the other coordinates, which can
be assumed distinct. First omit the collision restrictions
involving $i,j$. With $b_r=M_i\chi(z_i-r)$, the complete
character matrix has squared operator norm $p$, so
$\sum_r b_r^2\le p/|C_i|$. Apply the norm bound again to
sum against $\chi(z_j-r)$, multiplying $b_r$ by the remaining
factors of modulus at most one. Cauchy–Schwarz on $C_j$
gives a mean absolute value at most
$p/\sqrt{|C_i||C_j|}$. Restoring the restrictions costs
$O_d(2^k)$ since each collision has probability $O(2^k/p)$
and the raw kernel is bounded by $p$.

## Uniformity over arbitrary thinning

Sample $n$ independent uniform labels on each side. They are
all distinct with probability bounded away from zero since
$n\le(1+o(1))\sqrt p$ and the probability is $(p)_{2n}/p^{2n}$.
Apply all concentration bounds before imposing distinctness.
Independently assign each sampled position a uniform color
from $1$ through $d$, one color per tuple coordinate on its
side. Put $\delta=(\log p)^2/\sqrt m$.

For fixed poles and words, every color on its side has
$m/d+O_d(m\delta)$ positions landing in its cell, except
with probability $\exp(-\Omega_d((\log p)^4))$. Indeed,
the cell size error in the mean is $O_d(mu)=o(m\delta)$
and the counts obey the binomial tail bound. Conditional
on the assignments of positions to colors and cells, the
landing labels in each of the $D$ groups are independent
uniform samples in the prescribed cell.

Write $P_i$ for the empirical probability measure in group
$i$ and $E_i=P_i-M_i$. Discard choices with fewer than $m$
landing labels on either side. To leave only the selected $m$ labels
on a side one deletes $O_d(m\delta)$ labels in total from
its groups. Use the original group denominators, so that the
new measure is $M_i+E_i-D_i$ with $0\le D_i\le P_i$ and
$D_i(1)=O_d(\delta)$. The $D_i$ may depend on every sample.
Expand the product of these $D$ operators acting on $K$.

* **No $M$ factors.** Apply the centered operators successively
  before the deletions. At each exposure, conditional on the
  previous groups, Hoeffding's inequality bounds the new
  supremum norm by $O_d(\delta)$ times the previous norm,
  except with probability $\exp(-\Omega_d((\log p)^4))$.
  Take a union bound over at most $p^D$ values for the
  remaining coordinates in the entire field at each step. The deletion operators
  then cost $O_d(\delta)$ each deterministically. The result
  is $O_d(\sqrt p\,\delta^D)$ by (1).
* **At least two $M$ factors.** Apply them first. If there
  are $l\ge2$ of them, the preceding argument gives
  $O_d(Q u^{l-2}\delta^{D-l})=O_d(\sqrt p\,\delta^D)$ because
  $u=o(\delta)$ and $Q\ll\sqrt p\,\delta^2$ by $\beta+\gamma\le1/2$.
* **One $M_i$ factor.** Choose another coordinate $j$ with
  an $E_j$ factor if one exists. For fixed remaining labels,
  $|M_i K|$ is bounded by $O_d(\sqrt p)$ and has $M_j$-mean
  $O_d(2^k)$ by (1). Bernstein's inequality, using the product
  of the supremum and mean as a variance bound, gives
  $$
     (P_j+M_j)|M_i K|\ll_d 2^k+\sqrt p(\log p)^4/m
                                  \ll_d\sqrt p\,\delta^2
  $$
  with the same failure bound, uniformly in the other labels.
  This controls $E_j M_i K$. Apply any other centered operators
  next and the deletions last. If all other factors are
  deletions use the same bound for $D_j M_i K$ by domination.
  This again gives $O_d(\sqrt p\,\delta^D)$.

These probability bounds allow a union over $\exp(O((\log p)^2))$
pole and word choices and over the bounded number of expansions
and orders of exposure. There is no union over thinnings.
For each good coloring the unnormalized sum on tuples with
the prescribed colors is therefore
$O_d(m^{2d}\sqrt p\,\delta^{2d})$, uniformly in the retained
subsets.

## Removing the colors

Let $\varepsilon=\exp(-\Omega_d((\log p)^4))$ bound the
joint probability of failure. By Markov's inequality, except
on a set of parents of probability at most $\sqrt\varepsilon$,
at most $\sqrt\varepsilon$ of their colorings fail any test. On exceptional colorings
the unnormalized sum is at most $m^{2d}p$ in absolute value.
With the parents fixed and distinct, every ordered tuple of
distinct retained labels has probability $d^{-2d}$ of its
prescribed colors. Average the unnormalized sums over colors,
multiply by $d^{2d}$ and divide by $(m)_d^2$. This gives
$$
                   J(U,V)=k+O_d(\sqrt p\,\delta^{2d})+o(1)
                         =k+o(1)
$$
uniformly, using $\beta d>1/2$. Applying the same argument
to the parents with no poles and sample size $n$ gives
$J(X,Y)=o(1)$ with high probability. Thus some distinct
parents have both properties. The contradiction proves the
claim.

This written obstruction also excludes all growing orders at
fixed $\beta$ by projection to a sufficiently large fixed
order. It does not refute the Paley discrepancy conjecture.
At the expected cell size the proof here excludes $\beta d>1/2$,
while the constructive range in the sign-cell note has
$\beta d<1/4$. These two arguments leave an interval between the guarantees.

## A separate restriction from the balanced square cover

For $1/7<\beta<1/2$ the balanced cover itself can obstruct the
selection, with **no** marginal conditions. We give the
argument for $1/7<\beta\le1/4$. For $\beta>1/4$ the
injection would require more than $p-1$ nonzero outputs. Choose
$0<\gamma<\beta/2$. Take the same $m,k,n$ as above and fix
any one balanced cover.

Choose independent uniform $n$-subsets of the field. They
are disjoint with probability tending to one. For fixed
distinct poles and compatible words the two field cells
have size $(1+o(1))N$, $N=p2^{-k}$. Uniformly over the
$\exp(O((\log p)^2))$ choices, the parents meet these
cells in $m+O(\sqrt m(\log p)^2)$ labels with probability
tending to one, by the same concentration argument (or
conditioning the independent samples on distinctness).

Invert both cells at the first pole. Partition each of the
two square cosets into consecutive intervals of length at
most $a=\lceil\sqrt{(p-1)/2}\rceil$ in powers of the generator,
using $O(\sqrt p)$ intervals altogether. Two nonzero differences
in the same interval give a conflict for the first progression.
There are $\gg N^2$ nonzero differences counted with their
edge labels. Cauchy–Schwarz on interval occupancies gives
$\gg N^4/\sqrt p$ pairs of edges in the same interval even
after dropping $O(N^3)$ pairs with a shared field label,
since $N\gg\sqrt p$ by a power.

Treat the two inverted cells as disjoint copies and put a
four-element edge on each such configuration, dropping repeated
edges at cost a constant factor. With $j=1,2,3$ vertices fixed,
at most $O(N^{3-j}\sqrt p)$ edges contain them. Indeed choose
the roles and fill out three vertices. The remaining label
is determined by one of $O(\sqrt p)$ possible ratios.

Now independently retain each cell vertex with probability
$m/|C_i|$ on its side. Write $\mu$ for the expected number
of complete edges and $\Delta$ for the sum of probabilities
that two distinct intersecting edges both survive, over ordered
pairs. Then
$$
       \mu\gg m^4/\sqrt p,\qquad
       \Delta\ll\mu\sum_{j=1}^3 N^{3-j}\sqrt p\,(m/N)^{4-j}
                       \ll\mu m^3\sqrt p/N .
$$
By [Janson's inequality I, Theorem 8.1.2](https://yufeizhao.com/pm/8.pdf#page=2)
the chance of no edge is at most
$\exp(-\mu^2/(2(\mu+\Delta)))$. Indeed, independently mark
each edge with probability $\theta=\mu/(\mu+\Delta)$ and
apply the inequality to the events of complete marked edges,
with parameters $\theta\mu,\theta^2\Delta$.

Conditioning on exactly $m$ vertices per side costs at most
a polynomial factor by the binomial mode bound. Thus two
independent uniform $m$-subsets of the cells are admissible
with probability at most
$$
 p^{O(1)}\exp\left(-\Omega\left(
               \min(m^4/\sqrt p,\ m p^{-\gamma})\right)\right).
$$
Conditional only on the two parent intersection sizes for
these fixed cells, enumerate each intersection in random
order. Any pair of fixed $m$-position choices yields such
independent uniform subsets. Within the stated size ranges
there are at most $\exp(O(\sqrt m(\log p)^3))$ pairs of
position choices. Both powers in the minimum exceed
$\sqrt m$ by a power of $p$, using $\beta>1/7$ and
$\gamma<\beta/2$. The union bound over thinnings, poles
and words therefore tends to zero. With high probability
no sign-preserving choice exists even if we require
admissibility only at the first pole.
