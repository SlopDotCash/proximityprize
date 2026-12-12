# Many individual rows must bias the same mixed cubic bit

This is a written consequence of the [regular cut](paley-regular-cut.md)
and [complete cubic congruences](paley-distinct-tournament.md). It uses
only the **frequency** of one residue on triples formed from one row and
two prescribed columns. The auxiliary field labels in the tournament
decoder are unnecessary here. In the graph case no clique numbers are needed.

Let $p$ be an odd prime and $S_{ij}=\chi(i-j)$. For each distinct triple set
$$
 R(i,j,k)=\left(p-3+\sum_{x\in\mathbb F_p}S_{xi}S_{xj}S_{xk}\right)\bmod 8 .
$$
Use the following tests on a nonempty set $V$, with $j,k$ independently
uniform on $V$. Repeated triples receive score zero in both cases.
For distinct triples use
$$
 Z_{ijk}=\begin{cases}
  2\mathbf1_{R(i,j,k)=4}-1 & (p\equiv1\bmod4),\\
  1-4\mathbf1_{R(i,j,k)=0} & (p\equiv3\bmod4).
 \end{cases}
$$

## Finite inverse estimate

Suppose an $M$ by $M$ cut has absolute mean $\delta>0$. Fix
$0<s\le1/16$ with $\eta=1296s^{3/4}\le1/32$. Then there are sets
$U,V$ of sizes at most $M$, each of size at least $M\delta^{1/s}$
before pruning, and a number $d\ge\delta$ with the following properties.
Write $n=|V|$.

* For graph primes there is one sign $\sigma$ with
  $\sigma\mathbb E_{j,k}Z_{ijk}\ge(1-s-2^{2s-1})d-5/n$ for every $i\in U$.
* For tournament primes, after removing at most $256\eta^2|U|$ rows,
  every remaining $i$ satisfies
  $\mathbb E_{j,k}Z_{ijk}\ge((1-s)^2-1/4)d^2-15/n$.

Thus a failure of power saving with both sizes polynomial in $p$ forces
one polynomial-size $V$ and polynomially many rows with a common preferred
residue deviation of size $p^{-o(1)}$. For unequal inputs one can first
average over pairs of subsets of size $M$ equal to the smaller input size.
A bound on the number of exceptional rows for each $V$ is still open.

## Choice of the maximizing rectangle

Maximize the penalized score **over all field subsets of sizes at most**
$M$ on each side. The score is invariant under transpose up to the
absolute value, so arrange $|U|\le n$. The proof of the regular cut
applies since all subrectangles are eligible. Orient by a single sign
$\sigma$ so $K=\sigma S$ has positive mean $d$ on $U\times V$.
The row means $r_i=\mathbb E_{j\in V}K_{ij}$ satisfy $r_i\ge(1-s)d$.
For $X,Y\subseteq V$ of relative sizes $a,b$, global maximality gives
$$
 |\mathbb E_{j,k\in V}1_X(j)1_Y(k)K_{jk}|\le
 d (|U|/n)^s (ab)^{1-s}\le d(ab)^{1-s}.                           \tag{1}
$$
The selected sets need not be contained in the original cut.

## Graph primes

For distinct labels the oriented bit $\sigma Z$ is the majority of
$K_{ij},K_{ik},K_{jk}$. At fixed $i$ let $P,N$ be its positive and
negative columns. On pairs of columns both in one class the majority
is that common sign. Their total contribution with repetitions allowed
is $(|P|^2-|N|^2)/n^2\ge r_i-1/n$ since there is at most one zero.
On the two opposite-class rectangles the majority is $K_{jk}$.
Their total contribution is bounded below by
$-2d(|P||N|/n^2)^{1-s}\ge-2^{2s-1}d$ by (1). Removing the repeated
labels costs at most $3/n$. This proves the first claim.

## Tournament primes

Put $g_j=\mathbb E_{k\in V}K_{jk}$. Skew symmetry gives $\mathbb E g=0$.
For the largest fraction $a=l/n$ of the absolute values, split by sign
and apply (1) with $Y=V$. Their total divided by $n$ is at most
$2^s d a^{1-s}$. Thus the $l$-th largest is at most $2^sd(l/n)^{-s}$,
and $\|g\|_2^2\le 2^{2s}d^2/(1-2s)\le4d^2$ using the uniform measure.

For distinct labels the cyclic triangle identity gives
$$
 Z_{ijk}=K_{ij}K_{ik}-K_{ij}K_{jk}+K_{ik}K_{jk}.
$$
Indeed the right side is minus three on directed cycles and one on
transitive triples. It is unchanged by reversing every edge.
Averaging yields
$$
 \mathbb E_{j,k} Z_{ijk}=r_i^2-2\mathbb E_j K_{ij}g_j+e_i,
 \qquad |e_i|\le 9/n,
$$
by discarding the repeated triples, whose probability is at most $3/n$.
By the relative operator estimate and $\mathbb E g=0$,
$$
 \big\|i\mapsto\mathbb E_j K_{ij}g_j\big\|_2
 \le\eta d\|g\|_2\le2\eta d^2.
$$
The proportion on which its magnitude exceeds $d^2/8$ is at most
$256\eta^2$. Removing these rows proves the second claim.

## A single induced set

A [multiaffine rounding argument](../../../ArkLib/Research/ProximityGap/Frontier/PaleyInducedCubic.lean)
and its [specialization to the complete cubic](../../../ArkLib/Research/ProximityGap/Frontier/PaleyResidueWitness.lean)
give a further reduction in Lean. For any two sets $A,B$, including
overlapping ones, some $D\\subseteq A\\cup B$ satisfies
$$
 |T(A,B,B)|\\le5|T(D,D,D)|,\\qquad
 T(A,B,C)=\\sum_{i\\in A,j\\in B,k\\in C}Z_{ijk}.
$$
The factor applies to raw sums. To see it, write $a,b$ for the two indicators
and $P(t)=T(ta+(1-t)b,ta+(1-t)b,ta+(1-t)b)$, extending by trilinearity.
Every cubic on the diagonal has absolute value at most the largest
induced sum on this union when the weights lie in $[0,1]$. Each label
enters only linearly, since repeated triples have zero score. Round
one label at a time. By cyclic symmetry,
$$
 9T(a,b,b)=24P(1/4)-8P(3/4)-10P(0)+3P(1).
$$
The absolute coefficients sum to 45. For the inverse estimate above,
the raw sum has size at least $p^{-o(1)}M^3$ on the selected rows and
columns for any hypothetical sequence with $M\\ge p^\\beta$ and
$\\delta=p^{-o(1)}$. Thus $D$ must have size $Mp^{-o(1)}$ up to constants,
and normalized absolute bias at least $p^{-o(1)}$.
The [direct one-set proof](paley-one-set.md) also controls the orientation
in the tournament case and gives bounds at one prescribed size.
