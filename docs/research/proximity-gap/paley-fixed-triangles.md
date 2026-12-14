# Sparse triangles and a quarter-density bound for fixed Jacobi blocks

Let $A,C$ be disjoint $N$-sets on the projective line over an odd
prime field, $4N^2\le p$ and $N\ge p^{3/16+\gamma}$ for fixed
$0<\gamma<5/16$. For distinct $a,r\in A$ use
$u(b)=(a-b)/(r-b)$ and set
$$
 X_{bs}=u(b)/u(s),\qquad Y_{bs}=1-X_{bs}.
$$
These are projective ratios and $Y_{bs}$ is the mixed parameter of the
[Jacobi expansion](paley-mixed-ratio-spectrum.md). Choose a fixed
block $P(y)=\sum_{\theta\in H} c_\theta\theta(y)$ with
$|H|\le p^{1/2+\sigma}$ and $|c_\theta|\le p^{-1/2}$. Here
$\sigma\gg\gamma^2$ is specified below. It is permissible to use
only weak terms from the residual expansion. For actual Jacobi
coefficients divide the block by two and restore the factor after
the estimate.

For each anchor pair define the undirected graph on $C$ with edge
$bs$ when $b\ne s$ and
$$
             \max(|P(Y_{bs})|,|P(Y_{sb})|)\ge p^{-\sigma}.
$$
Then, averaging over the ordered distinct anchors and an independent
ordered distinct triple $b,s,t\in C$,
$$
             \Pr[bs,st,tb\text{ all edges}]\ll_\gamma p^{-\gamma}.   \tag{1}
$$
With the smaller support exponent $\tau=\sigma/4$, the product
around a triangle admits a power saving even with arbitrary bounded
weights and a different fixed block for each edge. For a single
fixed orientation and at most $\sqrt p$ terms we also obtain
$\mathbb E|P(Y_{bs})|\le1/4+o(1)$ below. The latter conclusion is a
constant bound. Neither conclusion controls the entire Jacobi sum.

## A shifted energy estimate for the entire large-value set

Write
$$
 S=\{x\ne0,1:|P(x)|\ge p^{-\sigma}\},\qquad T=1-S.
$$
For nonzero sets write $E_\times(T)$ for the number of ordered
solutions $t_1/t_2=t_3/t_4$ in $T$. We prove the field-level bounds
$$
 |T|\le p^{1/2+3\sigma},\qquad E_\times(T)\ll p^{1+2\gamma}\log(2p). \tag{2}
$$
The first follows from Parseval. The second exploits that the same
scales can be reused in both representations of a quotient.

Here is the variant of the [orientation localization](paley-two-orientations.md)
we use. Set $j_*=\lceil\log_2(4/\gamma)\rceil$,
$k_*=2^{j_*+1}-1$, and $\sigma=\gamma/(100 k_*)$.
For any law $\mu$ supported on $S$, write
$Q_j=\|\mu^{*j}\|_2^2$ for multiplicative convolution and counting
norms. Then $Q_j\ge p^{-1/2-\gamma/4}$ for $1\le j\le k_*$ and
sufficiently large $p$. Indeed multiplying $\mu$ pointwise by unit
phases aligning $P$ gives a complex measure $\nu$ with
$\sum_{\theta\in H}|\widehat\nu(\theta)|\ge p^{1/2-\sigma}$.
Now $|\nu^{*j}|\le\mu^{*j}$, so Parseval and power means give
$Q_j\ge p^{-1/2-(4j-1)\sigma}$.

For some $j$ with $k=2j+1\le k_*$ we have
$$
          M/B^2\le p^{1/2+\gamma},\qquad M=Q_j,\quad B=Q_k.         \tag{3}
$$
Otherwise $e_j=-\log_p Q_j$ satisfies
$e_{2j+1}>(1/2+\gamma+e_j)/2$. Iterating from $e_1\ge0$ gives
$e_{k_*}>(1/2+\gamma)(1-2^{-j_*})>1/2+\gamma/4$.
Take $m=\mu^{*2j}$ and $n=\mu^{*k}$, both probabilities bounded by
$M$ by Cauchy. Then
$$
          F(x)=B^{-1}\sum_u m(u)n(xu),\qquad \mathbb E_\mu F=1      \tag{4}
$$
since $\mu*m=n$.

Write $r(x,y)=(1-x)/(1-y)$ and $a_r$ for its counts on $S^2$,
$E=\sum_r a_r^2$. We may assume $E>0$.
On $S^2$ start with the law $a_{r(x,y)}/E$. Use (4) for the
first marginal, multiply this joint law by $F_1(x)$, and use
(4) again for the new second marginal. This gives
$$
 E=\sum_{x,y\in S}a_{r(x,y)}F_1(x)F_2(y).
$$
Cauchy over $r$ and Jensen over the two independent scales imply
$$
 E\le \mathbb E_{u\sim m_1,v\sim m_2}
 \sum_r \left(
    \sum_{x,y\in S:\ r(x,y)=r}
       \frac{n_1(xu)n_2(yv)}{B_1B_2}\right)^2 .                   \tag{5}
$$
The diagonal in this square costs at most $1/(B_1B_2)$ by summing
the two squared norms. For the rest, the three points
$$
        (u,v),\quad (xu,yv),\quad (x'u,y'v)
$$
are collinear, with pairwise distinct first coordinates and pairwise
distinct second coordinates. They determine the summation variables.

Independently sample two random axis sets, on axis $i$ including each
$z\ne0$ with probability $\max(m_i(z),n_i(z))/M_i$, independently.
Denote their sizes by $d_i$. Up to the factor
$\prod_{i=1}^2 M_i^3/B_i^2$, the off-diagonal part of (5) is bounded
by the expected number of ordered collinear triples in the grid with
no coordinate repetitions.

For a grid of area $L=d_1d_2$ this count is
$O(L^2\log(2p)+L^3/p)$. Indeed lines with at most $4+4L/p$ hits
contribute $O(L^2(1+L/p))$ by ordered pair counting.
Above this cutoff [Lewko's incidence theorem](https://arxiv.org/pdf/2609.27023#page=2)
bounds the number of $k$-rich lines by $O(L^2/k^3+L/k)$.
Sum dyadically up to $\min(d_1,d_2)\le\sqrt L$, excluding horizontal
and vertical lines. The expected powers $\mathbb E d_i^j\ll M_i^{-j}$
for $j=2,3$ follow by expanding into falling factorials.
Since $(M_1M_2)^{-1}\le p^{1+\gamma/2}$, the resulting energy bound is
$$
 E\ll (B_1B_2)^{-1}
   +\left(\log(2p)+\frac1{p M_1 M_2}\right)
                      \prod_i M_i/B_i^2.
$$
To avoid a loss in the density term, observe directly that its
contribution is $1/(p B_1^2B_2^2)\le p^{1+\gamma}$ by the bound
on $Q_k$. The other terms give (2) by (3).

## Triangles and the four-cycle threshold

Put $D=T\cup T^{-1}$. Then $E_\times(D)\le16 E_\times(T)$ by
the triangle inequality on the fourth Mellin norm of the sum of the
two indicators and monotonicity of energy. Every triangle forces
$X_{bs},X_{st},X_{tb}\in D$ with product one. The number of possible
ordered triples is at most
$$
          \sqrt{|D|E_\times(D)}
          \ll p^{3/4+\gamma+3\sigma/2}\sqrt{\log(2p)}
$$
by Cauchy on the product of the first two. Such a triple determines
the projective orbit of the five sites by scaling $u(b)=1$ in the
anchor chart. By the [five-site counting argument](paley-five-site-gap.md),
the squared norm of the orbit law is $O(N^{-4}\log(2N))$.
Indeed an equality gives a unique projectivity with five ordered
matches on the union; its fifth falling factorial sums to
$O(N^6\log(2N))$ and the number of tuples is $(N)_2(N)_3$.
Cauchy now bounds the triangle probability by
$O(N^{-2}p^{3/8+\gamma/2+3\sigma/4}\log(2p))$, proving (1).
For different blocks use their union and the fourth-norm inequality.

For a directed rectangle of four edges the equation becomes
$X_{11}X_{22}=X_{12}X_{21}$. When all four values lie in $T$,
the number of possible arrays is exactly $E_\times(T)$.
The squared norm of the six-site law is $O(N^{-5})$ by the
[six-site argument](paley-six-site-spectrum.md). Thus this approach
gives only $O(N^{-5/2}p^{1/2+\gamma}\sqrt{\log(2p)})$ for their
probability. Even taking the auxiliary loss $\gamma$ arbitrarily
small brings this particular estimate back to $1/5$.

## One quarter of the ordered pairs

Use the two-orientation theorem at $\gamma_0=1/48$ and denote its
saving exponent by $\sigma_0$. Set
$\eta=\min(\sigma,\sigma_0/2)$. For a block with at most
$p^{1/2+\eta}$ terms call a directed edge $bs$ large if
$|P(Y_{bs})|\ge p^{-\eta}$. Because $3/16=1/6+1/48$, the
[two-orientation estimate](paley-two-orientations.md) with the same
block in both orientations and Markov's inequality give
$$
 \Pr[bs\text{ and }sb\text{ both large}]\ll p^{-\sigma_0/2}.
$$
The undirected union is a subgraph of the one in (1).

For fixed anchors let $u$ count large directed edges, $c$ count
directed edges large in both directions, $e$ count ordered edges of
the undirected union and $t$ count ordered triangles in the union.
Then $2u=e+c$. With $d_i$ the undirected degrees,
$$
 2e^2\le 2N\sum_i d_i^2 \le N(Ne+t).
$$
Indeed, on each ordered edge $ij$ one has
$d_i+d_j\le N+|\Gamma_i\cap\Gamma_j|$. Summing proves the second
inequality. Using $(2e-N^2)^2\ge0$ in this bound gives
$$
 4N^2 u\le N^4+2Nt+2N^2 c .
$$
Divide by $4N^3(N-1)$ and average over the anchors. Since $\mathbb E t\ll N^3 p^{-\gamma}$
and $\mathbb E c\ll N^2p^{-\sigma_0/2}$, we get
$$
 \Pr[bs\text{ large}]\le \tfrac14+
 O_\gamma(N^{-1}+p^{-\gamma}+p^{-\sigma_0/2}).
$$
For $|H|\le\sqrt p$ one has $|P|\le1$ everywhere. This yields the
claimed mean by adding $p^{-\eta}$ for the small entries.
For the actual Jacobi coefficients one can rescale by $(p-1)/p$
to meet the coefficient bound, losing only a factor $p/(p-1)$.
The [Lean calculation](../../../ArkLib/Research/ProximityGap/Frontier/PaleyQuarterDensity.lean)
checks the triangle inequality for adjacency weights and the last
algebraic comparison given the inclusion-exclusion identity.

## A fixed-orientation signed consequence

For each anchor pair make the matrix $M_{bs}=P(Y_{bs})/N$ with
diagonal zero. Take any Hermitian part
$B=(e^{i\phi}M+e^{-i\phi}M^*)/2$, with the angle allowed to vary
with the anchors. For a polynomial loss in the size of the block
one can suppress products around triangles: in (1) and (2) lower
the support exponent from $\sigma$ to $\tau=\sigma/4$ while keeping
the **same threshold** $p^{-\sigma}$. Each entry of $NB$ is then at
most $p^\tau$. Off the triangle event one of the factors in every
three-edge product is at most $p^{-\sigma}$. Consequently
$$
 \mathbb E_{a,r}|\operatorname{tr} B^3|
 \ll_\gamma p^{3\tau-\gamma}+p^{2\tau-\sigma}
 \ll_\gamma p^{-2\tau}.                                          \tag{6}
$$
The proof bounds the sum of absolute products, so arbitrary additional
weights of modulus at most one on the five sites are allowed.

Write $B_-$ for the negative part of $B$ (positive semidefinite) and
$\lambda_+$ for the positive part of its largest eigenvalue. Then
$$
 \mathbb E_{a,r}\lambda_+^3\le
 O_\gamma(p^{-2\tau})+p^{2\tau}\mathbb E_{a,r}\|B_-\|_{\rm op}.       \tag{7}
$$
This follows from (6) since $\operatorname{tr} B_-^3\le
\|B_-\|_{\rm op}\|B\|_F^2$. Choose the angle so the constant-vector
test is nonnegative for each anchor pair. If the mean negative norm
is at most $p^{-3\tau}$, (7) bounds the mean absolute fixed-orientation
column average by $O_\gamma(p^{-\tau/3})$ after restoring $N/(N-1)$.
The same test works for arbitrary equal vertex phases by conjugation.
Conversely a subpower mean forces average opposite-sign operator norm
at least $p^{-2\tau-o(1)}$. This extra spectral condition does not follow
from the support size. Dense directed bipartite graphs can avoid every
triangle; the argument makes no claim that those are realizable with
these particular field labels.

## Checks

The [probe](../../../scripts/probes/probe_paley_fixed_triangles.py)
checks the quotient coincidences, the orbit parametrization and the
directed counting inequalities on eight prime fields. The convolution
checks use floating-point weights. The triangle and incidence estimates
above remain written proofs.
