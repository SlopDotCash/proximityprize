# A signed spectral gap inside any biased rectangle

Let $K$ be a real $m$ by $n$ matrix with entries of absolute value at most
one and $|\sum K_{ij}|=\delta mn>0$. Multiply the entire matrix by $-1$
if needed so its sum is positive. This applies to every Paley rectangle,
including overlapping row and column sets. Fix an odd integer $N\ge1$.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleySpectralCore.lean)
proves the following finite statements in `inverse`, `marginals` and
`spectral_gap`. There are **real signed weights** $x_i,y_j$. Put
$$
 \mu_i=x_i^{N+1},\quad \nu_j=y_j^{N+1},\quad
 P_{ij}=K_{ij}x_i^N y_j^N,\qquad D=\sum P_{ij}.
$$
Then $\mu,\nu$ are probabilities, $D>0$, and
$$
 D^{N+1}\ge \delta^{N+1} mn,\qquad
 D^{N+1}\mu_i\le n,\qquad D^{N+1}\nu_j\le m.
$$
In particular the two supports contain at least $m\delta^{N+1}$ and
$n\delta^{N+1}$ labels. The signed array $P$ has row sums $D\mu_i$
and column sums $D\nu_j$. For any real $u,v$ with
$\sum\mu_i u_i=\sum\nu_j v_j=0$,
$$
 2N\left|\sum P_{ij}u_i v_j\right|
 \le D\left(\sum\mu_i u_i^2+\sum\nu_j v_j^2\right).
$$
No positivity of $P$ or of the two optimizing vectors is asserted.

## Why the estimate is relative

Maximize $\sum K_{ij}x_i^N y_j^N$ under power budgets at most one.
Normalization and $(N+1)t^N\le1+Nt^{N+1}$ for $t\ge0$ give the comparison
$$
 (N+1)\sum P_{ij}a_i^N b_j^N
 \le D\left(1+N\sum_i\mu_i a_i^{N+1}\sum_j\nu_j b_j^{N+1}\right)
$$
for all real $a,b$. At $a=b=1$ equality forces both budgets to be one.
Substitute $a=1+tu$, $b=1+tv$. The linear coefficient gives the marginals.
For centered vectors the quadratic coefficient gives the estimate above
after using both signs of $v$. The proof uses polynomial expansions with
a continuous cubic remainder. Testing uniform weights gives the lower
bound for $D$. Each nonzero row weight satisfies
$Dx_i=\sum_j K_{ij}y_j^N$, giving the pointwise cap, and likewise for columns.

## Consequence for sparse cuts

The following interpretation is on paper. On the supports form
$T_{ij}=P_{ij}/\sqrt{\mu_i\nu_j}$. Its singular vectors
$\sqrt\mu,\sqrt\nu$ have singular value $D$. Rescaling the two centered
vectors to equal weighted norms gives operator norm at most $D/N$ on
their orthogonal complements. Removing the row and column signs preserves
these singular values. The resulting matrix is
$\operatorname{diag}(|x|^{(N-1)/2}) K \operatorname{diag}(|y|^{(N-1)/2})$
on those supports. The leading singular vectors after removal use the
signs of $x,y$.

For $m,n\ge p^\beta$ and $\delta=p^{-o(1)}$, every fixed $N$ leaves
both maximum label probabilities at most $p^{-\beta+o(1)}$.
One may even let odd $N$ tend to infinity slowly enough that
$(N+1)\log(1/\delta)=o(\log p)$. A counterexample would therefore
admit a weighting with a vanishing second-to-first singular value ratio
on diffuse supports. The proof works for arbitrary bounded kernels,
so a further arithmetic argument specific to the Paley matrix is needed
to rule this out.

## Further estimates

[Deterministic covariance rounding](paley-covariance-rounding.md)
gives actual subrectangles. A separate [direct selection](paley-regular-cut.md)
keeps a large unweighted mean and controls both signs of every subcut.
The [clique examples](paley-spectral-sharpness.md) attain the relative
factor for the variational weights. The [two axis orders](paley-untwisted-orders.md)
give another test, whose limitation is illustrated by [modular jets](paley-modular-jets.md).
