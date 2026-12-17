# The spectral factor is attained on Paley rectangles

This is a written sharpness proof for the variational estimate in
[the spectral inverse theorem](paley-spectral-core.md). It concerns its
specific maximizing weights, not every possible restriction.

Let $N\ge3$ be odd and $m=N+1$. A Paley clique of size $m$ gives a
principal matrix $K=J-I$, with $J$ all ones. Uniform weights maximize
the objective in the inverse theorem. At those weights the ratio of the
second to the first singular value is exactly $1/N$.

For example, take $p=29$ and $\{0,1,5,6\}$, or $p=97$ and
$\{0,1,3,4,12,36\}$. Each nonzero pairwise difference is a square.
Examples exist for arbitrarily large $N$ with no polynomial size claim.
For any large prime $p\equiv1\pmod4$, color the complete graph by the
two difference signs. Choose a vertex, retain its larger monochromatic
neighborhood and repeat. Starting with $p\ge 2^{2m}$ gives $2m$ vertices,
each assigned one sign on all its edges to later vertices. At least $m$
have the same sign. Multiplication by a nonsquare switches the sign if
necessary. Such primes are unbounded since an odd prime divisor of
$(2p_1\cdots p_k)^2+1$ has an element of order four and avoids the list.

## The extremum

Put $q=1+1/N$. For all nonnegative $a,b$,
$$
 \frac{a^q+b^q-2}{q}\ge
      (a-1)+(b-1)-\frac{(a-1)(b-1)}N.                         \tag{1}
$$
For fixed $a$ the difference between the sides is minimized at
$b=\max(1-(a-1)/N,0)^N$. The reduced function has value and derivative
zero at $a=1$. Its second derivative for $a>0$ equals
$$
 \frac1N\left(a^{1/N-1}-\max(1-(a-1)/N,0)^{N-1}\right)\ge0.
$$
Indeed $a^{-1/N}\ge1-(a-1)/N$ by convexity. This proves (1), including
the endpoint by continuity.

Take nonzero nonnegative vectors $a,b$ on the $m$ labels. Use the uniform
probability norm and rescale each vector so that $\mathbb E a=1$ and
$\|a\|_q=\|b\|_q=t$. Applying (1) on the diagonal gives
$$
 \mathbb E_{i\ne j} a_i b_j
 =\mathbb E b-\frac{\mathbb E[(a-1)(b-1)]}N
 \le 1+\frac{2(t^q-1)}q\le t^2.
$$
The last inequality is convexity of $z^{2/q}$ at one. By homogeneity,
the off-diagonal average is at most the product of the two probability
norms. Signed vectors obey the same upper bound by absolute values.
Apply this to $a_i=|x_i|^N$ and $b_i=|y_i|^N$. The two power budgets fix
the norms at their maxima when saturated, and equality holds for constant
positive vectors. On constants $K$ has eigenvalue $N$, and on their
orthogonal complement it acts by $-1$. The weighted normalization multiplies
both by the same scalar. In particular the relative factor $1/N$ cannot be
improved uniformly even for Paley kernels, without a size or other hypothesis.
