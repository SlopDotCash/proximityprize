# A limitation of symmetric multiplicity tests

The [staircase identity](paley-staircase.md) suggests testing an entire row against many symmetric polynomials. Each coordinate of a true row is the value of a degree-$d$ polynomial, $d=(p-1)/2$. A polynomial of total degree $j$ in those coordinates gives a degree budget $jd$. Could simultaneous testing, combined with exact low-order correlations, exclude a polynomial number of exceptional shifts?

Here is a counterexample to this inference for bounded $j$. The counterexample uses **fractional counts of rows**. In particular it is not a counterexample to the Paley conjecture. Its small marginals are prescribed by the actual prime-field rows on the actual sites.

## What can be preserved simultaneously

Fix any constant degree limit $J$ and any constant number $k_0$ of sites to be conditioned on in the marginal counts. For some fixed $\beta>0$ and all sufficiently large primes $p$, take **any** $N=\lceil p^\beta\rceil$ distinct sites $u$. Consider the $p$ true rows $(\chi(t+u))_u$. There is a nonnegative rational measure on rows of total mass $p$ with these properties.

1. Each of the $N$ rows containing a zero is retained with its original unit mass. All other rows are sign vectors. The all-positive sign vector has mass at least $N$.
2. The marginal counts on every set of at most $k_0$ sites agree exactly with the true ones, for every pattern including zeros.
3. For every subset of $a\ge1$ sites, every signing of those sites and every nonzero symmetric polynomial $G$ in $a$ variables of degree $j\le J$ over $\overline{\mathbb F}_p$, the measure satisfies
   $$
           \sum_{\text{rows }v}\mu(v)\operatorname{mult}_{w v}G\le jd .        \tag{1}
   $$
   Here $wv$ means the restricted signed row, and multiplicity means the least total degree of a nonzero term in the expansion around the point. We require (1) whenever $G((w_u(T+u)^d)_u)$ is not identically zero. This is exactly the nonvanishing proviso for the elementary root count.
4. The [signed positive-part bounds](paley-signed-square-root.md#finite-row-estimate) also hold on every restriction with every choice of signs and **all** widths, even those growing with $p$.

A true row set satisfies (1) because the univariate substitution has order at least the multivariate multiplicity at each shift. We do not impose the higher orders forced by a specified tangent direction, bounds using a degree drop of the composite, or correlations with **named** shifts. Our model separates the tests above from those additional inputs.

## Adjusting the small marginals

Choose a large constant $K\ge\max(4,k_0)$ depending only on $J,k_0$, to be specified below, then take $\beta=1/(10K+10)$. Keep the zero rows. For the remaining $p-N$ rows use the probability measure $\rho$ of the true sign vectors. On the sign cube write $\psi_S(v)=\prod_{i\in S}v_i$. For $0<|S|\le K$,
$$
          |\mathbb E_\rho\psi_S|\ll_K p^{-1/2}+N/p
$$
by the complete character bound for a product of distinct linear factors and omitting the $N$ shifts. See the [general-degree theorem](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean). Put $\lambda=N/(p-N)$, and let $U$ be uniform probability on the full cube. Define
$$
 \nu=\lambda\delta_{\mathbf1}+
      \left(1-\lambda+\sum_{0<|S|\le K}
            (\mathbb E_\rho\psi_S-\lambda)\psi_S\right)U .
$$
The density in parentheses is $1+o(1)$ uniformly because $N^K(p^{-1/2}+N/p)=o(1)$. In particular it is nonnegative. Orthogonality gives the required moments through order $K$ and hence all pattern counts through that order by expansion of the pattern indicators. Use $(p-N)\nu$ and the original zero rows for $\mu$. Its sign part after normalization is $o(1)$ in total variation from $U$, uniformly on all restrictions and signings. All coefficients are rational. For at most $K$ sites any row statistic has exactly its old sum, proving (1) and the signed bounds in this range.

## The lowest order on the cube

Take $a>K$. Each polynomial has a unique expansion
$$
      G(Z)=\sum_{\alpha}g_\alpha(Z)\prod_i(Z_i^2-1)^{\alpha_i},
           \qquad g_\alpha\ \text{multilinear},\quad
           \deg g_\alpha\le j-2|\alpha|.
$$
This follows by triangular change of basis from $Z^{2\alpha+b}$ for $b_i\in\{0,1\}$. Let $c$ be the least $|\alpha|$ with $g_\alpha\ne0$. At each sign vector the order is at least $c$, with equality if any $g_\alpha$ at this level is nonzero there. Indeed the degree-$c$ terms have distinct monomials with coefficients $g_\alpha(v)\prod_i(2v_i)^{\alpha_i}$.

If $2c=j$, then $G$ is a homogeneous polynomial of degree $c$ in the $Z_i^2-1$. The order on every sign vector is exactly $c$. For a row with its zero at coordinate $i$ let $h_i$ be the largest exponent of $Z_i^2-1$ occurring. The order there is exactly $c-h_i$ since that factor has constant term $-1$ and the leading monomials in the other variables are distinct. There is one such zero row for each retained site and $\sum h_i\ge c$. The total is at most $pc-c=jd$. This also covers constants.

Suppose $2c<j$. Fix a nonzero $g_\alpha$ of level $c$, and let $s$ be the number of coordinates in the support of $\alpha$. On the other $a-s$ coordinates it is symmetric by uniqueness of the expansion. Choose values $\pm1$ for the $s$ coordinates that leave a nonzero multilinear polynomial, possible by interpolation. On a layer with $l$ positive entries among the remaining coordinates the elementary symmetric polynomial of degree $i$ has value
$$
                       [X^i] (1+X)^l(1-X)^{a-s-l}.
$$
As a polynomial in $l$ it has degree $i$ and leading coefficient $2^i/i!$, by expanding $(1+2X/(1-X))^l$. Consequently $g_\alpha$ on these layers is a nonzero polynomial in $l$ of degree at most $j-2c$. The characteristic is larger than $a$ and $J$. Varying $l$ covers all but $s$ of the possible total counts of positive entries. On any layer where one sign vector has order $c$, the whole layer has that order by symmetry of $G$. Thus at most $s+j-2c\le J$ layers can have larger order.

The largest uniform layer has probability $O(1/\sqrt a)$ by the central binomial coefficient estimate. Since multiplicity never exceeds $j$, the mean charge on the sign part is at most
$$
                 c+O(J^2/\sqrt K)+o(1).
$$
The retained zero rows change this upper bound by at most $JN/p$. Choose $K$ large enough to make the constant error below $1/4$. As $c\le(j-1)/2$, the bound is strictly below $jd/p$ for large $p$. This proves (1) in all cases.

## All determinant budgets

It remains to verify the fourth property for $a>K$. Write $W$ for the sum of a signed restricted row, $z$ for its number of zeros and $r=a-2x$. Let $s$ now denote the minority count of the chosen site signs and put
$$
         D_x=x(d+a-2x)-(x-s)_+(a-x-s)_+ .
$$
The required inequality is $\sum\mu(v)(W^2-(r-z)^2)_+\le4D_x$. At $r=0,1$ the charge is $W^2$ minus its parity bit. Its sum is unchanged by the construction, since second moments and zero rows are unchanged and the parity bit depends only on $a-z$.

For $r\ge2$, the mean square is at most $a$ by exact two-site marginals. Also
$$
                 4D_x/p\ge 4x(d-x)/p\ge a-r-O(N^2/p).
$$
Thus it suffices that the mean of $\min(W^2,(r-z)^2)$ be at least $r+1/2$. The expectation differs by $o(1)$ from the uniform sign cube with $z=0$, even with the bound $N^2$ on the integrand, by our choice of $\beta$. For a fixed sufficiently small $\alpha>0$ and $K$ sufficiently large, the largest-layer estimate gives $\Pr(|W|\ge\alpha\sqrt a)\ge3/4$ uniformly for $a>K$. For $2\le r\le\alpha\sqrt a$ this gives at least $3r^2/4\ge r+1$. For $\alpha\sqrt a<r\le\alpha^2a/2$ it gives $3\alpha^2a/4\ge r+1$. For larger $r$ the uniform sign tail costs at most $2a^2\exp(-\alpha^4 a/8)$ in passing from the full mean square $a$ to the truncated one, by the exponential moment bound $(\cosh u)^a\le e^{au^2/2}$. This is less than $1$ after enlarging $K$, and $a-r=2x\ge2$. These choices of $K$ are independent of $p$.

The construction preserves even the exact joint distribution on any fixed number of sites after averaging over shifts. It shows why a stronger test must exploit more than these bounded-degree symmetric multiplicities and the separate determinant budgets. The [integer lift criterion](paley-integral-rs.md) is one way to keep the shift labels.
