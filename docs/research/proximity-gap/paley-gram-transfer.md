# A Gram bound with the diagonal removed

Fix a nonempty set $A$ in an odd prime field and write $m=|A|$. Put
$$
 c_y(x)=\chi(x-y),\quad c_\infty(x)=1,\quad
 b_y=\mathbb E_{x\in A}c_y(x),\quad K_{yz}=\mathbb E_{x\in A}c_y(x)c_z(x).
$$
The objective is to bound the number of large original responses $b_y$. Let
$$
 S_r=\sum_{y\in\mathbb F_p} b_y^{2r},\qquad
 V_r=\sum_{y\ne z\in\mathbb P^1(\mathbb F_p)}K_{yz}^{2r}
$$
with ordered pairs. For every integer $r\ge1$,
$$
                        S_r^2+S_{2r}\le V_r.                           \tag{1}
$$
The extension-field argument below gives, for fixed $r\ge3$ and $D=2r-2$,
$$
 \begin{aligned}
 V_r&\le (B-1)p+O_r(1+p^3m^{-r}),
   &B&=\frac{D(D-1)(D-3)}{3D-4},\\
 V_3&=O(1+p^3m^{-3}).                                                \tag{2}
 \end{aligned}
$$
In particular $V_5\le13p+O(1+p^3m^{-5})$. This saves one power of $p$ in the error of the [earlier estimate](paley-four-traces.md). At $r=3$ a count of repeated labels removes the entire linear term. Its error still dominates the elementary response bound $S_r\le p/m$ after taking a square root.

## Why tangent lines help

The obvious sum over all pairs pays for $p$ diagonal terms, even when almost every original response is tiny. Instead test the Gram matrix against the vector $w_y=b_y^{2r-1}$. This makes the tangent to the power function at $b_yb_z$ the right one to sum. The proof works for any finite family of real columns of second moment at most one, adjoining a single constant column to form $V_r$.

Write $u_y=b_y^{2r}$, with both indices finite throughout the next calculation. Cauchy–Schwarz applied to $\sum_y w_yc_y$ gives
$$
 S_r^2\le\sum_{y,z}w_yw_z K_{yz}.
$$
For $y\ne z$, convexity gives
$$
 2r w_yw_zK_{yz}-(2r-1)u_yu_z\le K_{yz}^{2r}.
$$
On the diagonal improve the right side and keep a bonus on the left,
$$
 2r w_y^2K_{yy}-(2r-1)u_y^2+u_y^2\le 2u_y.
$$
Indeed $r t^{r-1}\le1+(r-1)t^r$ for $t=b_y^2$, and $K_{yy}\le1$. The sum of the right sides counts exactly the ordered distinct pairs, as $K_{y\infty}=b_y$. Summing the left sides proves (1). For orthogonal unit columns and $r=1$ the bonus can be sharp, for instance with a single constant column among the original columns.

## Moving the trace multiplier

Use the [four traces and common spectrum](paley-four-traces.md#mixed-moments-have-known-signs) $X,Y,Z,T$ from a uniform ordered $2r$-tuple from $A$. Here $S_r$ always denotes the response moment above. Write $M=\mathbb E X^2$ and let $\pi$ be the probability of entirely even multiplicities. We have $\pi\le(2r-1)!!m^{-r}$, $M\le D^2+p\pi$ and
$$
 pM=V_r+p+1-m+m(1-1/m)^{2r}=V_r+p+O_r(1).
$$
In the disk inequality use $X\Re z+a\Re(z^2)$ with a constant $a\ge0$. For every tuple outside the all-even event it yields
$$
 2(X^2+aY)^2\le D\left(X^2(D-Y)-2aX(X+Z)+a^2(D-T)\right).             \tag{3}
$$
The largest terms on the exceptional event now grow like $p^2$. Indeed $|X|,|Y|,|Z|,|T|$ are at most $\sqrt p,p,p^{3/2},p^2$, respectively. Adding
$[2(1+a)^2+D((D+1)(1+a^2)+4a)]p^2$ on that event suffices.

Put $k=1-(2r-1)/p$, $k_4=1-(2r-1)/p^2$ and assume $p\ge 2r$. The closed-point expansion in the four-trace proof gives
$$
 \mathbb E X^2Y\ge k M,\quad \mathbb E XZ\ge0,\quad
 \mathbb E Y^2\ge k^2+2(1-1/p),\quad \mathbb E T\ge k_4.
$$
For the last two use that proof with multiplier $1$ in place of $X^2$. Average (3), divide by two, and absorb $O_{r,a}((1+M)/p)$ by the crude estimate on $M$. Writing $N=D(D-1)/2$ and $C=(D-3)(D+2)$ gives
$$
 \mathbb E X^4+((D+2)a-N)M-Ca^2/2
                \le O_{r,a}(p^{-1}+p^2\pi).                           \tag{4}
$$
Use $\mathbb E X^4\ge M^2$ and $a=B/(D-3)$. The resulting quadratic has root $B$ and negative other root. On $M\ge B$ it is at least $B(M-B)$. This proves the first estimate in (2).

## Six sampled sites

There is a second lower bound on $\mathbb E X^4$. Write $\sigma_y=\prod_i c_y(a_i)$ over projective labels and $J=p^{-1}\sum_y\sigma_y^2$. Thus $k\le J\le1$ and $\sqrt p X=\sum_y\sigma_y$. In the fourth power of this sum the contribution of all terms with a repeated label, divided by $p^2$, is exactly
$$
 3J^2-2J/p+(6J-8/p)(X^2-J)
             =(6J-8/p)X^2-3J^2+6J/p.
$$
The first two terms on the left count two pairs or a quadruple. For each ordered pair of distinct nonzero signs the triple and singleton contribute a coefficient $4$, and one further doubled label contributes $6(pJ-2)$. Each remaining product of four distinct labels has nonnegative expectation since the sites were sampled independently an even number of times. Hence
$$
                 \mathbb E X^4\ge(6k-8/p)M-3.
$$
At $D=4$ choose $a=1$ in (4). The coefficient of $M$ vanishes and $\mathbb E X^4\le3+O(1/p+p^2\pi)$. The lower bound gives $M\le1+O(1/p+p^2\pi)$, which proves the second estimate in (2).

## What remains

An all-positive rectangle of width $n$ forces $S_r\ge n$, so (1) gives $V_r\ge n^2+n$. A rectangle with relative bias $\delta$ forces $S_r\ge n\delta^{2r}$ by convexity. For small $m=p^\epsilon$ one can choose $r$ large enough to suppress the error of the first estimate in (2), but then the linear term stays. It permits $S_r$ of order $\sqrt p$. The second estimate does not let $r$ grow. Neither estimate gives a saving for all partners of size $p^\epsilon$.

Lean checks [the empirical inequality (1)](../../../ArkLib/Research/ProximityGap/Frontier/PaleyGramTangent.lean), and [the disk calculation (3) and finite summation with explicit inputs](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFourTraces.lean). The spectrum, mixed inputs, counting and asymptotic estimates are written mathematics. The [integer and rational checks](../../../scripts/probes/probe_paley_four_traces.py) cover $(p,r,m)=(7,3,4),(17,4,6),(19,5,5)$, including repeated labels and exceptional tuples.
