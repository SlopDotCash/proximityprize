# Comparing inverse squares across projective charts

The [square-root split](paley-iterated-roots.md) uses one branch at infinity. Here the two branches can vary among a common set of sites. We obtain an exact rule for every product of these comparisons. At random branches it separates products with power cancellation from products recovering precisely the original operator norm or a rank-one matrix.

## The identity

Take distinct finite labels $x,y$ and distinct branch sites $t,r$. Suppose we have nonzero field roots
$$
  u_x^2=x-t,\quad c_x^2=x-r,\qquad u_y^2=y-t,\quad c_y^2=y-r .
$$
Write $s_x=u_x+c_x$, $s_y=u_y+c_y$ and $d=r-t\ne0$. Then
$$
 (u_x-u_y)(u_x/c_x-u_y/c_y)
 =-\frac{d(s_x-s_y)^2}{2s_xs_yc_xc_y}(c_x+c_y).                      \tag{1}
$$
Indeed $u_x=(s_x+d/s_x)/2$ and $c_x=(s_x-d/s_x)/2$, and likewise at $y$. All denominators are nonzero and $s_x=s_y$ would imply $x=y$. Thus the comparison removes the entire $t$ dependence except for a scalar and two vertex signs. Those signs include $\chi(s_xc_x)$ and $\chi(s_yc_y)$.

[PaleyChartTriangle](../../../ArkLib/Research/ProximityGap/Frontier/PaleyChartTriangle.lean)
checks (1) after multiplying by the denominators and by $c_x-c_y$.
The theorem also checks the resulting three-sign identity for any
multiplicative character trivial on nonzero squares.

Write $M\sim M'$ for equality up to multiplication by row signs, column signs and a global sign. Write $P(x,y)=\chi(x-y)$, and choose one root $u_{i,x}^2=x-t_i$ per site $x$ and finite branch $t_i$. Set $u_{\infty,x}=1$, $P_i(x,y)=\chi(u_{i,x}-u_{i,y})$ for finite $i$, and $P_\infty=P$. For distinct branches let
$$
 Q_{ij}^\pm(x,y)=\chi(u_{i,x}/u_{j,x}\ \pm\ u_{i,y}/u_{j,y}) .
$$
Then
$$
                Q_{ij}^-\sim P P_i P_j,\qquad Q_{ij}^+\sim P_iP_j . \tag{2}
$$
For finite $i,j$ the first identity follows from (1) and $(c_x+c_y)(c_x-c_y)=x-y$. The quotient of the two signs is equivalent to $P$ by the projective difference identity. Swapping $i,j$ only introduces vertex signs and a possible global sign. With one infinite index (2) follows directly. All products in this note are entrywise.

For any multigraph of comparisons indexed by edges, use a coherent choice of roots at each vertex of the graph. Let $b$ count the minus edges, $d_i$ be the degrees, and $I$ the finite vertices of odd degree. Then
$$
              \prod_{e} Q_e\sim P^{b+d_\infty}\prod_{i\in I}P_i .    \tag{3}
$$
In particular the product of three difference signs on a triangle always recovers the original character up to vertex signs. This cannot be treated as a cancellation estimate, even if each individual edge and each pair has power-small operator norm.

## Uniform estimates on a common domain

Let $A,B$ be disjoint sets with sizes $m,n\ge p^\beta$, $0<\beta\le1/2$ fixed. Choose $k=\lfloor (\beta/32)\log_2 p\rfloor$ independent uniform finite branches and include infinity. Retain the sites $A',B'$ at which **all** finite radicands are nonzero squares. With probability $1-o(1)$ the branches are distinct and
$$
 |A'|=(1+o(1))2^{-k}m,\qquad |B'|=(1+o(1))2^{-k}n,\qquad
 \mathbb E_{A'\times B'}P=\mathbb E_{A\times B}P+O(p^{-\beta/4}).
$$
On this same event, simultaneously for every graph, choice of signs and coherent choice of roots after seeing all the branches, the normalized operator norm on $A'\times B'$ of the product in (3) is

* at most $p^{-\beta/8}$ if $I\ne\varnothing$,
* exactly one if $I=\varnothing$ and $b+d_\infty$ is even,
* exactly the normalized operator norm of $P$ there otherwise.

The last two claims follow directly from (3). For the size and mean estimates expose branches in order. Membership at a new branch has indicator $(1+\chi(x-t)-\mathbf1_{x=t})/2$. The variance estimates for sizes and bounded weighted means in the [split proof](paley-iterated-roots.md#preserving-the-signed-average) apply after compensating by a factor two per side. The singleton corrections cost $O(1/M+1/N)$ at current sizes $M,N$. While both sizes are at least $p^{31\beta/32}/2$ the mean square errors are $O(p^{-31\beta/32})$. At threshold $p^{-\beta/3}$ and $O(\log p)$ steps, Chebyshev and induction give the stated conclusions. In particular removing the condition for any one branch leaves both sizes at least $p^{31\beta/32}/2$.

Fix a canonical square root for every nonzero square. To bound the first case initially use those roots. For each nonempty $I$ choose $i\in I$ deterministically. Condition on all other branches and use their common domain $X,Y$ of sizes $M,N$. Assume these meet the preceding lower bound, as otherwise we can charge failure to the size event. The remaining mask $P^e\prod_{j\in I\setminus\{i\}}P_j$ is fixed for each $e\in\{0,1\}$. Apply the arbitrary-mask estimate (1) of the split proof at branch $i$. Our matrix is a submatrix of the lifted matrix, selecting one root per retained site. For either exponent the probability of exceeding $p^{-3\beta/16}\sqrt{MN}$ in operator norm is $O(p^{-7\beta/32})$. Union over at most $2^{k+1}$ choices still costs $o(1)$. For normalization one can even use $\sqrt{MN/(|A'||B'|)}\le(1+o(1))2^k$.

Finally flipping a canonical root at exactly one endpoint of an edge $(x,y)$ replaces its difference sign by the sum sign, up to a row sign when the first root is flipped. Thus changing the roots in $\prod_{i\in I}P_i$ contributes vertex signs and $P(x,y)^{a_x+a_y}$ with $a_x,a_y$ the parities of the number of flips at their sites in $I$. Split each side by this one bit. Every block is a restriction of a previously controlled matrix for one of the two exponents. Summing the four operator bounds and absorbing the constant proves the claim.

In fact the first bound, for $I\ne\varnothing$, holds even for **independent choices of roots per comparison**. The ratio $Q_{ij}^+/Q_{ij}^-$ equals a fixed scalar sign times $P$ exactly, since all nonconstant denominator factors in the projective difference are squares on the common domain. Every change of a ratio root at one site therefore contributes at most a vertex sign and a power of $P$ controlled by the flip bit. Summing the bits over all comparisons still requires only one partition bit per site. In the even-degree case the exact statements require coherent choices, since independent choices can switch the exponent of $P$ between blocks.

These estimates give no power bound on the original discrepancy. They show exactly where arguments comparing different square decompositions in a closed cycle return to the original matrix.

## An algebraic obstruction even with mismatched charts

Here is a precise scope in which the circularity is unavoidable. Work over $K=\overline{\mathbb F_p}$ with independent indeterminates $X,Y$. Adjoin to $K(X,Y)$ the radicals $u_i(X)^2=X-t_i$, $u_i(Y)^2=Y-t_i$ at any distinct finite branches and retain the infinity convention. For each factor allow
$$
       a\,u_i(X)/u_j(X) \;\pm\; b\,u_h(Y)/u_l(Y),
       \qquad a,b\in K^\times,\quad i\ne j,\quad h\ne l.                \tag{4}
$$
Suppose a product of these factors is $X-Y$ up to a square in the extension and nonzero functions of the individual lifted variables. Then the subproduct with $(i,j)=(h,l)$ and $a^2=b^2$ alone already gives $X-Y$ up to the same types of factors. In particular the other comparisons cannot furnish an algebraic replacement for a matched cycle with an odd number of differences. Here a cycle with an odd number of differences can include a pair of opposite comparisons on a repeated edge.

Indeed the radicals are independent by valuations on the vertical and horizontal lines. Above the diagonal one can take every assignment $u_i(Y)=(-1)^{e_i}u_i(X)$ at the generic point, $e_\infty=0$. Explicitly send $Y$ to $X+z$ in the Laurent series field over $K(X,(u_i(X))_i)$ and take the unique series roots with the prescribed constant terms. Each assignment gives an embedding since the independent quadratic extensions have their full degree. Individual-variable factors have order zero at $z=0$.

A factor can vanish at such a point only if the two squared rational functions coincide on the diagonal. Their simple zeros and poles force $(i,j)=(h,l)$ and then $a^2=b^2$. Absorb the coefficient signs into these matched comparisons. Their zeros are simple since the squared rational functions are projectivities and the complementary sign gives a nonvanishing factor. Modulo two, the valuation of the entire product is therefore
$$
                 b_-+\sum_{i\ne\infty} d_i e_i ,
$$
where $b_-$ counts matched differences and $d_i$ are the matched graph degrees. This must be one for every assignment. Thus all finite degrees are even, the infinite degree is also even by the degree sum, and $b_-$ is odd. The field identities proving (2) and (3) apply verbatim modulo squares and individual-variable factors. They give the assertion.

This last argument concerns square classes of rational functions. It does not exclude accidental identities on finite supports or a cancellation argument using inequalities.
