# Recovering the Paley determinant from contacts off a prescribed square

Use $n=p+1$, $d=(p-1)/2$, $a=|A|=2h$, $1\le h<d$, $M=h(d-h)$ and the [two-block determinant](paley-jet-area.md) $R=R_A$ of bidegree $(M,M)$ on ordered roots. We work over the algebraic closure. At **both orderings** of each rational squarefree quadratic $Q$, impose just the linear conditions that the local exponent support lie in the upper convex polygon $P_Q$ of [formula (5)](paley-jet-area.md#the-local-support-in-the-two-root-coordinates). These conditions use the absolute quadratic character sums and endpoint flags. They do not prescribe any nonzero coefficient.

**Recovery theorem.** The biforms of bidegree $(M+j,M+j)$ satisfying all conditions, $0\le j<h$, are exactly the multiples of $R$ by arbitrary biforms of bidegree $(j,j)$. At $j=h$ there is a coprime solution. Symmetry is unnecessary.

**Erasing a square.** Let $h\ge2$, $B$ be disjoint from $A$, $b=|B|\ge2$. If
$$
                  p>6h+2h(h^2+2)b(b-1),                               \tag{1}
$$
then at bidegree $(M,M)$ the space is still exactly the line spanned by $R$ after dropping **all** conditions at the distinct pairs in $B^2$. In particular this works when $a,b\asymp p^\beta$, $0<\beta<1/5$, for large $p$.

The point of the erasure is to separate recovering a statistic from estimating it. With only the target conditions, Hermite interpolation can imitate any sign table in this range. With only the complementary conditions, linear algebra determines the genuine determinant up to a scalar, and thus its axis orders recover the fourth trace on the target. The argument gives no power saving on those orders.

## A companion of the least possible coprime degree

Choose a rational chart with $A$ finite. Put $V=(u^j)_{u\in A,0\le j<h}$, $a_u=(X-u)^d$, $b_u=(Y-u)^d$. A diagonal matrix with entries $a_u$ is denoted by $[a]$. Use the normalizations
$$
 R=\frac{\det[[b]V\mid[a]V]}{(X-Y)^{h^2}},\qquad
 S=\frac{\det[V\mid[ab]V]}{(X-Y)^{h(h-1)}}.                              \tag{2}
$$
The first follows by triangular changes in the derivative blocks. For the second use homogeneous source monomials of degree $h-1$ and the two linear forms for the roots. Rescaling a rational source lift acts the same on both blocks since the extra exponent is $2d=p-1$. Changing root coordinates thus changes only the trivializations and a constant. The numerator has bidegree $(hd,hd)$.

Write $\Lambda(U)=\prod_{u\in A}(U-u)$ and $c_u=1/\Lambda'(u)$. Up to a nonzero constant the numerator of $S$ equals
$$
                    \det K,\qquad K_{ij}=\sum_u c_u u^{i+j}a_u b_u.
$$
Indeed the $h$ linear functionals with coefficients $c_u u^i$ are independent and have common kernel the column space of $V$ by Lagrange interpolation. Taking the determinant after projection proves the claim.

Set $Y=X+w$ and use the basis $(X-U)^i$ in both arguments of $K$. Since $u^p=u$,
$$
                    a_u b_u=\frac{X^p-u}{X-u}
                         \left(1+\frac w{X-u}\right)^d.
$$
The coefficient at $w^k$ vanishes for $k<i+j$ by the same interpolation identity, since the polynomial degree in $u$ is at most $2h-2$. At $k=i+j$ it is $\binom d{i+j}(X^p-X)/\Lambda(X)$ by partial fractions. Hence the determinant has order at least $h(h-1)$ and
$$
     S(X,X)=c\left(\frac{X^p-X}{\Lambda(X)}\right)^h,\qquad c\ne0.       \tag{3}
$$
For nonvanishing, scale row $i$ of the matrix $\binom d{i+j}$ by $\prod_{k=1}^{h-1}(i+k)/\binom di$. The columns become evaluations at $i$ of
$\prod_{k=0}^{j-1}(d-Z-k)\prod_{k=j+1}^{h-1}(Z+k)$. They form a basis in degree below $h$ by evaluation at $d-i$, giving a triangular matrix with nonzero diagonal since $h<d$. This includes entries for which $i+j>d$.

It follows that $S$ is a symmetric biform of bidegree $(M+h,M+h)$. Its diagonal zeros are exactly the exterior rational labels, including infinity by homogenization. Those of $R$ are $A$. Every positive-degree component meets the diagonal, proving coprimality. Here and below we use the [intersection formula on the product of two lines](https://arxiv.org/pdf/1612.09382#page=5), $(a,b)\cdot(c,e)=ae+bc$.

### Why a common zero has rational unordered roots

There is a separate arithmetic proof off the diagonal. For distinct roots $x,y$ use a rational chart making both and $A$ finite. Singularity gives polynomials $P,Q,L,D$ of degree below $h$ with $P,Q,D$ nonzero and
$$
       (x-u)^d P(u)=(y-u)^d Q(u),\qquad
       L(u)=(x-u)^d(y-u)^d D(u)\quad(u\in A).
$$
Neither block in the first determinant loses rank at a single endpoint, since at least $2h-1$ distinct sites remain. Using $(u-x)(x-u)^{2d}=u-x^p$ and the analogous identity for $y$ gives
$$
 (U-x)LQ=(U-x^p)DP,\qquad (U-y)LP=(U-y^p)DQ.
$$
They hold identically since each side has degree below $2h$. Eliminate $L,D$ to obtain
$$
               (U-x^p)(U-y)P^2=(U-y^p)(U-x)Q^2.                        \tag{4}
$$
Comparing the parities of orders at $x,y$ forces Frobenius to fix or swap the two roots. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyJetCompanion.lean) proves this implication directly from the kernel equations over any extension field with rational sites.

## Why the companion satisfies the local conditions

At a squarefree rational form with roots $t,s$, use the previous notation $\alpha,\beta,z,r$ and parameters $X=t+x,Y=s+y$ over the algebraic closure. Only $r>0$ matters. In the bilinear form represented by $K$, each ordinary site has its central sign multiplied by the value at $U=u$ of
$$
                  Z(U)=
             \left(1+\frac{x}{t-U}\right)^d
             \left(1+\frac{y}{s-U}\right)^d .
$$
This holds also for conjugate roots because $(t-u)(s-u)$ is rational. Take the majority sign as baseline. Every minority site contributes a correction of rank one. There are $h-z-r$ such sites in the split case, $h-1-r$ in the nonsplit case.

For the baseline sum over ordinary sites, apply partial fractions coefficientwise to $f(U)g(U)Z(U)/\Lambda(U)$ for $\deg f,\deg g<h$. It decays as $O(U^{-2})$, so the sum of the simple-pole coefficients at ordinary sites is the negative sum of the residues at $t,s$. In the split case put $\alpha_0=\alpha,\beta_0=\beta$, and in the nonsplit case put $\alpha_0=\beta_0=0$. The coefficient of $f^{[i]}(t)g^{[j]}(t)$ has $x$-order at least $i+j+1-\alpha_0$ since $\Lambda$ has order $\alpha_0$ there. The actual omitted endpoint term, if present, is a multiple of $f(t)g(t)$ and respects that bound. The same holds at $s$ in $y$.

Factor $K$ through the evaluations at minority sites and the two lists of Hasse coefficients. The middle matrix is block diagonal with a scalar for each minority and one block per root. In Cauchy–Binet a nonzero term selects the same number of row and column indices from each block, all distinct within each list. Selecting $k,l$ at $t,s$ therefore costs at least $k(k-\alpha_0), l(l-\beta_0)$ in the two variables. In the split case $k+l\ge r+z$. Taking positive parts of $k-\alpha,l-\beta$ gives domination of a required vertex. In the nonsplit case $k+l\ge r+1$. When $k+l=r+1$ and $k,l>0$, $(k^2,l^2)$ is the midpoint of consecutive vertices $(i(i+1),(r-i)(r-i+1))$ for $i=k-1,k$. Axis cases dominate the endpoints. Higher costs remain in the polygon. The diagonal denominator is a unit here.

The [area sum for one determinant](paley-jet-area.md#contacts-of-a-single-determinant) is $M(M+h)$ on unordered quadratics. Doubling this for both orderings gives precisely $R\cdot S$. The local length bound therefore forces
$$
                        I_{(t,s)}(R,S)=e(P_Q)                          \tag{5}
$$
at each ordered rational quadratic, with no remaining intersections.

## Splitting and reducedness

There is no vertical or horizontal component. At a fixed first root in any chart the corresponding block has rank $h$. Project the vector of shifted powers $((Y-u)^{d+h-1})_{u\in A}$ away from that block. Its $h$ coordinates in the quotient are independent polynomials, since the original $2h$ shifted powers are independent by the Vandermonde in their top $2h$ coefficients. Their Wronskian is nonzero by choosing a basis of distinct degrees below $p$ and taking the leading Vandermonde coefficient. This proves the claim by the derivative definition of $R$.

For every rational $t\notin A$, the fiber $R(t,Y)$ splits completely over the prime field. Its value on the diagonal is nonzero. By the exact axis orders in the [contact formula](paley-jet-area.md#the-local-support-in-the-two-root-coordinates), the rational off-diagonal roots already contribute
$$
          \frac14\left(\sum_{s\ne t}G(t,s)^2-a\right)
                   =\frac{pa-a^2-a}{4}=M
$$
counting multiplicity. The $a$ subtracted inside the parentheses accounts for odd values at $s\in A$.

Every component meets this fiber, and at each meeting point the compact edge polynomials of $R$ are binomials with both endpoint coefficients nonzero. Indeed the stronger coordinatewise support in the contact formula rules out intermediate monomials on an edge. The exponent increments have absolute values between one and $2h$, hence the binomials have no repeated Laurent factors in characteristic $p$. If a component were repeated, take an edge of its own local lower polygon. Such an edge exists since the component is not a coordinate fiber, so its two axis restrictions have finite positive orders. At this weight the initial form of the product would have a repeated nonunit Laurent factor. This proves geometric reducedness.

## Spending the intersection degree on each component

If $C$ is a geometric component of $R$ and a germ $H$ has support in $P_Q$, then
$$
                    I_{(t,s)}(C,H)\ge I_{(t,s)}(C,S).                    \tag{6}
$$
Allow an infinite length on the left. To see this, replace $S$ locally by $S+\lambda H$ with generic scalar $\lambda$. For each of the finitely many components, the intersection length is at most its value for $S$, and also at most that for $H$ when finite. Indeed if a special length is $m$, truncate modulo the $(m+1)$st power of the maximal ideal. The quotient dimension there is at most $m$ for generic $\lambda$ by matrix rank, considering the whole projective pencil. It is then the actual length, since otherwise every one of the first $m+1$ graded pieces would be nonzero. But the generic sum over components is at least $e(P_Q)$ by the polygon bound, and by (5) the sum for $S$ is exactly $e(P_Q)$. Additivity of local intersections therefore gives (6) on each component.

Consequently a component of bidegree $(c,e)$ absent from a competitor of bidegree $(M+j,M+j)$ would require
$$
                     (M+j)(c+e)\ge C\cdot S=(M+h)(c+e).
$$
For $j<h$ every component must divide the competitor. Reducedness proves the recovery theorem. Conversely every multiple of the stated degree satisfies the upper polygon conditions.

## Degree of a component that is not a graph

We need a lower bound on $c+e$, only in the case $c+e<p$. Interchange the roots if necessary to have $e\ge c$. Write $F(X,Y)$ for an affine equation of $C$. Both degrees are positive, and $F_Y$ is nonzero since $e<p$. There are at least
$$
                         N_C\ge e(p-a)-2ce                              \tag{7}
$$
distinct rational affine points. Indeed on each finite exterior vertical fiber there are $e$ roots counted with multiplicity, all rational by splitting. Use the homogeneous partial of the bihomogenization of $F$ with respect to the numerator coordinate of $Y$. It has bidegree $(c,e-1)$ and on the affine chart is $F_Y$, so cannot contain $C$. At each point of vertical fiber multiplicity $m$ the intersection length with this partial is at least $m-1$ by quotienting further by the vertical parameter. This works also at $Y=\infty$, where the partial on a fiber in reciprocal coordinate $w$ becomes $e f(w)-w f'(w)$ for the local equation $f$. Thus passage to distinct points loses at most $(c,e)\cdot(c,e-1)=2ce-c$. Only now discard the at most $c$ distinct points on $Y=\infty$, proving (7).

Consider the derivative $\partial=F_Y\partial_X-F_X\partial_Y$, the row $v=(1,X,Y,XY)$ and
$$
                     W=\det(v,\partial v,\partial^2v,v^{(p)}),
$$
where the rows are stacked and the last row is the entrywise $p$th power. Suppose the entries of $v$ are linearly independent on $C$. The ordinary Wronskian of the first four derivative orders is nonzero there. At a smooth affine point with $\partial$ nonvanishing, choose a basis with distinct vanishing orders. Each order is at most $c+e<p$ by intersection with a section of bidegree $(1,1)$. The first Vandermonde coefficient is a unit. Now if $W$ vanished identically, the Frobenius row would be a linear combination of the first three over the function field. Differentiating the relation and using independence of the first four derivative rows forces the coefficient of $\partial^2v$ to vanish, then that of $\partial v$. Proportionality of $v^{(p)}$ to $v$ contradicts the nonconstant coordinate $X$.

At every smooth point counted in (7) the Frobenius row agrees with the constant row of the local Taylor expansion modulo order $p$. The first three rows recover that constant row modulo order three, since $\partial$ is a unit times ordinary differentiation in a local parameter. Thus $W$ has order at least three. At a singular point both derivative rows and the row $v^{(p)}-v$ vanish, so $W$ lies in the third power of the maximal ideal and contributes at least three as well. Its bidegree is at most $(p+3c,p+3e)$ since $\partial$ increases the degrees by at most $(c-1,e-1)$. Therefore
$$
             3N_C\le p(c+e)+6ce,\qquad
             p(2e-c)\le 3ae+12ce.
$$
In particular $c\ge(p-3a)/12$. Including the case $c+e\ge p$, we have shown
$$
             c+e\ge(p-3a)/6                                           \tag{8}
$$
unless $C$ is a fractional-linear graph, the only remaining possibility for dependent entries of $v$.

Such a graph $Y=g(X)$ is defined over $\mathbb F_p$ in the range (1), as three rational exterior inputs have rational images. It differs from the diagonal by (4) of the [original construction](paley-jet-area.md#a-single-plane-polynomial). Its fixed points belong to $A$ and are distinct. To justify the latter, at $(u,u)$ with $u\in A$ the multiplicity of $R$ equals the diagonal order $d-h$. Translate $u$ to zero. The row functions in the alternant then have a basis with initial degrees $0,1,\ldots,2h-2,d+h-1$ by the Vandermonde on the other nonzero sites. Dividing by the full Vandermonde leaves total degree at least $d-h$ even after confluence. The diagonal restriction attains equality, so no component is tangent to the diagonal there.

Moreover $g$ preserves $A$. If exactly one endpoint of a pair on this graph belongs to $A$, the contact has $z=1$. Every compact edge then has one odd and one even increment in absolute value. The weight $(1,1)$ has a unique minimizing vertex with nonzero coefficient. A graph branch with both parameter orders one cannot lie in that zero set. This rules out the mixed pair.

## Erasing the prescribed pairs

Suppose that $H$ satisfies all the required conditions away from the erased pairs and is missing a nongraph component of $R$. By (6) the missing contacts must account for at least $h(c+e)$ units of intersection. Each erased pair can remove at most the full local length from (5), namely $(r^4+2r^2)/3\le h^2(h^2+2)/3$. Thus
$$
                    h(c+e)\le b(b-1)h^2(h^2+2)/3,
$$
contradicting (8) and (1).

Remove all nongraph factors from $R,H$, leaving a product of $m$ distinct graphs and a competitor $H_0$ of bidegree $(m,m)$. There are at most $a(a-3)/2$ graphs. Send one fixed source point to infinity. Every resulting affine map preserving the remaining $a-1$ sites fixes their mean, since $a-1<p$. This must be its other fixed point. Choose a third site. Its image has at most $a-3$ possibilities since the map is nonidentity. Three images determine a projectivity. Sum over the first fixed point and divide by two.

For each graph there are at least $p+1-a-b$ rational pairs on it with both endpoints exterior and first endpoint outside $B$. At each such pair the order of $H$ is at least the order of $R$ by the exact contact vertices. Thus $H_0$ vanishes there after cancelling the nongraph factors. Since (1) and $h,b\ge2$ imply $p+1-a-b>a(a-3)\ge2m$, intersection with a graph forces that graph to divide $H_0$. This proves the erasure statement.

## A remaining question on one fiber

There is a concrete local signature of large correlations. For exterior rational $t\ne s$, let $\rho(t,s)$ be the largest order of $X-t$ on a branch of $R$ at $(t,s)$ with $Y-s$ a uniformizer, or zero when none exists. Then
$
                    \rho(t,s)=\max(0,|G(t,s)|-1).
$
Indeed if $r=|G(t,s)|/2>0$, the first two vertices are $(0,r^2)$ and $(1,(r-1)^2)$. Put $Y=s+y,X=t+y^{2r-1}z$ and divide by $y^{r^2}$. At $y=0$ the result is linear in $z$ with both coefficients nonzero. Its unique nonzero root lifts uniquely as a formal series by the simple-root criterion. A larger order would leave the constant vertex as the sole minimum. For $r=0$ the point is off the curve. In particular $|G|\ge4$ singles out a smooth branch defined over $\mathbb F_p$ on a nongraph component. The branch need not be a smooth point of the entire curve.

A sufficient new estimate would be the following. For arbitrarily small fixed $\beta>0$, take even $m\asymp p^\beta$. For every disjoint pair of $m$-sets $A,B$ find **one** $t\in B$ for which at most $m p^{-\eta}$ other $s\in B$ satisfy $\rho(t,s)\ge m p^{-\theta}$, with fixed $\eta>0$ and $0<\theta<\beta$.

To see sufficiency fix $A$ and a disjoint partner of size $N=m^2$. Join two labels satisfying that large-order inequality. Choose an $m$-subset maximizing the internal edge count. By the proposed estimate it has a vertex of internal degree at most $m p^{-\eta}$. Replacing that vertex by any outside vertex shows that each outside vertex has at most $m p^{-\eta}+1$ neighbors in the block. Remove it and iterate. The ordered edge density is $O(p^{-\eta}+1/m+m/N)$. All other off-diagonal entries have magnitude at most $m p^{-\theta}+1$. Hence the fourth trace divided by $m^2N^2$ is $O(p^{-\eta}+p^{-2\theta}+1/m+m/N)$, giving a power saving by Cauchy. For larger sets sample disjoint blocks of these two sizes. Equivalently, first separate the original sides by a random bipartition, keeping the first side in the first part and the second side in the other. Each off-diagonal pair is kept with probability $1/4$ and diagonal entries vanish. The probability of either retained side falling below one quarter of its original size is $O(1/\min(|A_{\rm orig}|,|B_{\rm orig}|))$ by variance. Uniform block sampling on the remaining event preserves the normalized weighted sum in expectation. Choose $2\beta$ strictly below the original size exponent. This would prove unrestricted discrepancy. The one-fiber estimate is open.

## Small fields and verification

The size restrictions cannot simply be discarded. At $p=5$, $A=\{0,1\}$, $B=\{2,4\}$, $M=1$, the nontrivial conditions occur only at the two orderings of each of $\{2,4\}$ and $\{3,\infty\}$. Erasing the former leaves two independent linear conditions on four coefficients, giving dimension two.

The [finite probe](../../../scripts/probes/probe_paley_jet_companion.py) computes nullities over the prime field using both coordinates for conjugate-root conditions, all ordered monomials and all lattice points strictly below the polygon. It checks the full spaces at degrees from $M-1$ through $M+h$ and records the small-field counterexample among the two-label erasures. These finite examples are outside the sufficient range (1). The interpolation implication (4) is formalized. The geometric arguments and the recovery and erasure theorems are written proofs.
