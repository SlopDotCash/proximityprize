# A dichotomy for one-parameter rational maps of Paley sets

A [common change of coordinates](paley-rational-amplification.md) can remove biases in tests involving two or more inputs. What if each new site is a rational function of just **one** old site, with a shared external parameter? The obstruction turns out to be exactly a common projectivity **on the outputs of two fixed maps**. In the other case one can count the exceptional walks in every fixed even trace.

Take a prime $p$ and
$$
       f_t(X)=A(t,X)/B(t,X),\qquad g_t(Y)=C(t,Y)/D(t,Y)
$$
of degrees bounded by $d$ in each variable, reduced over $\mathbb F_p(t)$ and nonconstant in $X,Y$ respectively. The maps and sets may depend on $p$. Assume $p$ sufficiently large in terms of $d$. Use any two nonempty sets $U,V\subseteq\mathbb F_p$, of sizes $m,n$, and put $N=\min(m,n)$. For a fixed real mask $|w(x,y)|\le1$, put
$$
        K_t(x,y)=w(x,y)\chi(f_t(x)-g_t(y))
$$
with zero at poles. Put $\rho_t=\|K_t\|_{2\to2}/\sqrt{mn}$. This controls signed discrepancy even with row and column weights chosen after $t$ of normalized second moment at most one.

**Dichotomy.** Exactly one of these two algebraic cases holds.

1. There are fixed rational functions $f_*,g_*$ and a common fractional-linear map $M_t$ over $\mathbb F_p(t)$ such that $f_t=M_t\circ f_*,\ g_t=M_t\circ g_*$. Outside $O_d(1)$ specializations the kernel on defined sites differs from the fixed kernel only by vertex and global signs, using homogeneous brackets at infinity.
2. The primitive determinant defined below depends on $t$. In this case for every fixed integer $k\ge2$ one has
   $$
        \mathbb E_{t\in\mathbb F_p}\rho_t^{2k}
                   \ll_{d,k} N^{1-k}+p^{-1/2}.                         \tag{1}
   $$

The second case below is characterized by a nonconstant determinant up to scaling. The *estimate alone* need not distinguish the two cases since the fixed kernel in the first may already have cancellation. Constants in (1) are independent of the sets, the coefficients and the preassigned mask.

For instance, if $N\ge p^\epsilon$ then, except for $O_d(p^{-\min(\epsilon,1/2)/2})$ of the parameters, $\rho_t\le p^{-\min(\epsilon,1/2)/8}$ by $k=2$. With mask one the estimate transfers up to a constant to ordinary sets of distinct finite output values, since each nonconstant map has fibers of size at most $d$. At most $O_d(1)$ parameters lose nonconstancy or have an identically zero denominator by specialization of coefficients and any nonzero minor of the coefficient pair. On each side lift a vector on the image to one representative per value. This preserves its unnormalized Euclidean norm, and the two image sizes are at least $(m-d)/d$ and $(n-d)/d$.

At very small sizes the higher traces give a stronger conclusion. If $N$ tends to infinity with $N\le p^{1/(2(k-1))}$ then $\rho_t\le N^{-1/2+1/k}$ outside $O_{d,k}(1/N)$ of the parameters. This follows from (1) by Markov's inequality. The loss from the square-root scale can thus be made arbitrarily small by taking a sufficiently small fixed size exponent and large fixed $k$.

## The algebraic test

Consider
$$
             H=A(t,X)D(t,Y)-B(t,X)C(t,Y)
$$
and remove its content as a polynomial in $X,Y$ over $\mathbb F_p[t]$. If what remains is independent of $t$, we are in case 1. Indeed the matrix of coefficients in the monomial bases in $X,Y$ is, up to scale,
$$
             U_t J V_t^{\mathsf T},\qquad
       U_t=[A\ \ B],\quad V_t=[C\ \ D],\quad
             J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
$$
where each column lists the coefficients of one polynomial. Both rectangular matrices have rank two. Specialize at a good $t_*$ in the field with the same ranks and nonzero content. Such a parameter exists by the degree bounds. The column and row spaces of the product give $U_t=U_* R_t$, $V_t=V_* S_t$ for invertible two-by-two matrices, and $R_t J S_t^{\mathsf T}$ is proportional to $J$. Since $R_t J R_t^{\mathsf T}=\det(R_t)J$, $R_t,S_t$ are proportional. This is exactly common postcomposition. Conversely common postcomposition scales the determinant by a scalar in $\mathbb F_p(t)$ after reduction, since reduced polynomial presentations of the same rational function differ by such a scalar.

Otherwise, over the algebraic closure take the product $L(t,X,Y)$ of all irreducible factors of the primitive determinant that depend on $t$. Each involves both $X$ and $Y$, and each occurs just once. Indeed over $\overline{\mathbb F}_p(t)$ a factor in $X$ alone would divide $A,B$, since $C,D$ are linearly independent. For a repeated mixed factor use
$$
    B\partial_X H-H\partial_X B=(B\partial_X A-A\partial_X B)D.
$$
The right side is nonzero because the degrees in $X$ are below the characteristic. It has no mixed factor. Primitivity and Gauss's lemma give the assertions in the polynomial ring. Thus $r=\deg_t L>0$ and $L$ is squarefree in $t$ over the function field of $X,Y$. A choice of scalar in $L$ does not affect any root count.

The distinction is sharp for a bound **uniform over fixed masks**. In case 1 take $w$ to be the sign of the bracket of fixed homogeneous lifts of $f_*(x),g_*(y)$. At each good specialization the transported signs cancel this mask up to endpoint and global signs. Choose the weights to undo those signs. Outside the poles the only zero entries are equal outputs. Each fiber has at most $O_d(1)$ points and there are only $O_d(1)$ poles on either side. The resulting mean is at least $1-O_d(1/m+1/n)$.

## Counting the exceptional closed walks

Here are the specialization details needed for high traces. It would not suffice simply to charge every walk containing an exceptional edge to a single loss of order $1/N$.

* Delete $O_d(1)$ rows $x$ where the leading coefficient times the $t$-discriminant of $L$ vanishes identically as a polynomial in $Y$. These two polynomials have nonzero product, of bounded degree. Make the corresponding deletion for columns.
* Also delete rows $x$ for which there exists $t_0$ in the algebraic closure with $L(t_0,x,Y)$ identically zero in $Y$. There are only $O_d(1)$ of them. The coefficients in $Y$ have greatest common divisor one in $\overline{\mathbb F}_p[t,X]$, since every factor involves $Y$. Take one nonzero coefficient. If it is constant there are no common zeros. Otherwise take a linear combination of the coefficients avoiding divisibility by each of its finitely many irreducible factors. This is possible over the infinite algebraic closure. The two coprime plane polynomials have only boundedly many common zeros by Bézout. Treat columns symmetrically.

Zero out the deleted rows and columns. Their removed contribution to $\rho_t$ is $O_d(N^{-1/2})$ by Frobenius norm, enough after raising to $2k$. Absorb denominator signs as diagonal contractions and drop a scalar sign of modulus at most one. This leaves the character of the primitive polynomial, with the static factors supplying fixed weights. One may use its original prime-field coefficients throughout the character sum. The factorization over the algebraic closure is only for counting roots.

Bound the $2k$-th power of the operator norm by $\operatorname{tr}((K K^{\mathsf T})^k)$ for this latter kernel. A summand corresponds to a closed alternating walk of $2k$ edges, with $k$ ordered row and $k$ ordered column choices. If any edge polynomial vanishes identically the contribution is zero. Otherwise the complete average over $t$ is $O_{d,k}(p^{-1/2})$ unless the product has only roots of even multiplicity, by the [squarefree character bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean). This includes the cost of omitting the roots of the square part.

For a walk with all multiplicities even, the number of distinct roots over the entire walk is at most $kr$, since total degree is at most $2kr$. Expose the starting vertex and then the edges in order. Call a step free if its polynomial has $r$ distinct roots, all new. Each free step adds $r$ roots. Hence at most $k$ steps are free. At every other step, with the current vertex fixed, there are only $O_{d,k}(1)$ choices for the next vertex. Either the leading coefficient or discriminant vanishes, or one of the at most $2kr$ previous roots $t_0$ must solve $L(t_0,x,y)=0$. The two deletion rules ensure that each of these is a nonzero bounded-degree polynomial condition on the next vertex.

The last edge returns to the starting point and requires no choice. Thus among the first $2k-1$ edges at least $k-1$ have boundedly many choices. Summing over the boundedly many possible positions, the fraction of such walks among $(mn)^k$ is $O_{d,k}(N^{1-k})$. The bound also applies to rectangular arrays with very different side lengths. This proves (1).

### Explicit pairing count for translated arrays

For $K_t(x,y)=w(x,y)\chi(t-L(x,y))$ on any table with injective rows and columns over a field of odd order $q$, the same proof gives
$$
       \mathbb E_t\rho_t^{2k}
               \le (2k-1)!!\,N^{1-k}+(2k-1)/\sqrt q.
$$
Indeed, if every root has even multiplicity, pair equal labels. There are at most $(2k-1)!!$ pairings. For each, the second occurrence of any label pair forces its next vertex by row or column injectivity. At least $k-1$ such occurrences precede the closing edge. Otherwise if $s$ roots have odd multiplicity, the [squarefree Weil bound](https://link.springer.com/article/10.1007/s40879-021-00521-5) and the at most $(2k-s)/2$ further zeros give a complete sum bounded by $(s-1)\sqrt q+(2k-s)/2\le(2k-1)\sqrt q$. This numerical constant uses the classical estimate. The Lean fourth-moment argument uses the in-tree Stepanov bound instead.

## Translation before an arbitrary nonlinear rational function

Take any reduced rational $h=P/Q$ of degree $2\le d<p$ with $d$ bounded. Then $f_t(X)=g_t(X)=h(X-t)$ always gives case 2. For this statement the only randomness is **one additive shift**.

Write $H_0(X,Y)=P(X)Q(Y)-P(Y)Q(X)$. If $H_0(X-t,Y-t)$ were proportional to $H_0(X,Y)$ the scalar would be one by comparison of highest homogeneous parts. Hence $H_0(X,Y)=H_0(X-Y,0)$ by substituting $t=Y$. The polynomial in the difference is squarefree by the derivative argument and of degree $d$ by linear independence of $P,Q$. It has root zero and therefore a second root $a\ne0$ over the algebraic closure. Then $h(X+a)=h(X)$ as rational functions. A generic fiber would contain the $p$ distinct points of a translation orbit, impossible for degree less than $p$.

In particular any prescribed input set has the signed rank law on the ordinary set of images under $x\mapsto h(x-t)$ for most $t$ if its size is at least $p^\epsilon$. Any prescribed pair of sets also has cancellation under these shared shifts. Common fractional-linear maps instead preserve the signed norm up to the removed poles. This identifies precisely where this argument stops short of a theorem for the original sets.

For $h(X)=X^2$ one can avoid elimination and see the finite bound directly. The common output translation $t^2/4$ does not affect differences, and
$$
       (x^2-tx)-(y^2-ty)=(y-x)(t-x-y).
$$
Thus [the translated-array estimate](paley-rational-amplification.md#a-finite-estimate-for-translated-arrays) with labels $x+y$ and mask $\chi(y-x)$ proves the fourth moment with explicit constant $14$. The [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTranslatedArrays.lean) `quadratic_fourth` checks this specialization. The general dichotomy and higher traces are written arguments. The [finite verifier](../../../scripts/probes/probe_paley_rational_amplification.py) also checks the exceptional-walk count against direct polynomial multiplicities on small fields.
