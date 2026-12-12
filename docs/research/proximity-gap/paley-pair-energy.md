# A norm bound and an inverse for the Paley matrix on pairs

The fourth moment for [binary quadratics](paley-parity-check.md) has a stronger consequence if one stops before inserting the site weights. There is an identity for **arbitrary coefficients on unordered pairs**. It gives an elementary bound of $p$ for the norm of the cross-cycle matrix in both prime classes. It also identifies the missing energy with a family of measurements that determines every nontrivial cut up to complement.

## The two families

Write $V=\mathbb P^1(\mathbb F_p)$ for an odd prime $p$, $E=\binom V2$, and let $W$ be the vertex-by-pair incidence matrix. Write $J$ for an all-ones matrix and $S_{ab}=\chi(\det[u_a,u_b])$ using the lifts $(a,1)$ and $(1,0)$. Define
$$
 P_{\{a,b\},\{c,d\}}=S_{ac}S_{ad}S_{bc}S_{bd},\qquad
 B_{Q,\{a,b\}}=\chi(Q(a)Q(b)),
$$
where $Q$ runs through projective irreducible binary quadratics. Choose any representative of each class. The same pair evaluation on the split squarefree quadratics is precisely $P$, since each such class is determined by two distinct roots. $P$ is symmetric. Its restriction to finite labels for $p\equiv1\bmod4$ is [Kunisky–Yu's matrix in equation (112)](https://arxiv.org/html/2211.02713#S4.SS7.SSS1), on unordered pairs. The ordered matrix repeats both orientations and has twice the norm.

The two families satisfy
$$
 \boxed{P^2+B^\top B=p^2 I-(p+1)W^\top W+3J.}                          \tag{1}
$$
For two pairs meeting in $0,1,2$ sites, respectively, the [four-site formula (4)](paley-parity-check.md#the-fourth-moment-for-signed-weights) gives correlations $3,2-p,(p-1)^2$. These are exactly the entries on the right of (1). In particular
$$
 \|Pf\|_2^2+\|Bf\|_2^2
  =p^2\|f\|_2^2-(p+1)\|Wf\|_2^2+3\left(\sum_I f_I\right)^2
  \le p^2\|f\|_2^2-\left(\sum_I f_I\right)^2.                          \tag{2}
$$
Indeed $\sum_x(Wf)_x=2\sum_I f_I$, so Cauchy–Schwarz pays for all four copies of the last square. This proves $\|P\|\le p$ and the same upper bound on every principal submatrix. The earlier $O(p^{5/4})$ bound for the affine matrix is [Kunisky–Yu, Theorem 3.35](https://arxiv.org/html/2211.02713#S3). The present argument applies to this one matrix. Other terms are needed for the clique problem.

[Lean checks the restriction to pairs, the energy identity and the bound for any subfamily](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairEnergy.lean), with the four-site formula supplied. The arguments establishing that input and the results below are written mathematics.

## What the norm says about four-site certificates

Use the [exact-size degree-four construction](paley-quartic-design-relaxation.md#the-two-quartic-designs) on the affine or projective field. For every fixed $0<c<1/\sqrt2$ and sufficiently large $p$, at every $4\le k\le c\sqrt p$ that construction admits **both zero and full singular mass**. For the zero-singular-mass witness one may take any $0<c<\sqrt{3/2}$. These are pseudoexpectations for the rank statistic. They do not satisfy all clique constraints.

Here are the matrix estimates. Let $e=\chi(-1)$ and
$$
 T_{ab,cd}=S_{ab}S_{cd}(S_{ac}S_{bd}+e S_{ad}S_{bc}).
$$
The formula is independent of pair orientations. Map a pair $ab$ isometrically to $S_{ab}(\mathbf e_a\otimes\mathbf e_b+e\,\mathbf e_b\otimes\mathbf e_a)/\sqrt2$. Compressing $S\otimes S$ to these vectors gives $T$. Thus $\|T\|\le p$ by $SS^\top=pI$. For overlapping pairs, including the diagonal, $T_{ab,cd}=1$. Its disjoint restriction is $T-W^\top W+I$, and the disjointness matrix is $J-W^\top W+I$.

Let $K$ be the centered singular-block indicator on disjoint pairs, extended by zero, with density $\theta=(p-2-3e)/(4(p-2))$. On disjoint pairs the three cycle products sum to $P+T$ entrywise. The [three-design property](paley-rank-design.md) gives $KW^\top=0$. Hence for $f\in\ker W$,
$$
 Kf=\frac e4\left(P+T+\left(1+\frac3{p-2}\right)I\right)f.
$$
Taking the complement negates $K$. For either sign its norm on the full space is at most
$$
                         L_p=\frac{2p+1+3/(p-2)}4 .
$$
For the affine problem use the principal compression. The additional correction on pairs sharing one site has absolute row sum at most $2(p-2)u_3/(\rho(p-3))$, by the [affine triple formula](paley-quartic-design-relaxation.md#the-two-quartic-designs). Here $n=p$ or $p+1$, $u_i=(k)_i/(n)_i$ and $\rho$ is $\theta$ or $1-\theta$ as appropriate.

For $p\ge7$, $4\le k\le n$, $\rho>0$, a sufficient condition for the pair block to be positive semidefinite is therefore
$$
 L_p(k-2)(k-3)+2(p-2)(k-2)\mathbf1_{n=p}
      \le \rho(n-k)(n-k-1).                                          \tag{3}
$$
Indeed subtract the perturbation bounds from $u_2-2u_3+u_4$ and cancel $u_2/(\rho(n-2)(n-3))$. The size contractions then give positivity of the entire moment matrix. Since $L_p=p/2+O(1)$ and $\rho\to1/4$ or $3/4$, (3) gives the two claimed ranges. The [local probability argument](paley-quartic-design-relaxation.md#consequences-for-the-relaxation) applies there as $k/p\to0$.

## Full rank over the prime field

In fact $P$ is invertible modulo $p$, and the matrix obtained by stacking $B$ over $W$ has full column rank modulo $p$. The proof exploits the extent to which quadratic evaluation polynomials are independent at degree $p-1$.

Put $d=(p-1)/2$. For coefficients $f_{ab}\in\mathbb F_p$ indexed by unordered pairs define
$$
 F(Q)=\sum_{\{a,b\}} f_{ab}\,Q(a)^d Q(b)^d,
 \qquad H(Z,U)=F((X-ZY)(X-UY)).
$$
Here $F$ is homogeneous of degree $p-1$ in the three coefficients of $Q$ and $H$ has separate degrees at most $p-1$. By Euler's criterion these evaluate the signed measurements modulo $p$.

* If $Pf=0$, fix $U\in\mathbb F_p$. The coefficient of $Z^{p-1}$ in $H$ is $F(-Y(X-UY))=0$, by the split pair $\{\infty,U\}$. The remaining polynomial vanishes at the other $p-1$ finite values of $Z$ and has degree at most $p-2$. Interpolate also in $U$ to get $H=0$.
* If $Bf=Wf=0$, consider $H(Z,Z^p)$ at the $p^2$ points in the quadratic extension. A nonrational point gives an irreducible form. A rational point $z$ gives a square, whose value under $F$ is $\sum_I f_I-(Wf)_z=0$ since $2\sum_I f_I=\sum_x(Wf)_x$. Hence the polynomial of degree at most $p^2-1$ vanishes. Distinct monomials $Z^i U^j$ in the indicated range have distinct exponents $i+pj$ after substitution, so again $H=0$.

Every monic quadratic splits over the algebraic closure. Homogeneity now gives the polynomial identity $F=0$ in the three coefficients. To see that this forces $f=0$ put
$$
             h_i(s)=[z^i]\,(1-2sz+z^2)^d,\qquad 0\le i\le p-1.
$$
For each $0\le k\le p-1$, the products $h_i(s)h_{k-i}(s)$ for $0\le i\le\lfloor k/2\rfloor$ are linearly independent. Indeed for $0\le\ell\le d$,
$$
       [u^\ell]h_i(1+u)
        =\frac{\prod_{j=-\ell+1}^\ell(i+j)}
                    {2^\ell(\ell!)^2}.                                \tag{4}
$$
Expand $((1-z)^2-2uz)^d$. For $i\ge\ell$ the coefficient is
$(-2)^\ell\binom d\ell(-1)^{i-\ell}\binom{p-1-2\ell}{i-\ell}$.
Modulo $p$ this is $\binom{2\ell}\ell\binom{i+\ell}{2\ell}/2^\ell$. For $i<\ell$ the numerator in (4) contains zero.

The coefficient of $u^\ell$ in a product is thus symmetric in $i,k-i$ and polynomial of degree $2\ell$ in $i$, with leading coefficient
$\binom{2\ell}\ell/(2^\ell(\ell!)^2)$ by the binomial convolution. It is nonzero modulo $p$. By reflecting about $k/2$ this is a polynomial of degree $\ell$ in $i(k-i)$. The latter values are distinct since $(i-j)(k-i-j)\ne0$ for distinct indices in range. The first $\lfloor k/2\rfloor+1$ coefficients give an invertible matrix by Vandermonde interpolation. For $p-1<k\le2(p-1)$ reflect both indices using $h_i=h_{p-1-i}$.

Write $Z_f$ for the symmetric matrix with entries $f_{ab}$ and zero diagonal. Let $M$ evaluate the monomials $X^iY^{p-1-i}$ on the projective lifts, with one row per monomial. Substituting $Q=Y^2-2stXY+t^2 X^2$ in $2F=0$ gives
$$
          \sum_{i,j} (M Z_f M^\top)_{ij}h_i(s)h_j(s)t^{i+j}=0 .
$$
The independence just proved, symmetry and odd characteristic force $M Z_f M^\top=0$. The finite columns are Vandermonde, and all rows sum to zero by the field power sums with the extra point at infinity. The row space is the entire zero-sum hyperplane. Evaluating the zero form on $\mathbf e_a-\mathbf e_b$ gives $-2 f_{ab}=0$, as required.

## Recovering the cut

Both column rank conclusions persist over the reals. Equality in $\|Pf\|\le p\|f\|$ requires $\sum_I f_I=0$ by (2), and then $Wf=Bf=0$ by (1). Thus $\|P\|<p$ at each fixed prime.

For real pair weights, $Bf$ is constant if and only if $f\in\operatorname{im} W^\top$. Indeed every nonsplit sign vector $s_Q$ is balanced with entries in $\{\pm1\}$, so $BW^\top=-J$. Also $B^\top\mathbf1$ is constant by projective symmetry on pairs. Decompose $f$ orthogonally into $\operatorname{im}W^\top$ and $\ker W$. The latter part has image perpendicular to constants and the joint rank shows it vanishes if its image does. In particular $B$ has full row rank, since its kernel consists exactly of $W^\top a$ with $\sum a_x=0$, a space of dimension $p$.

Suppose $v,w$ are real site vectors with
$\langle s_Q,v\rangle^2=\langle s_Q,w\rangle^2$ at every nonsplit $Q$. Expanding the squares implies that $B$ takes the pair coefficients $v_a v_b-w_a w_b$ to a constant. Such coefficients are sums of two endpoint weights. Subtracting on a rectangle gives
$$
            (v_a-v_b)(v_c-v_d)=(w_a-w_b)(w_c-w_d)                     \tag{5}
$$
for four distinct sites. If $v$ is an indicator with at least two points on each side, the pairs crossing its cut are precisely those admitting a disjoint partner with nonzero product. Thus if both are indicators they determine the same cut and agree up to complementation.

For $p\ge5$ there is also a real recovery statement. If no value of $v$ occurs more than $|V|-3$ times, three disjoint unequal pairs exist. For a largest class of size at least three, pair three of its members with three outsiders. Otherwise choose six sites, sort by value, and pair the first three with the last three in order. On the three pairs, the ratios of the differences of $w$ and $v$ multiply pairwise to one by (5). They have one common sign and magnitude one. Every pair is disjoint from at least one of these three, so $w=\pm v+\mathrm{constant}$.

Finally, a real $v$ has constant squared nonsplit measurements precisely when it is constant except possibly at one site. Indeed the same pair argument makes all disjoint products of differences zero. A nonconstant vector then has a class of size at least $|V|-1$, since two disjoint unequal pairs exist otherwise. Conversely a single exception gives constant squared magnitudes. Thus the nonsplit Cauchy–Schwarz step in [the fourth moment](paley-parity-check.md#recovering-the-split-contribution) has a complete equality criterion. This is qualitative. It gives no estimate forcing a polynomial saving on sparse subsets.

The [exact verifier](../../../scripts/probes/probe_paley_pair_energy.py) checks the Gram entries, cycle formulas and modular ranks at every odd prime through 23. It verifies all cut classes with at least two sites on each side through 13, including 8,177 classes there.
