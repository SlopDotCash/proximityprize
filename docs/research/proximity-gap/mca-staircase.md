# A monomial staircase for simultaneous external collisions

This is a written argument. The [BLS arithmetic check](../../../scripts/probes/probe_mca_staircase.py) uses exact integers and rationals. Its points are vectors of **polynomials viewed as elements of a function field**. They differ from affine coefficient vectors or error locators over the ground field. The underlying data here are the simultaneous supported deformations in the [forced Vandermonde test](forced-vandermonde.md).

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaForcedStaircase.lean) checks the determinant degree test at \(R=B+1\) and \(q<2^{256}\) for any matrix respecting the forced ties. In particular `product_budget` checks \(q-n\le k\sum_j d_j\) for a nonsingular matrix of monomial columns of degrees \(d_j\) formed directly from the compatible deformations. The multiplicity estimates, generic projection, curve concentration and collinearity arguments below are written extensions.

## Setup and conclusion

Let \(F=\mathbb F_q\), let \(D\subset F\) have size \(n\), and fix \(k<t\le n\), \(d=k\), \(B=\lfloor q/2^{128}\rfloor\), \(R=B+g\) with \(g\ge1\) and \(\binom{B+1}2<q\). Assume \(k>0\) and \(R\ge2\). Take \(R\) distinct polynomials \(f_i\) of degree at most \(d\), each agreeing with a common word on a marked set \(S_i\subset D\) of size \(t\). A compatible deformation is a word and a tuple of polynomials of degree **at most** \(k\) agreeing with that word on the respective sets. Choose a basis of this vector space, and use the polynomials at row \(i\) as coordinates of a point \(P_i\) over \(K=\overline{F(X)}\). Include the original tuple as a basis element. Thus the points are distinct.

Suppose MCA is safe at \(t\) hits. For every external \(z\in F\setminus D\), the coordinatewise evaluations of the rows take at most \(B\) distinct vector values. Otherwise choose \(B+1\) representatives and a linear combination of the deformations separating them at \(z\) by avoiding at most \(\binom{B+1}2\) proper hyperplanes. For the combined word \(w\) and polynomials \(h_i\), the pair \(w/(X-z),1/(X-z)\) has distinct bad labels \(-h_i(z)\) by divided differences. A polynomial of degree below \(k\) representing the second word on \(t\) sites would give a polynomial \((X-z)b-1\) of degree at most \(k\) vanishing there, impossible. This also works at every positive width by repeating scalar words. For an interleaved original list first select \(R\) words and project preserving distinctness if \(\binom R2<q\). The original marks survive.

Put
\[
 D_0=\lceil\sqrt{2R}\rceil,\qquad
 U=\frac{2ng(q-n)-n(6kD_0+t)R}{(nk-t^2)R}.
\]
Assume \(nk>t^2\), \(U>0\), and put \(J=\lfloor R/U\rfloor\). If \(U>J^2+J\), there is an irreducible curve over \(K\) of degree \(1\le j\le J\) containing at least \(jU\) of the points \(P_i\). One may also use any fixed pair of compatible coordinates separating the rows, in which case the plane conclusion does not require \(U>J^2+J\). The full-space statement holds for each fixed choice of marks.

## A plane interpolation estimate

Use two compatible coordinates \(a_i,b_i\) separating the rows, allowing generic linear combinations over an extension of the constant field by indeterminates. Work over an algebraic closure of the resulting function field. There is a nonzero polynomial of degree at most \(D_0\) through the plane points since \(\binom{D_0+2}2>R\). Factor it into distinct irreducible components, ordering them arbitrarily. Assign each point to the first component containing it. Let \(M_c,j_c\) denote the assigned population and the degree of component \(c\).

There is a basis of monomials on the rows with total degree sum at most
\[
 \sum_c\frac{M_c^2}{2j_c}+3D_0 R. \tag{1}
\]
Here and below a monomial basis means that the corresponding evaluation matrix is invertible. To prove (1), consider \(M\ge1\) points on an irreducible plane curve of degree \(j\). The dimension of restrictions in degree at most \(b\) to the whole curve is
\[
 H(b)=\binom{b+2}2-\binom{b-j+2}2,
\]
with the second term zero when \(b<j\). If \(jb<M\), evaluation on the points has this same rank by Bézout. Also all functions on the points are attainable in degree \(\lceil M/j\rceil+2j-3\). Indeed in degree \(a=\lceil M/j\rceil+j-1\) one has \(H(a)>M\). Thus a second polynomial through the points can be chosen coprime to the curve.

For the latter interpolation claim, homogenize and choose a line at infinity disjoint from the two curves' finite projective intersection. Their leading binary forms, of degrees \(j,a\), are coprime. Their multiples span every binary form of degree \(j+a-1\) by dimension and coprimality, hence also all higher degrees. Reduce any polynomial by these two equations to degree at most \(j+a-2\), preserving its values at the points. Arbitrary values were possible before reduction by ordinary interpolation. The rank in each degree is invariant under this projective coordinate change by homogenization and nonzero rescaling of evaluation rows.

Ordering a basis by increasing degree, the \(l\)-th degree is at most \(\lfloor(l-1)/j\rfloor+3j\). In fact put \(b=\lfloor(l-1)/j\rfloor+j\). If \(jb<M\) then \(H(b)\ge j(b-j+1)\ge l\). Otherwise \(\lceil M/j\rceil\le b\) and the full interpolation estimate suffices.

For each component multiply these local basis functions by all earlier component equations. This costs at most \(D_0-j_c\) additional degree per function, vanishes on earlier blocks, and rescales the current block by nonzero factors. The resulting evaluation matrix is block triangular and invertible. Expand its determinant multilinearly into monomials. Some choice gives a nonzero determinant and summing the degree estimates proves (1). The component equations may have coefficients depending on \(X\). **Only the selected monomials** are used in the determinant below, so those coefficients cost no degree in \(X\).

## Degrees spent on physical and external points

Let \(T(X)\) be the nonzero determinant of the chosen monomials evaluated on \((a_i,b_i)\). Its degree in \(X\) is at most \(k\) times (1). At every external \(z\), subtracting class representatives gives order at least \(g\).

At a physical site \(x\), suppose \(m\) rows of a block of degree \(j\) mark \(x\). In any minor using just these \(m\) rows, translate the two coordinates by the two center values at \(x\), expanding each column as a linear combination of translated monomials. Each such monomial of degree \(b\) contributes order at least \(b\) in every one of these rows. On the other hand, the translated monomials of degree at most \(a\) span dimension at most \(H(a)\le j(a+1)\) over the function field, even after restricting to these rows. Thus in any nonzero term of the determinant expansion at least \((m-j(a+1))_+\) columns have degree greater than \(a\). Its order is at least
\[
 \sum_{a\ge0}(m-j(a+1))_+\ \ge\ \frac{m^2}{2j}-\frac m2,
\]
where the inequality follows by summing the progression, or by the trapezoid estimate for a convex function. Laplace expansion by the disjoint marked row blocks adds these orders. Cauchy over the \(n\) sites, using \(M_ct\) marks per block in total, gives
\[
 g(q-n)+\sum_c\frac{M_c^2t^2}{2nj_c}-\frac{Rt}2
 \le k\left(\sum_c\frac{M_c^2}{2j_c}+3D_0 R\right).
\]
Hence \(\sum_c M_c^2/j_c\ge RU\). Some component has \(M_c/j_c\ge U\), as asserted for the plane.

## Recovering all coordinates

Use the generic plane projection \((a,b)=(\alpha\cdot P,\beta\cdot P)\) with independent indeterminates. Take a component of degree \(j\) with a fixed index set of \(M\ge jU\) assigned points. Since \(M>j^2\), a degree-at-most-\(j\) equation on these projected points is unique up to scale by Bézout. Linear algebra therefore gives its irreducible equation \(C(a,b)\) over \(K(\alpha,\beta)\) itself. The derivative \(C_b\) is nonzero in every characteristic. Indeed the automorphism exchanging the two vectors of indeterminates carries the equation to a nonzero scalar multiple of \(C(b,a)\), by uniqueness on those same indices. Thus \(C_b=0\) would give \(C_a=0\) as well, making the equation a characteristic-power over the algebraic closure and contradicting absolute irreducibility.

Differentiate the identities \(C(a_i,b_i)=0\) in the parameter \(\beta_l\). Except at the at most \(j(j-1)\) points with \(C_b=0\), we recover coordinate \(l\) by
\[
 P_{i,l}=-(\partial_{\beta_l} C)(a_i,b_i)/C_b(a_i,b_i),
\]
where the derivative in the numerator acts only on the coefficients. These rational functions on the plane curve give an irreducible image curve \(\Gamma\) in the original space. There are multiple distinct recovered points. Its degree is at most \(j^2\), by intersecting with a generic hyperplane and applying Bézout after clearing the common denominator.

Now take a fresh independent generic projection of \(\Gamma\). The same equation with fresh parameters holds at the projections of all \(M\) original points in the index set. More than \(j^3\) of these lie on \(\Gamma\), since \(M-j(j-1)>j^3\). Hence the pulled-back degree-\(j\) equation contains the whole curve. The projected closure equals that irreducible plane curve. A generic projective projection of an integral curve to the plane preserves degree: its center misses the curve and the secants through a general point, by dimension, and it misses the general tangent line so the map is separable. Equivalently take a generic hyperplane section and project its distinct points injectively to a line. These facts apply to generic affine linear forms too. In projective coordinates the center lies in the original hyperplane at infinity and misses the finitely many points of the curve there. For a fixed affine point the directions of its secants have closure of dimension at most one in that hyperplane, avoided by a generic codimension-two center there. In ambient dimension two the projection is invertible. Thus \(\deg\Gamma=j\).

Every one of the \(M\) original points belongs to \(\Gamma\). Otherwise the same secant-direction argument from that missing point would keep its fresh generic image off the projected curve. Finally the curve can be taken over \(K\). Indeed specialize the first projection parameters to generic constants in the infinite field \(K\), avoiding vanishing denominators in the normalized coefficients and the recovered points. The specialized plane equation stays irreducible of degree \(j\) since reducible degree-\(j\) forms form a closed subset after homogenization. The same recovered rows and fresh projection argument then work over \(K\).

## A stronger threshold for collinearity

Here the argument applies to the original marked sets and uses the degree bound \(d\) of the original scalar list. Put
\[
 A=d-t^2/n,\qquad c=\frac{t^2(t-k)}{n(n-t+k)}.
\]
Assume \(n-t+k\ge t\), \(0<2c<A\), \(U>R/2\), and
\[
 2g(q-n)>(A-c)R^2+(4k+t)R. \tag{2}
\]
Then for **every** compatible deformation \(h\), its rows satisfy \(h_i=A_0 f_i+C_0\) for common rational functions \(A_0,C_0\in F(X)\).

Suppose otherwise. Apply the plane result to \((f_i,h_i)\). A line contains \(L>R/2\) rows. Take all rows on that line and put \(N=R-L>0\). They have the form
\[
 f_i=f_1+HP_i,\qquad h_i=h_1+CP_i,
\]
where \(H\) is the monic gcd of the \(f_i-f_1\) on the line. The \(P_i\) have gcd one, so \(C\) is polynomial by Bézout. Write \(r=\max\deg P_i\), so \(\deg H\le d-r\) and \(\deg C\le k-r\), allowing zero \(C\).

Let \(\gamma\) count physical sites with no line mark. Among the remaining sites let \(\beta\) count those where both \(H,C\) vanish. Divide both polynomials by the locator of these \(\beta\) sites, obtaining \(H',C'\), and put \(u=d-r-\beta\ge0\). For an outside row \(j\), the nonzero equation
\[
 E_j=H'(h_j-h_1)-C'(f_j-f_1)
\]
has degree at most \(k+u\). Every marked hit of \(j\) that also has a line mark is a zero, because the line equation after division remains a polynomial identity for every line row. Thus
\[
 u+\gamma\ge t-k. \tag{3}
\]

At each external point count the evaluation losses on the two groups separately, then the number of classes common to both groups. This last number summed over external points is at most \(2kN\) by the \(E_j\). For the line, apart from at most \(d\) points where both \(H,C\) vanish, all collisions require equality of the primitive \(P_i\). On the \(n-\beta-\gamma\) remaining physical sites, rows marking a site similarly have equal \(P_i\). Each line row has at least \(t-\beta\) such marks. Count exactly this many per row. The total of internal line losses externally is at most
\[
 dL+r\binom L2-\frac{L^2(t-\beta)^2}{2(n-\beta-\gamma)}+\frac{L(t-\beta)}2.
\]
Indeed outside the exceptional points every loss costs at least one pair root, and Cauchy bounds the roots already used by marked pairs. The denominator is positive since \(\beta\le d<t\).

The quadratic coefficient is at most \((A-c)/2\). To see this, note
\[
 u+\beta+\frac{(t-\beta)^2}{n-\beta-\gamma}
 \ge u+\frac{t^2}{n-\gamma}
 \ge \frac{t^2}{n-t+k}.
\]
The first step is Cauchy. The second uses (3) and \(n-\gamma\ge t\), since the derivative of \(t^2/(n-\gamma)\) in \(\gamma\) is at most one on that interval. Finally \(t^2/(n-t+k)-t^2/n=c\).

The outside group costs at most \(AN^2/2+tN/2\) by ordinary physical pair counting. Summing yields
\[
 2g(q-n)\le (A-c)L^2+AN^2+(4k+t)R.
\]
Here \(2dL+4kN\le4kR\). For \(R/2\le L\le R\) the quadratic is at most \((A-c)R^2\), by convexity and \(2c<A\). This contradicts (2).

## Arithmetic and scope

Use \(n=2^{30}\) and the BLS scalar field. The first two numerical columns after \(t\) apply at \(R=B+1\). The last column gives a sufficient excess \(g\) for all-row collinearity.

| Rate | \(t\) | Lower bound on \(U\) | Degree cap \(J\) | Sufficient \(g\) |
|---|---:|---:|---:|---:|
| 1/2 | 553650416 | \(2.70\cdot10^{30}\) | 56921205 | 55895056 |
| 1/4 | 281018368 | \(3.49\cdot10^{30}\) | 44126961 | 43929497 |
| 1/8 | 146800640 | \(5.96\cdot10^{30}\) | 25845526 | 25791641 |
| 1/16 | 73400320 | \(1.09\cdot10^{31}\) | 14058860 | 14052165 |
| 1/2 | 597500238 | \(3.32\cdot10^{30}\) | 46276840 | 41771569 |

The last-column conclusions persist for larger lists by keeping any prospective noncollinear triple while restricting to that size. These are conditional consequences of safety at the given agreement counts. The proof applies anew for every admissible choice of marked sets. In particular, for a list of degree below \(k\), one can replace each \(f_i\) by \((X-a)f_i\) and the center values by \((x-a)y(x)\). All multiplied rows agree with the new center at the common pivot \(a\in D\). Each row can choose any \(t\) retained hits, including the pivot if desired. The multiplied rows are still distinct and have degree at most \(k\). The collinearity conclusion for these exchanged marks is over \(F(X)\), where \(X-a\) is invertible. The case where all deformations are already collinear remains possible. In particular at \(B+1\) the original tuple and its scalar-polynomial multiples alone give a line, regardless of the affine dimension of the list in coefficient space. The staircase does not by itself supply a contradiction to that case.
