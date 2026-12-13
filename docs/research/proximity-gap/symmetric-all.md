# A symmetric contact matrix for polynomial sections

For \(n=2^{30}\), in characteristic zero or prime characteristic
\(p>2^{157}\), every closed list ball at the following error counts
has at most \(n\) codewords. The result holds on every injective
grid, for every received word and at every positive interleaving
width. At tolerance \(2^{-128}\) this improves all eight list
safety endpoints on the two designated prime fields.

| Rate | Safe errors | First failure at least | Gain on first | Gain on second |
|---|---:|---:|---:|---:|
| \(1/2\) | 321,553,464 | 321,553,465 | 2,179,696 | 504,659 |
| \(1/4\) | 551,108,728 | 551,108,729 | 10,921,877 | 1,352,915 |
| \(1/8\) | 710,913,724 | 710,913,725 | 3,586,298 | 1,707,250 |
| \(1/16\) | 821,047,423 | 821,047,424 | 1,245,541 | 997,423 |

The global proof is written and uses the repository's existing first-order
interpolation and logarithmic form results. The
[verifier](../../../scripts/probes/probe_symmetric_all.py) checks the
finite inequalities with integer and rational arithmetic. The
[Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/SymmetricContact.lean)
checks the cofactor dimension inequality from the factorization. The
factorization itself and the global algebraic geometry are external. The exact
first failures for the two fields remain open.

## A primary interpolant of derivative degree at most five

Use the [local quotient construction](sixteenth-list-quotient-jets.md#the-local-quotient)
and [grouping by irreducible factors](sixteenth-list-joint-quotient.md).
Work over the algebraic closure \(k\) after combining interleaved rows
using independent indeterminates. This preserves every hit and
distinguishes words. Consider a finite list of more than \(n\)
sections. Write \(d=nR-1\) for the maximum degree and
\(t=\lceil sn\rceil\) for the required hits in each row.

| Rate \(R\) | \(s\) | Order \(r_0\) | Degree bound \(b_0\) | Divisor \(\ell\) |
|---|---:|---:|---:|---:|
| \(1/2\) | 0.70053 | 17 | 23 | 400 |
| \(1/4\) | 0.48674 | 12 | 23 | 128 |
| \(1/8\) | 0.33791 | 10 | 27 | 64 |
| \(1/16\) | 0.23534 | 9 | 33 | 32 |

Use weights \(1,d,d-1\) on \(X,Y,V\). Write \(N(w,h)\) for the
number of monomials of weight strictly below \(w\) and derivative
degree at most \(h\). At a received point \((x,y)\) use
\(X=x+u,\ Y=y+uz,\ V=z+u w'\). The local image modulo \(u^m\)
with derivative cap \(h\) has dimension
\[
 C(m,h)=(h+1)m(m+1)/2-
 \sum_{a=0}^{m-1}(2a+1-m)_+(a+h+1-m)_+
\]
for \(m>0\), and zero otherwise. Every order used is below the
characteristic in positive characteristic. The positive surpluses
\(N(r_0t,5)-nC(r_0,5)\) give primary polynomials of weight below
\(r_0t\), of total \((Y,V)\)-degree at most \(b_0\). Substitution
of any list word \(f\) and its derivative kills the polynomial
identically, by counting zeros with multiplicity.

Assign each word to a factor containing its jet. Factors independent
of \(V\) account for at most \(b_0\) words. Call a factor large if
it has positive derivative degree and at least \(L=\lfloor n/\ell\rfloor\)
assigned words. There is at least one, since \(5L+b_0\le n\).
Let \(g\) be the product of the distinct large irreducible factors,
\(D\) its actual weight and \(v=\deg_V g\). Write \(o_x\) for its
order in \(u\) under the local substitution, before specializing
\(z,w'\). No vertical fiber divides \(g\), so \(o_x\le b_0+v\).
A nonzero coefficient at \(X=x\) has ordinate degree at most \(b_0\)
and its local expansion block has at most \(v+1\) columns, as below.

## Two individual costs of a hit

Write \(T(X,Y)=[V^v]g\). Discard, from each large group, words
annihilating \(g_V\) or \(T\) identically after substitution.
Squarefreeness and \(p>v\) in positive characteristic make \(g_V\)
coprime to \(g\) over \(k(X)\). The two losses are at most \(b_0^2\)
by plane intersection and \(b_0\) by ordinate degree, respectively.
For every retained word separately choose any \(t\) hits \(S\). Then
\[
 \sum_{x\in S}(o_x-1)_+\le D-d+1,\qquad
 \sum_{x\in S}\phi_v(o_x)\le D-v(d-1),\qquad
 \phi_v(o)=\max(\lceil o/2\rceil,o-v).
\]
Indeed differentiation in \(V\) acts as \(u^{-1}\partial_{w'}\)
after substitution, giving the first bound by degree. For the second
use the [coefficient contact calculation](eighth-list-quadratic-coefficient-contacts.md#contacts-of-the-quadratic-coefficient)
at general \(v\). A term \(u^i(Y-y)^jV^v\) has companions
\(u^{i-a}(Y-y)^{j+a}V^{v-a}\) for \(0\le a\le\min(i,v)\).
Their coefficients in successive powers of \(w'\) form the binomial
matrix with consecutive column indices \(v-a\). Its first
\(1+\min(i,v)\) rows have full rank. No other terms contribute to
this block. Thus \(o_x\le i+j+\min(i,v)\), implying
\(i+j\ge\phi_v(o_x)\). This bounds the order of \(T(X,f)\)
at every chosen hit, proving the claim.

Use integers \(a,b,c\ge0\) and impose local secondary order
\(m(o)=\max(0,a-b(o-1)_+-c\phi_v(o))\). Every retained word has
weighted agreement at least
\[
                    W=a t-b(D-d+1)-c(D-v(d-1)).
\]
This bound uses the individual hit costs directly. No averaging loss
or selection of a higher-scoring fraction of a group occurs.

For every \(2\le v\le5\) the verifier partitions
\(v(d-1)\le D<r_0t\). On each interval it supplies \(a,b,c\),
a derivative cap \(h\ge v\) and a positive integer \(r\) satisfying
\[
\begin{aligned}
 C(m(o),h)-C(m(o)-o,h-v)&\le r^2\quad(0\le o\le b_0+v),\\
 N(W,h)-N(W-D,h-v)&>nr^2,\\
 v\lfloor(W-1)/d\rfloor+h b_0&<L-b_0^2-b_0 .
\end{aligned}
\]
The first two inequalities give a polynomial of weight below \(W\)
whose images at the sites are multiples of \(g\) through the imposed
orders, but which is not a multiple of \(g\). Indeed local order
is additive, so the local images of multiples contain a copy of the
image space at order \(m(o)-o\) with cap \(h-v\).
The dimension of global multiples is \(N(W-D,h-v)\) by degree
additivity. Consequently the polynomial is coprime to at least one
large factor and vanishes on all its retained solutions. The last
inequality contradicts the ordinate degree of the nonzero resultant
in \(V\) with that factor.

The global comparison uses the following exact rounding bound.
Each derivative row indexed by \(i\) contributes
\((z^2+dz)/(2d)\) plus a term in \([0,d/8]\) for
\(z=W-i(d-1)\ge0\). For the quotient use the lower parabola
in the first term and the upper in the second. The verifier checks
\(W-D\ge h(d-1)\). The lower surplus is quadratic in \(D\) with
coefficient
\[
               \frac{v(b+c)^2-(h-v+1)(2(b+c)+1)}{2d}\le0.
\]
Both endpoint checks therefore suffice. There are 15, 11, 10 and
10 intervals in the four rate rows, respectively.

## The surviving linear equation

We have \(v=1\). At least \(M=n-4L-b_0\) distinct sections solve
one irreducible equation \(A(X,Y)+B(X,Y)Y'=0\) of actual weight
\(D<r_0t\). Retain exactly \(M\) such sections. Put
\(bd-1\le D\le(b+1)d-2\). Here \(\deg_Y A\le b\) and
\(\deg_Y B\le b-1\). At the four rates let \(b_*=2,3,5,7\), in
order. For \(b<b_*\), put \(B_*=b_*-1\). The
[normalized curve bound](first-order-normalized-curve.md)
gives at most \(B_*+(2B_*-2)d\) isolated polynomial solutions
or at most \((n-d)/(t-d)\) qualifying words in the family case.
There are no singular solution jets since \(A,B\) are coprime.
Both bounds are strictly below \(M\).

At quarter rate and \(b=3\) we first exclude \(D<\lfloor57d/16\rfloor\).
Except at at most \(\max(D-d+1,2D-4d+2)\) abscissas, the hitting
graphs have at most three possible slopes. To see this, let \(m\)
be the smaller ordinary order of \(A,B\) at the received point.
The slopes solve \(A_m(1,z)+zB_m(1,z)=0\), of degree at most
three, where subscripts denote the homogeneous parts in the translated
variables. If this polynomial is identically zero, \(m\ge1\)
and the leading form \(B_m\) is nonzero and divisible by \(X-x\).
The specialization \(B(x,Y)\) vanishes at the received ordinate to
order at least \(m+1\). At ordinate degree at most one this forces
the leading coefficient to vanish. For a quadratic with nonzero
discriminant it forces the discriminant to vanish, of degree at
most \(2D-4d+2\). If the discriminant is identically zero, at every
point where the leading coefficient is a unit the polynomial is
a unit times the square of a monic linear factor with regular
coefficients. Its leading form at a zero includes a nonzero squared
ordinate term, which rules out the required divisibility.

Write \(\alpha\) for the exceptional fraction and \(s'=t/n\).
Choose \(t\) hits of each word and let \(p_x\) be the fraction
selecting a site. Pairs using the same slope at a shared hit pay
an additional root multiplicity in their difference. Counting
ordered pairs and restoring the diagonal gives
\[
 \mathbb E\left[p_x^2(1+\mathbf1_{\rm ordinary}/3)\right]
 \le d/n+(2s'-d/n)/M .
\]
Weighted Cauchy--Schwarz bounds \((s')^2\) by this right side times
\(\alpha+3(1-\alpha)/4\), which the verifier excludes.

## Two ranks of the same data

For the \(M>b\) distinct solution polynomials \(f_i\) set
\[
 F=-A/B,\qquad H_i=\frac{A+Bf_i'}{Y-f_i}\in k[X,Y].
\]
Each \(B(X,f_i)\) is nonzero since \(A,B\) are coprime. Let
\(h=\dim_k\langle H_i\rangle\). The matrix
\[
 C_{ji}(X)=\frac{-H_i(X,f_j)}{B(X,f_j)}
  =\begin{cases}
      (f_i'-f_j')/(f_i-f_j)& i\ne j,\\
      F_Y(X,f_i)&i=j
    \end{cases}
\]
is symmetric. It has rank at most \(b\) over \(k(X)\) by evaluation
of polynomials of ordinate degree at most \(b-1\). Its constant
kernel, the vectors \(a\in k^M\) with \(Ca=0\), has codimension
\(h\) over \(k\). Indeed vanishing on all \(M\) distinct sections
implies \(\sum_i a_iH_i=0\).

Suppose \(C=U\Phi(X)V\) with \(U,V\) constant, \(\Phi\) invertible of
size \(m\) over \(k(X)\). Both constant matrices have rank at least
\(h\), since each of \(\ker V,\ker U^\top\) lies in the constant
kernel by symmetry. Restricting \(U\) to the image of \(\Phi V\)
therefore gives
\[
                         2h\le m+b.                       \tag{1}
\]
The task is to construct such a factorization of small size. Using
the diagonal derivative in \(C\) is essential.

## A local algebra for the principal part

Consider an arbitrary local divided-difference matrix of \(G=P/Q\)
in the variable \(W\), on power series \(w_i(u)\) through \(W=0\).
Assume \(P,Q\) are polynomials in \(W\) over \(k[[u]]\), that \(Q(w_i)\)
is nonzero, and that \(z_i=G(w_i)\) is regular. As above its diagonal
entries are \(G_W(w_i)\). Suppose \(T=k[[u,W]]/(P,Q)\) has finite
length \(\ell\). Multiplication by \(u\) on \(T\) is a nilpotent map
\(N_T\). Define columns and rows over \(k\) by
\[
 v_i=\left[\frac{P-z_iQ}{W-w_i}\right]\in T,\qquad
 u_j([H])=[u^{-1}]\,\frac{H(u,w_j)}{Q(u,w_j)} .
\]
The quotient defining \(v_i\) is a polynomial. The residue vanishes
on the ideal since \(P(w_j)/Q(w_j)\) is regular. Thus the displayed
row is well defined, including on formal power series as \(w_j(0)=0\).
At \(W=w_j\) evaluation of the quotient divided by \(Q(w_j)\) gives
precisely the divided difference, including the derivative when
\(i=j\). Its coefficient of \(u^{-a-1}\) is \(u_j N_T^a v_i\).
Consequently the entire principal part is represented by the rows,
columns and the invertible middle matrix
\[
       (uI-N_T)^{-1}=\sum_{a\ge0}u^{-a-1}N_T^a
\]
of size \(\ell\). The formula does not require distinct slopes,
simple intersections or bounds on the pole orders of diagonal terms.

At a finite coordinate \(x\), put \(u=X-x\), translate \(Y\) by the
common ordinate of the sections in a block, and take \(G=F\).
Between different ordinate blocks all off-diagonal entries are
regular. Apply the construction within each block, padding the rows
and columns by zeros on the other indices. Nonzero costs occur only
at intersections of \(A,B\).

At infinity take \(u=1/X,\ W=u^dY\) and
\[
 \widetilde A=u^DA(1/u,W/u^d),\qquad
 \widetilde B=u^{D-d+1}B(1/u,W/u^d).
\]
These polynomials have no common factor \(u\) by the choice of actual
weight. For \(w_i=u^df_i(1/u)\), the value of
\(G=-\widetilde A/\widetilde B\) is \(dw_i-u w_i'\), regular in \(u\).
The divided-difference matrix is \(u^{-1}C(1/u)\), including the
diagonal. Apply the local construction after translating each ordinate.
Multiplication of its principal part by \(u\) gives exactly the
polynomial part of \(C(X)\), with middle block \((I-XN_T)^{-1}\).
Direct summation of all finite and infinite blocks now represents
\(C\) itself.

The sum of the local intersection lengths used so far is at most
\[
                nK=(b-1)D+b(D-d+1)-b(b-1)d .              \tag{2}
\]
Indeed, for actual ordinate degrees \(a,c\) of \(A,B\), their
resultant in the ordinate on the two charts transforms with exponent
\(cD+a(D-d+1)-acd\). This follows from homogeneity and substituting
\(Y=W/u^d\). At a point of the base the order of the resultant counts
the intersection of the homogenized polynomials on the projective
ordinate fiber, including any contributions at infinite ordinate.
There is no common vertical fiber in either chart. Equivalently,
choose a constant projective ordinate chart in which one of the
two polynomials has unit leading coefficient at that base point.
After unit scaling it is monic, and the determinant of multiplication
by the other polynomial modulo it gives the resultant. Its order is
the cokernel length by the elementary divisor theorem. The case
of a unit constant polynomial contributes zero. Increase \(c\)
first to \(b-1\), then \(a\) to \(b\). The coefficients
\(D-ad\) and \(D-d+1-(b-1)d\) are nonnegative. This proves (2).

## Saving the contact order

At the received point \((x,y)\) write \(u=X-x,W=Y-y\).
Let \(o\) be the radial order, the least power of \(u\) occurring in
\(A(x+u,y+uz)+B(x+u,y+uz)(z+u w)\). For this block replace the
local construction above by one on the blowup. Write \(W=uz\).
The transformed equation is \(z'=G=(F-z)/u\), and the original
divided-difference block is \(1/u\) times the matrix of ones plus
the divided-difference matrix of \(G\). The diagonal identity is
\(F_Y=1/u+G_z\). The ones matrix costs one dimension. Distinct
transformed slopes have regular cross entries.

If \(o=0\) the original intersection cost suffices. When both
ordinary multiplicities are at least \(o\ge1\), divide by \(u^o\)
to obtain \(A_1,B_1\). Use
\(G=-(A_1+zB_1)/(uB_1)\). The numerator is nonzero modulo \(u\)
of degree at most \(o+1\). The local lengths at finite slopes sum
to at most \(o+1+I-o^2\), where \(I\) is the original local
intersection. This is the [transformed intersection calculation](eighth-list-resonant-collisions.md#charging-the-transformed-exceptional-slopes).
In detail, blowing up removes the product of the actual multiplicities,
one of which equals \(o\). Any excess multiplicity of the other
polynomial leaves a power of \(u\), costing at most \(o\) per
power against the first strict transform.

In the remaining case \(o\ge2\) and the leading forms at degree
\(o-1\) are \((-WL,uL)\) with \(L\) homogeneous of degree \(o-2\).
This follows by comparing coefficients in the radial substitution,
where the term multiplying \(w\) forces ordinary order at least
\(o-1\) for \(B\). Divide by \(u^{o-1}\) to obtain \(A_1,B_1\)
and \(A_1+zB_1=uD_1\). Use \(G=-D_1/B_1\). The blowup removes
\((o-1)^2\), and the extra factor \(u\) in the transformed numerator
reserves all \(o-2\) projective zeros of \(L\), with multiplicity.
At the vertical direction use \(u=Wz'\) and interchange the two
generators, as in the [two-chart proof](quarter-list-darboux-cofactors.md#exceptional-collision-classes).
Thus the sum of residual lengths is at most \(I-(o^2-o-1)\).

In both cases the transformed section values of \(G\) are regular
and the denominators are nonzero on the section. The local lemma
applies at every slope, including one with a single retained section.
Even if there are no retained sections at the ordinate, the same
intersection reserve holds. The total size in (1) is consequently
bounded by
\[
        m\le n+nK-\sum_x(o_x^2-o_x-1).                     \tag{3}
\]
This simultaneous bound pays for every collision, with no sampling
of anchors and no deletion of singular solution branches.

## Integer comparisons and the final contradiction

For the remaining factor take secondary order \(r=200000\) and
derivative cap \(H\) a positive multiple of \(r/80\) up to \(r\).
The local quotient argument with uniform orders gives
\[
 Z=\frac{[N(rt,H)-N(rt-D,H-1)]/n-C(r,H)+C(r,H-1)}
          {C(r,H-1)-C(r-1,H-1)}\le\mathbb E o_x .
\]
Indeed the successive increments of \(C\) in its order are
nondecreasing. Therefore the local cost at order \(o_x\) is
bounded above by the order-zero cost plus \(o_x\) times the
denominator in this formula. An opposite strict inequality
would give a coprime polynomial vanishing on all \(M\) sections,
contradicting \(M>\lfloor(rt-1)/d\rfloor+bH\).
Use the same parabolic approximations as above. This decreases
\(Z\) and makes it concave in \(D\).

For integer \(j\ge1\), \(o^2-o-1\ge2jo-j(j+1)-1\) at every
integer \(o\). For each remaining \(b\), the verifier chooses
a single \(H,j\) and checks \(K+j(j+1)+1-2jZ\le J\) at both
weight endpoints. Convexity proves the same comparison throughout
the interval. Equations (1) and (3) now give
\(2h\le n(1+J)+b_0\).

| Rate | \(J\) | \(h\) at most | Nullity at least | Integral degree at most |
|---|---:|---:|---:|---:|
| \(1/2\) | 0.975 | 1,060,320,062 | 2,684,323 | 396 |
| \(1/4\) | 0.930 | 1,036,160,871 | 4,026,498 | 258 |
| \(1/8\) | 0.850 | 993,211,200 | 13,421,733 | 75 |
| \(1/16\) | 0.700 | 912,680,566 | 26,843,497 | 35 |

The cofactor nullity \(k_0=M-h\) satisfies the indicated bounds.
Apply the [logarithmic form argument](quarter-list-darboux-cofactors.md#from-cofactor-relations-to-completely-split-fibers),
including the prime-to-characteristic extension step of
[Romagny and Wewers, Theorem 4.11 and Remark 4.15(ii)](https://imag.umontpellier.fr/~romagny/articles/hurwitz_spaces.pdf).
In positive characteristic
\(p>6dM^2\). There are at least \(k_0+1\) completely split targets
for a primitive first integral of degree
\(a\le (M-1)/(k_0-1)\). The vector field \(F\) has at most \(b_0\)
projective poles, counting infinity as one possible pole. With
a moving branch label the target bound is \(2a+5+12ab_0\), at
most 110,093, 71,729, 24,455 and 13,935, respectively. All are
too small. The stationary case is Riccati and contradicts
\(t>n/M+(M-1)d/(M-2)\). This proves the safety statements.

## Independent checks

The [second implementation](../../../scripts/probes/probe_symmetric_intervals.py)
sums the local dimensions by diagonal index. At fixed \(i\), the
number of diagonals of length at least \(j+1\) is \(i+h+1-2j\).
For order \(m\) sum this over \(j\le i<m-j\), with
\(0\le j\le h\). The source terms are independently evaluated from
the mean and variance of an arithmetic progression. In addition to
testing all 46 nonlinear and 93 linear intervals by integer arithmetic,
the optional Z3 check asks for a violating real weight anywhere in
each interval. The arithmetic test uses Python 3.12. The solver
option needs the z3-solver package.

~~~sh
python3 -B scripts/probes/probe_symmetric_all.py
python3 -B scripts/probes/probe_symmetric_intervals.py --smt
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.SymmetricContact
~~~
