# A symmetric contact matrix for polynomial sections

For \(n=2^{30}\), in characteristic zero or prime characteristic
\(p>2^{157}\), every closed list ball at the following error counts
has at most \(n\) codewords. The result holds on every injective
grid, for every received word and at every positive interleaving
width. At tolerance \(2^{-128}\) this improves all eight list
safety endpoints on the two designated prime fields.

| Rate | Safe errors | First failure at least | Gain on first | Gain on second |
|---|---:|---:|---:|---:|
| \(1/2\) | 323,196,289 | 323,196,290 | 3,822,521 | 2,147,484 |
| \(1/4\) | 554,802,400 | 554,802,401 | 14,615,549 | 5,046,587 |
| \(1/8\) | 712,212,951 | 712,212,952 | 4,885,525 | 3,006,477 |
| \(1/16\) | 821,949,366 | 821,949,367 | 2,147,484 | 1,899,366 |

The global proof is written and uses the repository's existing first-order
interpolation and logarithmic form results. The
[verifier](../../../scripts/probes/probe_symmetric_all.py) checks the
finite inequalities with integer and rational arithmetic. The
[Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/SymmetricContact.lean)
checks the cofactor dimension inequality from the factorization. The
factorization itself and the global algebraic geometry are external. The exact
first failures for the two fields remain open.

## A primary interpolant of derivative degree at most six

Use the [local quotient construction](sixteenth-list-quotient-jets.md#the-local-quotient)
and [grouping by irreducible factors](sixteenth-list-joint-quotient.md).
Work over the algebraic closure \(k\) after combining interleaved rows
using independent indeterminates. This preserves every hit and
distinguishes words. Consider a finite list of more than \(n\)
sections. Write \(d=nR-1\) for the maximum degree and
\(t=\lceil sn\rceil\) for the required hits in each row.

| Rate \(R\) | \(s\) | Order \(r_0\) | Cap \(h_0\) | Degree \(b_0\) | Divisor \(\ell\) |
|---|---:|---:|---:|---:|---:|
| \(1/2\) | 0.69900 | 21 | 5 | 29 | 400 |
| \(1/4\) | 0.48330 | 15 | 6 | 28 | 400 |
| \(1/8\) | 0.33670 | 11 | 5 | 29 | 256 |
| \(1/16\) | 0.23450 | 10 | 5 | 37 | 128 |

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
\(N(r_0t,h_0)-nC(r_0,h_0)\) give primary polynomials of weight below
\(r_0t\), of total \((Y,V)\)-degree at most \(b_0\). Substitution
of any list word \(f\) and its derivative kills the polynomial
identically, by counting zeros with multiplicity.

Assign each word to a factor containing its jet. Factors independent
of \(V\) account for at most \(b_0\) words. Call a factor large if
it has positive derivative degree and at least \(L=\lfloor n/\ell\rfloor\)
assigned words. There is at least one, since \(h_0 L+b_0\le n\).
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

For \(3\le v\le h_0\) the verifier partitions \(v(d-1)\le D<r_0t\).
For \(v=2\) it treats \(b_{\rm cut}d-2\le D<r_0t\), with the cutoff
specified in the next section. On each interval it supplies \(a,b,c\),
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
Both endpoint checks therefore suffice. There are 15, 14, 9 and
8 intervals in the four rate rows, respectively.

## Small weights of a quadratic in the derivative

The two individual costs by themselves would be too weak in the
lower quadratic intervals. Write \(g=A+BV+TV^2\), and use the
following bands, starting at \(b=2\).
\[
   bd-2\le D\le (b+1)d-3,\qquad b<b_{\rm cut}.
\]
At rates \(1/2,1/4,1/8,1/16\) the values of \(b_{\rm cut}\) are
\(10,10,10,11\), respectively. Each monomial of \(g\) has total
ordinate and derivative degree at most \(b\), since \(v=2\).
This implies \(o_x\le b+2\le12\).

Write \(a=\deg_Y T\le b-2,\ E=D-2(d-1)\). Factor the leading
coefficient as
\[
       T=C(X)\prod_{i\in I} L_i(X,Y)^i .
\]
Here \(C\) is the content and \(L_i\) is the product of all primitive
irreducible factors occurring exactly \(i\) times. Thus the \(L_i\)
are pairwise coprime and squarefree of positive ordinate degrees
\(a_i\) with \(\sum i a_i=a\). Set \(c=\deg C\) and let \(a_i d+w_i\)
be the weight of \(L_i\). We have
\[
             c+\sum i w_i\le E-ad,\qquad c,w_i\ge0.          \tag{4}
\]
The finite set of pairs \((i,a_i)\) is called the profile. There
are 67 possible profiles for \(a\le8\), including the empty one.

At a received point take translated variables \(u=X-x,S=Y-y\).
For \(L_i\) let \(l_i\) be its ordinary order and \(l_i+v_i\) its
order giving \(u,S\) weights two and one. Then
\(0\le v_i\le l_i,\ l_i+v_i\le a_i\), using the nonzero specialization
in \(Y\). Put \(h=\operatorname{ord}_x C\),
\(l_0=\sum i l_i,\ v_0=\sum i v_i,\ l=h+l_0,\ v'=h+v_0\).
The block calculation gives \(o_x\le l+\min(2,v')\), since \(T\)
has ordinary order \(l\) and weighted order \(l+v'\).
For the finite table one may clip \(h\) to 12. The inequality
still holds as \(o_x\le12\), and the subsequent lower costs only
decrease.

On inserting \(V=z+u w'\) after \(S=uz\), the coefficient of
\(w'\) gives \(\operatorname{ord}(B+2zT)\ge o_x-1\) in this
substitution. The constant coefficient gives
\(\operatorname{ord}(A+zB+z^2T)\ge o_x\). Hence both \(A,B\)
have ordinary order at least
\[
        p=\max(0,o_x-2+\mathbf1_{l\ge o_x-1}) .
\]

Here are the global costs on these integer marks, for \(i\ne j\).
\[
\begin{aligned}
 \sum_x h &\le c,\\
 \sum_x \big[l_i(l_i-1)+v_i^2\big]&\le
       a_i(a_i-1)d+2(a_i-1)w_i,\\
 \sum_x l_i p&\le a_iD+10w_i,\\
 \sum_x (l_i l_j+v_i v_j)&\le a_i a_jd+a_i w_j+a_j w_i .
\end{aligned}                                                \tag{5}
\]
For the last inequality use the resultant in \(Y\).
The plane intersection at the point is at least \(l_i l_j\),
plus the contribution of the strict transforms at the vertical
direction. In the chart \(u=S t'\), the transform of \(L_i\)
after dividing by \(S^{l_i}\) has ordinary order \(v_i\).
This accounts for the extra product. The resultant degree bound
follows by homogeneity with weight \(d\) on \(Y\).
The third inequality uses the same argument without the extra
product, against \(A+\eta B\) for a generic constant \(\eta\).
This polynomial has weight at most \(D\), ordinate degree at most
\(b\le10\), and is coprime to \(T\) since \(g\) has no factor
independent of \(V\).

For the second inequality the discriminant of \(L_i\) in \(Y\)
is nonzero by primitivity, squarefreeness and large characteristic.
Its degree in \(X\) is at most
\(2(a_i-1)(a_i d+w_i)-a_i(a_i-1)d\).
Locally choose a constant projective ordinate chart with unit
leading coefficient and the marked point finite. The binary
discriminant changes by a nonzero constant. Both orders defining
\(l_i,v_i\) are unchanged since the local coordinate changes by
a unit times the translated ordinate. Thus the local order of the
discriminant bounds the intersection with the ordinate derivative.
When \(l_i>0\) that derivative has ordinary order
\(l_i-1+\delta\) with \(\delta\ge0\) and weighted order at least
\(l_i+v_i-1\). Including the vertical direction gives the bound
\[
 l_i(l_i-1+\delta)+v_i(v_i-\delta)_+
       \ge l_i(l_i-1)+v_i^2 .
\]
This proves the cost even when tangent directions coincide.

## A price for each profile

Choose a retained word with \(t\) marked hits. Use \(\epsilon_x=1\)
at a marked hit and zero otherwise, \(\sum_x\epsilon_x=t\).
Also discard words annihilating any nonzero ordinate Hasse derivative
of \(T,L_i\) up to their ordinate degrees. The characteristic and
root count show these derivatives are nonzero and the total losses,
including the common-zero losses above, are at most \(4b_0^2\)
per group. Write \(o=o_x\) and
\[
 \begin{aligned}
 J_j(l,v)&=\max(0,l-j,\lceil(l+v-j)/2\rceil),\\
 F_j(o)&=\max(0,o-j-2,\lceil(o-j)/2\rceil),\\
 H&=\max(h,F_a(o)).
 \end{aligned}
\]
The block and degree arguments give the following costs.
\[
\begin{aligned}
 \sum_x\epsilon_x(o-1)_+&\le D-d+1,\\
 \sum_x\epsilon_x J_j(l_i,v_i)&\le (a_i-j)d+w_i
                      &&(0\le j<a_i),\\
 \sum_x H&\le E-ad,\\
 \sum_x[(1-\epsilon_x)H+\epsilon_x
       \max(h+J_j(l_0,v_0),F_j(o))]&\le E-jd
                      &&(0\le j<a).
\end{aligned}                                                \tag{6}
\]
Indeed differentiation in \(Y\) to order \(j\) reduces both
orders by at most \(j\), giving \(J_j\) at a hit. The expansion
block of \(u^i S^m V^2\) gives \(i\ge F_m(o)\). Thus all the
coefficients of \(T\) have order at least \(F_a(o)\) in \(u\).
On a hit, the order of its \(j\)-th ordinate derivative is at
least \(F_j(o)\), since \(F_m(o)+(m-j)\ge F_j(o)\) when \(m\ge j\).
The content and the product of the primitive factors give the
other lower bound \(h+J_j(l_0,v_0)\).

For each band, the uniform local quotient at \(r=50000\) and a
chosen cap \(H'\) between 500 and 50000 requires
\[
  \mathbb E o_x\ \ge\
  Z_2(D)=\frac{[N(rt,H')-N(rt-D,H'-2)]/n-C(r,H')+C(r,H'-2)}
                  {C(r,H'-2)-C(r-1,H'-2)} .
\]
Indeed the increments of \(C\) in its order are nondecreasing,
so the cost at \(o_x\) is at most \(C(r,H')-C(r,H'-2)\) plus
\(o_x\) times the denominator. An opposite strict inequality
would give a coprime equation on at least one large group,
contrary to \(L>2\lfloor(rt-1)/d\rfloor+H'b_0\). Use the preceding
parabolic estimates for a concave lower approximation to \(Z_2\).

Except for six combinations of a rate, a band and a profile, the
verifier supplies nonnegative rational prices for (5) and (6),
plus a signed price for the equality on \(\sum\epsilon_x\). These
are in units of \(1/100000\). To bound the mean order above, compute
the maximum of \(o\) minus the priced costs for all the indicated
integer marks, including either value of \(\epsilon_x\). Add back
the prices times the right sides divided by \(n\). The maximum
over (4) occurs at a vertex, and on each vertex this bound is
affine in \(D\). Both endpoint comparisons give a strict
contradiction with the lower bound. This covers 541 of the 547
combinations.

## Six remaining quadratic cases

Use the individual costs in the first two rows of (6), writing
them \(u_j\) with sums over hits at most \(T_j\). Use the first
two global costs of (5), writing them \(v_j\) with sums at most
\(V_j\). Here \(j\) indexes the available inequalities, with
nonnegative prices \(\beta_j,\gamma_j\). In these six cases set
\[
 m=\max(0,a'-\textstyle\sum_j\beta_j u_j),\qquad
 W=a't-\textstyle\sum_j\beta_j T_j .
\]
The verifier specifies the integer \(a'\), derivative cap \(H'\),
and prices on each interval, and computes the maximum \(\alpha\)
of \(C(m,H')-C(m-o,H'-2)-\sum_j\gamma_j v_j\) over all local marks.
Thus every retained word has weighted agreement at least \(W\) and
the total imposition costs at most \(n\alpha+\sum_j\gamma_j V_j\).

Let \(Q(W,D)\) be eight times \(d\) times the parabolic lower
bound for \(N(W,H')-N(W-D,H'-2)\). Its quadratic coefficient
in \(W\) is eight. The verifier checks, with a fixed tangent
point \(W_0\),
\[
  Q(W,D)-8(W-W_0)^2>8d\big(n\alpha+\textstyle\sum_j\gamma_j V_j\big).
\]
Both sides are affine in the resources (4) for fixed \(D\).
At each resource vertex \(W\) is affine and nonincreasing in
\(D\). The left side is concave there, since the remaining
quadratic terms are \(4(H'-1)(2WD-D^2)\). The same vertex and
endpoint tests check \(W-D\ge H'(d-1)\) and
\(L-4b_0^2>2W/d+H'b_0\).
The resources of the actual polynomial are integral, so \(W\)
is integral there even when a comparison vertex is fractional.
The weighted quotient and resultant argument excludes each case.

## The surviving linear equation

We have \(v=1\). At least \(M=n-(h_0-1)L-b_0\) distinct sections solve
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
derivative cap \(H\) at most \(r\).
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

For integer \(j\ge1\),
\[
 o^2-o-1\ge2jo-j(j+1)-1+2\mathbf1_{o<j}.
\]
To bound \(\rho=\Pr(o_x<j)\) from below write \(a=\deg_Y B\)
and \(E=D-d+1\). For \(j=1\) use zero. When \(a=0\)
use \(\rho\ge1-E/[(j-1)n]\) for \(j\ge2\), since the order
in \(u\) of \(B\) at a site is at least \(o_x-1\).

For \(a>0\), set \(c=\max(0,j-1-a)\) and put \(i=a-1\)
if \(c>0\), \(i=j-1\) otherwise. Retain for this test only
sections not annihilating the \(i\)-th ordinate Hasse derivative
of \(B\). At most \(b_0\) are lost. Select \(t\)
hits per retained word and let \(p_x\) be their mean incidence.
At a site with \(o_x\ge j\) the derivative costs at least \(c\)
orders even on a miss, and \(c+1\) at a hit. This follows from
the same block rule as in (6), with
\(\max(0,o-i-1,\lceil(o-i)/2\rceil)\) in place of \(F_i\).
For a miss use the rule at the leading ordinate degree \(a\).
For a hit use it at \(i\).

Write \(s'=t/n\) and
\(\sigma^2=d/n-(s')^2+(s'-d/n)/(M-b_0)\).
Counting ordered pairs of words gives
\(\operatorname{Var}(p)\le\sigma^2\), since two different words
agree on at most \(d\) sites. By Cauchy--Schwarz,
\[
 (s'+c)(1-\rho)-(E-id)/n\le \sigma\sqrt{\rho(1-\rho)} .
\]
A strict reverse inequality at a tested \(\rho_0<1\) proves
\(\rho>\rho_0\), by dividing by \(1-\rho\) and using monotonicity.
It suffices to use the largest \(E\) in a test interval here.

For each \(b\) the verifier subdivides its weight band as needed
and picks a common cap \(H\) per interval. For each \(a\) it
tests a single \(j\) and a lower bound \(\rho_0\) at both
endpoints, verifying \(K+j(j+1)+1-2jZ-2\rho_0\le J\).
Convexity gives the comparison throughout. Equations (1) and (3)
therefore give \(2h\le n(1+J)+b_0\).

| Rate | \(J\) | \(h\) at most | Nullity at least | Integral degree at most |
|---|---:|---:|---:|---:|
| \(1/2\) | 0.970 | 1,057,635,711 | 5,368,668 | 198 |
| \(1/4\) | 0.970 | 1,057,635,710 | 2,684,316 | 395 |
| \(1/8\) | 0.930 | 1,036,160,874 | 20,803,705 | 50 |
| \(1/16\) | 0.850 | 993,211,205 | 46,976,150 | 22 |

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
most 69,305, 133,515, 17,505 and 9,817, respectively. All are
too small. The stationary case is Riccati and contradicts
\(t>n/M+(M-1)d/(M-2)\). This proves the safety statements.

## Equality in the dimension estimate

A short example tests the constants in (1) through (3). On \(n\ge2\)
distinct sites take \(H=\prod_x (X-x)\), \(d=n-1\), \(A=Y^2-H'Y\)
and \(B=H\), with received word zero. The \(n+1\) sections
\(0\) and \(H/(X-x)\) satisfy the differential equation and have
at least \(n-1\) hits. Indeed for \(f=H/(X-x)\) we have
\(Hf'=H'f-f^2\). The cofactors are \(Y+f-H'\).
Subtract the cofactor of zero. The \(n\) differences are independent
by evaluation at the sites, and the cofactor of zero has a nonzero
ordinate term. Thus \(h=n+1\). Here \(D=2d\), \(b=2\), \(nK=2n\),
and every local order is two. The terms of order one cancel and the
coefficient of the next derivative variable at order two is nonzero.
Hence (1) and (3) give \(2h\le n+2n-n+2=2(n+1)\), with equality.
This tests the rank argument outside the four rates.

## Independent checks

The [second implementation](../../../scripts/probes/probe_symmetric_intervals.py)
sums the local dimensions by diagonal index. At fixed \(i\), the
number of diagonals of length at least \(j+1\) is \(i+h+1-2j\).
For order \(m\) sum this over \(j\le i<m-j\), with
\(0\le j\le h\). The source terms are independently evaluated from
the mean and variance of an arithmetic progression. In addition to
testing all 46 nonlinear and 119 linear intervals and 547 quadratic
profile comparisons by integer arithmetic,
the optional Z3 check asks for a violating real weight anywhere in
each interval. The arithmetic test uses Python 3.12. The solver
option needs the z3-solver package.

~~~sh
python3 -B scripts/probes/probe_symmetric_all.py
python3 -B scripts/probes/probe_symmetric_intervals.py --smt
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.SymmetricContact
~~~
