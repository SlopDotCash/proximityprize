# How many MCA witnesses can lie on a plane curve?

A failure above budget puts many points in the plane over a function
field. One coordinate is the scalar and the other is the polynomial
that explains the received combination. A small equation through those
points would give a way to count them. How small can that equation be?

We give a lower bound on its degree using only the hits and the
degree of the messages. Differentiate an irreducible equation in the
site variable, keeping the scalar fixed. Either a derivative cuts the
curve properly, or the curve describes a family of polynomial messages
whose coefficients also lie on a curve of the same degree. In that
case the received lines act by hyperplane sections. For equations
quadratic in the message value, the discriminant gives a stronger
bound by counting the labels at which a whole polynomial becomes a
square.

The degree calculation uses [complementary minors](mca-signed-minor.md).
The family argument uses [coefficient incidences](mca-locator-dimension.md).
The key distinction from a strict interpolation argument is that no
hypothesis on contact orders of the given plane equation is needed.

## 1. Statement

Fix an injective grid of size \(n\) over \(F\), received lines \(L_x(Z)=u(x)+Zv(x)\), and \(D=k-1\ge0\), \(k<A\le n\). For each distinct scalar \(z_i\) take one polynomial \(f_i\in F[X]\) of degree at most \(D\) hitting \(L_x(z_i)\) at least \(A\) times. On its original witness set there is no joint explanation of \(u,v\) by two polynomials of degree at most \(D\). Use all true hits for incidence counts. Put \(e=n-A\), \(\kappa=\overline F\), \(K=\kappa(X)\). Population means the number \(M\) of these rows on **the curve under discussion**, at the points
\[
                    (z_i,f_i(X))\in K^2.
\]
The variable \(X\) is transcendental, even over a finite field.

Take any reduced irreducible plane curve over \(\overline K\) with total degree \(j\) and \(Y\)-degree \(d\). A vertical line costs one row. Any other line costs at most \(e+1\). For \(j\ge2\) set
\[
 H=j+2D(j-1),\qquad B=d+2D(d-1),\qquad
 T=Hd+B(j-d)=d(2j-d)+2D(2jd-d^2-j).
\]
Then
\[
 \boxed{ M\le \max\left\{T,\left\lfloor\frac{j(n-D)}{A-D}\right\rfloor\right\}. } \tag{1}
\]
It suffices that the characteristic is zero, or that
\[
 p>\min\left\{D\binom{j+2}3,\ 3Dd\right\}
\]
when \(D\ge1\). There is no characteristic condition for \(D=0\). We give a more precise height test below. In particular \(T\le jH=j[1+(2D+1)(j-1)]\), and \((n-D)/(A-D)\le e+1\). The sharper form matters when scalar and value degrees differ. No restriction on \(j\) relative to \(p\) beyond the displayed test is needed.

There is also a different, often much smaller, estimate. For \(d=1\) in any characteristic and for \(d=2\) in odd characteristic \(p>7D\) or characteristic zero, define
\[
 R_d=j+\left\lfloor\frac{jn+\max(0,2j-3d)A}{A-D}\right\rfloor .
\]
For \(j\ge2\),
\[
 \boxed{ M\le R_1\quad(d=1),\qquad
 M\le\max\{8(j-1)-1,R_2\}\quad(d=2). }                  \tag{2}
\]
In particular every nonlinear component of value degree at most two costs only \(O(j)\) at a fixed positive relative gap \((A-D)/n\). The quadratic proof counts repeated roots in the **site** variable. It does not require strict interpolation, differentiated agreement hypotheses, or a prior bound on the coefficient height.

For a nonvertical line with two rows the equation is \(Y=a(X)+Zb(X)\), with both polynomials of degree at most \(D\) by subtraction. On the \(c\) sites where both words equal these polynomials all rows hit. Every other site pays for at most one row. Each row needs at least one such site by nonjointness on its original witness. Thus \(M\max(1,A-c)\le n-c\), giving \(M\le e+1\). If \(D=0\) all points are constant. Any site cuts a nonlinear curve by a line in at most \(j\) points, giving \(MA\le jn\) directly.

## 2. Descent and the height available from the rows

A polynomial of total degree at most \(h\) and value degree at most \(b\le h\) cuts the curve properly in at most
\[
                        hd+b(j-d)                            \tag{3}
\]
affine points. Homogenize, padding the degree to \(h\). At \([Z:Y:W]=[0:1:0]\) the two multiplicities are at least \(j-d,h-b\), and the local intersection number is at least their product. Subtract from \(jh\) by projective Bézout. Padding by the line at infinity introduces no common component. This also proves the usual mixed cap estimate for two polynomials with degree bounds, by using both bounds in this argument.

Assume \(h\ge j,b\ge d,h-j\ge b-d\), and \(M>hd+b(j-d)\). The evaluation kernel in these caps consists exactly of multiples of the curve equation, by (3) and additivity of each degree on products. In particular the kernel at \((j,d)\) is one dimensional. The matrix is over \(K\), hence the equation descends. Write its primitive form as
\[
 C=\sum C_{ab}(X) Z^aY^b\in\kappa[X,Z,Y],\quad
 \delta=\max (\deg C_{ab}+Db).
\]
This uses the actual rows on the curve. Total degree \(j\) alone with \(M>j^2\) also suffices for descent. Maximal minors deleting the indicated column have degree at most \(D(\binom{j+2}3-b)\), since the sum of all value exponents is \(\binom{j+2}3\). Removing the common factor only helps. Thus it is already **weighted** height which is bounded by \(D\binom{j+2}3\). The same argument in caps \((j,d)\) only uses the smaller exponent sum there.

Here is the improvement with more rows. Define
\[
 N(h,b)=\sum_{t=0}^b(h+1-t),\qquad J(h,b)=\sum_{t=0}^b t(h+1-t).
\]
Use primes on these quantities for caps \((h-j,b-d)\). Then
\[
                         N'\delta\le D(J-J').              \tag{4}
\]
Choose \(N-N'\) independent evaluation rows, with matrix \(E\), and let \(P\) be the multiplication matrix by \(C\) from the smaller caps to the larger, columns indexing the domain. Its columns span \(\ker E\). Thus maximal minors of \(E\) are the signed complementary minors of \(P\) times a common nonzero rational function \(q(X)\), by exterior powers or Cramer's rule on a nonsingular block. The maximal minors of \(P\) have gcd one. Indeed at every finite \(X=x\) the polynomial \(C(x,Z,Y)\) is nonzero by primitivity and multiplication stays injective. Hence \(q\) is polynomial.

Give a monomial of value exponent \(t\) weight \(Dt\). An entry of \(P\) has degree at most \(\delta+\text{column weight}-\text{row weight}\). Taking the coefficients at these bounds gives multiplication by the nonzero weighted initial polynomial, keeping \(Z,Y\) and replacing each coefficient by its top scalar at the required degree. This multiplication is injective too. So some row set \(I\) gives a minor of exact degree \(N'\delta+DJ'-\sum_{i\in I}Dt_i\). Its complementary evaluation minor has degree at most \(DJ-\sum_{i\in I}Dt_i\). Comparison proves (4).

For (1) suppose \(M>T\) and use \((h,b)=(H,B)\). Here \(h-j\ge b-d\) as required. A sufficient test is
\[
                  p>D(J-J')/N'.                           \tag{5}
\]
In particular (4) gives \(\delta<3Dd\) for \(D\ge1,j\ge2\). To see this, put \(l=2D(j-1),u=2D(d-1)\), so \(N'=(u+1)(l+1-u/2)\). The ratio \((J-J')/N'\) is
\[
 d+\frac{(j-d)(d+u/2)}{l+1-u/2}
       +\frac{\sum_{t<d}t(H+1-t)}{N'}.
\]
The middle term is at most \(d\) since the denominator is at least \(2D(j-d)\) and \(d+u/2\le2Dd\). For \(d>1\) the last term is bounded by \(d(H+1)/(4D(l+1-u/2))\le3d/(4D)\), using \(l+1-u/2\ge D(j-1)+1\). For \(d=1\) it vanishes. This proves the stated sufficient test in combination with the small minors. Always \(\delta\ge Dd\), so these tests also ensure \(p>d,D\).

For a separate graph refinement take \(d=b=1,h=j+D(j-1)\). If \(M>h+j-1\), (4) gives \(\delta\le D+D(j-1)/(h-j+1)<D+1\). Thus the coefficient of \(Y\) is independent of \(X\), and the generic root is polynomial in \(X\) of degree at most \(D\) over \(\kappa(Z)\). Section 4 applies in all characteristics by direct birationality in this case. Consequently (1) for graphs can even use \((D+2)(j-1)+1\) in place of \(T\), independently of (2).

## 3. The differential test, including polar sections

Use the derivation in \(X\) holding \(Z\) fixed. On the function field \(E=K(z,y)\) of the descended affine curve, \(z\) is transcendental over \(K\). The polynomial \(C\) is separable in \(Y\) over \(K(z)\) since \(0<d<p\) in finite characteristic. Thus this derivation extends, with
\[
 P=C_Y,\quad R=-C_X,\quad y'=R/P,\quad
 \mathcal D=P\partial_X+R\partial_Y.
\]
It is the **first derivative** that equals the ratio. The test uses \(D\) further derivatives. Set
\[
 N_1=R,\qquad N_{m+1}=P\mathcal D N_m-(2m-1)N_m\mathcal D P.
\]
The quotient rule gives \(y^{(m)}=N_m/P^{2m-1}\) on the curve. The operator \(\mathcal D\) increases the two degrees by at most \((j-1,d-1)\), so \(N_{D+1}\) fits \((H,B)\).

At a row, writing a subscript \(i\) for substitution, one has \(R_i=P_i f_i'\) by differentiating the polynomial identity. Consequently \((\mathcal D Q)_i=P_i (Q_i)'\) for every polynomial \(Q\). Induction **without division** gives
\[
                 (N_m)_i=P_i^{2m-1} f_i^{(m)}.
\]
Thus every row annihilates \(N_{D+1}\), even if \(P_i=0\) identically. If this is a proper cut, (3) gives \(M\le T\). Otherwise the derivative vanishes in \(E\).

## 4. From a zero derivative to a single coefficient curve

Assume the latter case. In \(E[T]\) put
\[
       F(T)=\sum_{r=0}^D \frac{y^{(r)}}{r!}(T-X)^r
             =\sum_{r=0}^D a_r T^r.
\]
In characteristic \(p\), Taylor substitution \(b\mapsto\sum_{r<p}b^{(r)}U^r/r!\) is a ring map to \(E[U]/(U^p)\) by Leibniz. It sends \(X\) to \(X+U\), fixes \(z\) and sends \(y\) to \(F(X+U)\) because all higher derivatives vanish. Hence \(C(T,z,F(T))\) is divisible by \((T-X)^p\). Its degree in \(T\) is at most \(\delta<p\), so it vanishes identically. In characteristic zero use the full Taylor series. Simply treating derivative constants as elements of \(\kappa\) would be invalid. For instance \(Y^2=1+X^p Z\) in odd characteristic has zero first derivative and no polynomial square root in \(X\) over \(\overline{\kappa(Z)}\), by the odd degree.

Each \(a_r\) is algebraic over \(\kappa(z)\). Evaluate the identity at \(D+1\) distinct constants \(t\in\kappa\) where the specialized polynomial in \(Y\) has positive degree. Only finitely many are forbidden. Invert the Vandermonde system for \(F(t)\). Write \(L=\kappa(z,a_0,\ldots,a_D)\). It has transcendence degree one over \(\kappa\), \(X\) is transcendental over \(L\), and
\[
                           L(X)=E.
\]
Indeed the coefficients came from \(E\), and \(y=F(X)\). This proves generic birationality without any extension of a derivation to an algebraic closure of \(K\).

Let \(W\) be the projective closure over \(\kappa\) of the point \([1:z:a_0:\cdots:a_D]\), meaning the curve with that generic point. After base change to \(\overline K\) the linear system
\[
          [w:z:a_0:\cdots:a_D]\longmapsto
          [z:\textstyle\sum a_r X^r:w]
\]
has no basepoint on \(W\). Indeed a basepoint would lie in \(w=z=0\), a finite locus already defined over the algebraically closed constants. At each such point some \(a_r\ne0\), so independence of \(X\) prevents cancellation. The image is closed by projectivity and equals the projective plane curve by the generic identity. Equality of function fields gives a birational map, also after scalar extension. Pulling a general line back to the normalization gives a hyperplane section of the same degree, hence \(\deg W=j\). Only generic isomorphism is needed.

Every affine row has a preimage with \(w\ne0\). It lies on \(z=z_i w\), a proper constant hyperplane section of \(W\), since \(z\) varies. Thus the preimage is a constant point, even for a singular row. With \(w=1\) its coefficients are precisely those of \(f_i\) by transcendence of \(X\). Distinct labels give distinct points.

For a site \(x\), the hit equation \(\sum a_r x^r=u(x)w+v(x)z\) is a hyperplane. If \(c\) of these contain \(W\), then \(c\le D\) for \(j>1\). Otherwise interpolation at \(k\) sites makes all coefficient coordinates affine linear in \(z\), forcing a line. The remaining sites pay at most \(j\) each. Thus
\[
 M(A-c)\le j(n-c),\qquad M\le j(n-D)/(A-D).
\]
This completes (1).

## 5. Linear and quadratic value degree

Call a site rich for this curve if more than \(j\) rows hit there. Suppose every rich site has at most \(j-d\) misses. Let \(r\) count such sites and \(M>j\). We claim
\[
 M(A-r)\le j(n-r),\qquad (M-j)(r-D)\le3(j-d)r.              \tag{6}
\]
The first counts hits elsewhere. For the second choose two distinct rows, then a third off their line over \(K\), at each step minimizing misses on the rich sites. There are always at least \(M-j\) available, by the line intersection bound. Each chosen row misses at most \((j-d)r/(M-j)\). The determinant of their three rows \((1,z_i,f_i(X))\) is nonzero of degree at most \(D\) and vanishes at every common hit. This proves (6). For \(r\le A\), add the second inequality to \((M-j)(A-r)\le j(n-r)\), obtaining \((M-j)(A-D)\le jn+(2j-3d)r\). For \(r>A\), the second alone gives \(M-j\le3(j-d)A/(A-D)\), since \(r/(r-D)\) is nonincreasing. Both give \(M\le R_d\). This refines the rich-site argument for linear factors of [the tangent rank argument](mca-tangent-rank.md) §1.

When \(d=1\), we may assume \(M>2j-1\) for descent by (3), since \(R_1\ge2j\). At a rich site \(C(x,Z,L_x(Z))\) vanishes identically by degree. Thus the nonzero specialized polynomial is \(a(x,Z)(Y-L_x(Z))\) with \(\deg_Z a\le j-1\). Every miss uses a distinct zero of \(a\). This proves the graph case.

Now take \(d=2\), characteristic different from two, and assume \(M\ge8(j-1)\). Write \(C=aY^2+bY+c\). Apply (3)–(4) with caps \((3j-4,2)\). The proper-cut bound is \(8j-12\), and
\[
              \delta\le D\frac{9j-14}{2j-3}.
\]
Write \(\Delta=b^2-4ac\ne0\). Its degrees in \(Z,X\) are at most \(2(j-1),2(\delta-D)\) respectively. In particular \(\deg_X\Delta<7D\) if \(D>0\), and it is zero for \(D=0\). Factor over \(\kappa\)
\[
                  \Delta=S(X,Z)^2 B_0(Z)G(X,Z)
\]
where \(B_0 G\) is squarefree and every irreducible factor of \(G\) has positive \(X\)-degree. Let \(h=\deg_X G,m=\deg_Z G\). Discard for this count the scalars at which \(B_0=0\) or \(S(X,z)\) is identically zero. At most \(2(j-1)-m\) are discarded, by the scalar degree. At every remaining row
\[
              \Delta(X,z_i)=(2a(X,z_i)f_i(X)+b(X,z_i))^2.
\]
Thus \(G(X,z_i)\) is a square in \(\kappa[X]\), by unique factorization. It is nonzero since no factor depends on \(Z\) alone.

If \(h\) is odd the leading coefficient must vanish at each such label, costing at most \(m\). If \(h\) is positive even, homogenize in \(X\) to a binary form of degree \(h\). This form is squarefree over \(\overline{\kappa(Z)}\) by primitivity in \(X\), squarefreeness and \(h<p\) in positive characteristic. Its two first partials are coprime by Euler's identity and simplicity of the roots. Their resultant is nonzero of \(Z\)-degree at most \(2(h-1)m\). At every surviving label the specialized binary form is a square, including the padding at infinity since \(h\) is even. Both partials are divisible by its square root. The Sylvester matrix therefore drops rank by at least \(h/2\) there. Indeed its image in binary forms of degree \(2h-3\) consists of multiples of this square root. Constant row operations making the dependent rows zero modulo \(Z-z_i\) show that the determinant vanishes to at least the same order. Hence there are at most \((4-4/h)m\) surviving labels. In either case the total is strictly below \(8(j-1)\), a contradiction.

It follows that \(G=1\) up to constants. Absolute irreducibility implies that \(B_0\) is nonsquare in \(\kappa(Z)\), since otherwise the quadratic splits over \(\overline K(Z)\). At a rich site \(C(x,Z,L_x)=0\) identically, giving
\[
              S(x,Z)^2B_0(Z)=(2a(x,Z)L_x+b(x,Z))^2.
\]
Therefore both sides vanish. The specialized polynomial is \(a(x,Z)(Y-L_x)^2\), with \(a(x,Z)\ne0\) by primitivity of \(C\). At most \(j-2\) labels can miss there. Now (6) proves (2). The proof includes sites at which the leading coefficient might initially have appeared to drop.

## 6. Consequences for over-budget ranks

Take a nonzero polynomial of total degree at most \(s\) through the rows and split its reduced support into irreducibles over \(\overline K\). The number it covers is bounded by
\[
          \max\{s(e+1),\ s^2+2Ds(s-1)\}                     \tag{7}
\]
provided \(p>3Ds\) or characteristic zero. Apply (1) separately and bound the charge per degree by the larger of \(e+1\) and \(s+2D(s-1)\). If value degree is at most two, there are at most two nonvertical line components and (2) gives, for odd \(p>7D\),
\[
          2(e+1)+sK_2,\qquad
          K_2=\max\{8,1+(n+2A)/(A-D)\}.                    \tag{8}
\]
Vertical lines cost at most one each. In fact in (8) one can deduct the degrees of the nonvertical lines from \(s\) before multiplying by \(K_2\).

For example use the tests of [the locator calculation](mca-locator-dimension.md) with the half-rate agreement count raised to one beyond [the two-pole construction](mca-pole-derivative.md), \(n=2^{30}\), \(q=p\) the BLS scalar prime, budget \(\mathcal B=\lfloor p/2^{128}\rfloor\). These are fixed tests, irrespective of subsequent changes to attack tables. If there are \(\mathcal B+1\) labels, the following restrictions apply.

| Rate | \(A\) | Minimum total degree of an equation by (7) | Full column rank through total degree at value cap 2 by (8), rounded down |
|---|---:|---:|---:|
| 1/2 | 553650580 | 378830208676123 | \(1176\cdot10^{33}\) |
| 1/4 | 281018368 | 535746819195879 | \(1176\cdot10^{33}\) |
| 1/8 | 146800640 | 757660418410684 | \(1405\cdot10^{33}\) |
| 1/16 | 73400320 | 1071493641385475 | \(790\cdot10^{33}\) |

Full column rank means independence over \(K\) of the columns \((z_i^a f_i(X)^b)_i\) with \(a+b\le s,b\le2\), for any choice of one witness per label. This follows since every relation gives a covering polynomial. The table also applies after simultaneous scalar projection of interleaved witnesses. On each original support the row combinations admitting a joint explanation form a proper subspace. Over \(\mathbb F_q\) at most \(q\) proper subspaces cannot cover the ambient space of width \(w\), since their union has size at most \(1+q(q^{w-1}-1)<q^w\).

The rank obstruction alone does not produce a vanishing polynomial at the required agreement. It gives no unrestricted threshold. In particular it bypasses none of the interpolation limits in [the no-go survey](surveys/2026-11-27-no-go-map.md) §8 by itself. The quadratic argument uses the fact that one root makes a quadratic discriminant square. Already a cubic with a linear factor can have a nonsquare discriminant. A [second scalar derivative](mca-scalar-curvature.md) gives a uniform linear bound in \(j\) for every fixed value degree and fixed positive agreement gap.

## 7. Verification

Run the [arithmetic and finite-field checks](../../../scripts/probes/probe_mca_plane_population.py) with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_plane_population.py
```

The program checks the cap sums and height inequalities, the cleared recurrence at an ordinary point of \(Y^2=Z^2(X+1+Z)\) against derivatives of a square root and on its polar section, the rank and singular row of a genuine nonjoint polynomial family \(z=t^2, f=Xz+t(t^2-1)\), a Frobenius obstruction, and a binary Sylvester rank drop. It repeats the field checks at four primes from 101 to \(2^{127}-1\). The finite examples test mechanisms only. The last four lines compute the table of §6 with exact integers and rationals. This is a written result. The program does not verify the algebraic geometry in Lean.
