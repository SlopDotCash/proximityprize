# Counting polynomial sections by the second scalar derivative

On a received line the **second derivative in the scalar is zero**. We turn this into a test at the actual hits of a polynomial row. This continues the [plane curve argument](mca-plane-population.md). There, differentiating in the site variable needed up to \(D+1\) derivatives to see the message degree. Here two derivatives suffice for every \(D\). The issue is how often the derivative has poles and how much of a zero survives at a repeated root.

We first charge finite poles to collisions on the reduced discriminant in the site variable. We then give a second count that costs one fewer power of the value degree. It applies the idea of the [Gauss graph](gauss-polar-section-heights.md) twice. At the second step the function being differentiated may itself have poles. We count only the extra pole order beyond that of its derivative along the row. This lets the same argument work at both steps. The algebra below gives a written proof, with exact examples in §8.

## 1. Result

Let \(\kappa\) be algebraically closed, \(K=\kappa(X)\), and let \(x\) run over \(n\) distinct elements of \(\kappa\). At each site prescribe an affine linear polynomial \(L_x(Z)\) over \(\kappa\). Take \(M\) distinct constants \(z_i\) and polynomials \(P_i(X)\) of degree at most \(D=k-1\ge0\). Require \(P_i(x)=L_x(z_i)\) on at least \(A>D\) sites for each \(i\). No nonjointness hypothesis is needed.

Suppose all the points \((z_i,P_i(X))\) lie on one integral plane curve over \(\overline K\) of total degree \(j\) and \(Y\)-degree \(d\ge2\). Put \(b=d(2j-d)\). In characteristic zero or characteristic \(p>\max(j,2d^2D)\),
\[
\boxed{\displaystyle
 M\le \max\left\{14dj,\quad
 4b-2j-2d+\left\lfloor\frac{bn+ D\min(12bd^2,54d^2j)}{A-D}\right\rfloor\right\}.}       \tag{1}
\]
In particular \(A>k+\gamma n\) gives \(O(d^2j/\gamma)\). For constant rows \(D=0\), direct line intersection gives \(MA\le jn\) in any characteristic. For prime-field labels the condition \(p>j\) can be dropped, since otherwise \(M\le p\le j\).

There is no assertion of a bound on the number of curves needed to cover an arbitrary witness population. A linear component requires separate treatment. Use the [separate graph and quadratic bounds](mca-plane-population.md#5-linear-and-quadratic-value-degree) for small value degrees.

The reason to change directions is visible in a cubic. The irreducible equation
\[
             Y^3-Y=X^3-X+Z
\]
is linear in \(Z\). At \(z=0\) it has the row \(P=X\), yet its discriminant there is \((3X^2-1)^2(4-3X^2)\), with simple roots in characteristic zero or \(p>3\). A single root need not force all branch values to collide. On that row \(y_{ZZ}=-6X/(3X^2-1)^3\). The simple branch values cost no poles and each double collision costs exactly three. This is the local accounting used below.

## 2. Height and two exceptional sets

Assume \(D>0\) and \(M>14dj\). Use the rectangle \(\deg_Z\le U=10j,\ \deg_Y\le W=4d\). A nonmultiple of the equation meets these points for at most \(Ud+Wj\) distinct labels. Indeed the nonzero \(Y\)-resultant has at most that \(Z\)-degree, and each common affine point gives a zero even when degrees drop. Thus the kernel of evaluation consists exactly of multiples. In the smaller rectangle \((a,d)\), with \(a\) the actual \(Z\)-degree of the curve, the kernel is one dimensional by additivity. Since evaluation is over \(K\), descend and clear content to obtain
\[
 C=\sum_{t=0}^d a_t(X,Z)Y^t\in\kappa[X,Z,Y],\qquad
 \delta=\max_t(\deg_X a_t+Dt).
\]
In particular \(a_0a_d\ne0\) by irreducibility.

We use [complementary minors](mca-signed-minor.md) to bound height independently of \(j\). Write \(N=(U+1)(W+1)\), \(J=NW/2\), and \(N',J'\) for the same quantities at \((U-a,W-d)\). Select \(N-N'\) independent evaluation rows \(E\). The columns of the multiplication matrix \(B\) by \(C\) span the kernel. Thus the maximal minors of \(E\) are the complementary maximal minors of \(B\) times a common nonzero rational function, up to signs, by complementary exterior powers. The multiplier is polynomial, since \(B\) stays injective at every finite \(X\) by primitivity. Give exponent \(t\) weight \(Dt\). An entry of \(B\) at output \(t\), input \(s\), has degree at most \(\delta+Ds-Dt\). Taking the coefficients at these upper bounds gives multiplication by the nonzero top weighted form evaluated at \(X=1\), still injective. Hence some maximal minor attains its summed degree bound. Comparing with the complementary evaluation minor, whose degree is at most its column weight sum, yields
\[
 \delta\le D(J-J')/N'
 \le D\left(\frac{10j+1}{9j+1}\frac{4d(4d+1)}{2(3d+1)}
                    -\frac{3d}{2}\right)<\frac32 dD .
\]

Form \(H=a_d a_0\,\mathrm{disc}_Y C\ne0\). The discriminant has coefficient degree \(2d-2\) and weight \(d(d-1)\) for weight \(t\) on \(a_t\), by scaling the equation and the variable in the root product. Thus
\[
            \deg_X H\le 2d\delta-d^2D<2d^2D,\qquad
            \deg_Z H\le b .
\]
Discard the at most \(b\) labels killing the leading \(X\)-coefficient of \(H\). This also excludes all factors depending only on \(Z\), and ensures \(C_Y(X,z_i,P_i)\ne0\) over \(K\).

Let \(E_0=K(Z)[y]\) with \(C(X,Z,y)=0\), a separable field extension of degree \(d\). Extend the two partial derivatives uniquely to it. They commute by uniqueness, since their commutator is zero on the base. We have
\[
 y_{ZZ}=-N_2/C_Y^3,\qquad
 N_2=C_{ZZ}C_Y^2-2C_{ZY}C_ZC_Y+C_{YY}C_Z^2
\]
evaluated at \(y\). This element is nonzero. Otherwise the Taylor map in \(Z\) through order \(j\) (Leibniz and \(j!\ne0\)) gives \(C(X,Z+T,y+T y_Z)=0\bmod T^{j+1}\). Its degree is at most \(j\), so the tangent line would be a component over \(E_0\), contradicting geometric integrality and \(j>1\).

The degrees of \(N_2\) are at most \(3j-4\) in total and \(3d-2\) in \(Y\). The resultant with \(C\) in \(Y\) has \(Z\)-degree at most
\[
 d(3j-4)+(3d-2)(j-d)=3b-2j-2d.
\]
Indeed with \(e=\deg_Y N_2\) the resultant uses \(e\) coefficients of \(C\) and \(d\) of \(N_2\), of total index \(de\) by scaling \(Y\). Discard the labels where it vanishes over \(K\). For each remaining row, \(R_i=(y_{ZZ})_i\in\kappa(X)^\times\) is a well-defined nonzero rational function. Subscript \(i\) means substitution \((Z,y)=(z_i,P_i)\) in expressions with nonvanishing denominator over \(K\).

## 3. A local differentiation lemma

Use a polynomial ring in two variables over \(\kappa\), localized at a point or on an open set by inverting a polynomial. Denote this ring by \(A_0\). Let \(u\ne0\) generate a separable extension of its fraction field of degree \(d\), with degree-\(d\) equation \(F\) over \(A_0\). Write \(H_F\) for the product of the top coefficient, constant coefficient and discriminant of \(F\). Suppose a derivation \(V\) preserves \(A_0\) and is tangent to each prime factor \(g\) of \(H_F\) there, i.e. \(g\mid Vg\). If the characteristic is zero or greater than \(d\), then
\[
                     Vu/u,\qquad V^2u/u                         \tag{L}
\]
are integral over \(A_0\).

Here is a valuation proof, including the ramification step. At a height-one prime away from \(H_F\), \(u\) and \(F'(u)\) are units in the algebra obtained by adjoining \(u\) over the base DVR. This follows from the invertible top and constant coefficients and the discriminant identity. Implicit differentiation preserves this finite algebra, so (L) is integral there.

At a prime \(g\mid H_F\) let \(O\) be the base DVR, \(w\) any normalized discrete valuation above it, and \(\pi=g\). We justify that \(w(Vf)\ge w(f)\) for every nonzero field element \(f\), using \(w(0)=+\infty\). The integral closure of \(O\) is finite (it lies in the trace-dual lattice of an integral field basis by separability), and its localizations at primes over \(\pi\) are DVRs. Write \(T\) for a uniformizer of the localization for \(w\). The ramification index \(e=w(\pi)\) and residue extension degree are at most \(d\), for example by reducing the free rank-\(d\) integral closure modulo \(\pi\) and counting lengths. Thus the residue extension is separable and \(e\) is invertible in the residue field.

The losses \(w(f)-w(Vf)\) are bounded above. For integral elements of the closure use finite module generators and \(V(O)\subset O\) to get a uniform lower bound on \(w(Vf)\). The quotient rule extends that lower bound, decreased to at most zero, to the localization since its denominators are units. Writing arbitrary \(f=T^r v\) for a unit \(v\) then bounds the loss for every integer \(r\). If the maximum loss \(m\) were positive, the top action of \(V\) would give a nonzero derivation of degree \(-m\) on the associated graded ring of the valued field \(\kappa_w[\tau,\tau^{-1}]\), where \(\tau\) is the initial form of \(T\) and \(\kappa_w\) is the residue field. Explicitly the map in grade \(r\) takes \(f\) to \(Vf\) modulo elements of value \(>r-m\). It kills the base graded ring because \(V\pi\in\pi O\) and \(V(O)\subset O\). It therefore kills \(\kappa_w\) by separability, and also \(\tau\) since the initial form of \(\pi\) is a nonzero residue constant times \(\tau^e\). This contradicts the definition of \(m\). Applying the inequality twice proves the required valuation bounds.

Consequently the characteristic polynomials of the elements in (L) have coefficients integral at every height-one prime of the base. Indeed integrality at all valuations above a base DVR gives membership in its finite integral closure by localization, and multiplication on that free module gives the polynomials. Intersect the base DVRs inside their fraction field (the base is a localized UFD) to prove (L).

**Specialization detail.** If \(u_i\ne0\) over \(\kappa(X)\) and the differentiated expressions can be evaluated there, substitute in the monic relations for (L). At a site where base denominators are units, the resulting ratios are regular since the site DVR is integrally closed. Equivalently one can clear the powers of \(u\) first. For a monic relation of degree \(s\) for \(V^2u/u\), multiply by \(u^s\). This polynomial identity specializes even when \(u_i=0\) identically and then forces \((V^2u)_i=0\). These substitutions are legitimate because after localizing the base at the top coefficient the equation becomes monic up to a unit. Division by this monic equation makes the quotient inject into the field, and we may then also invert the separant. Both inverses exist over the generic row in all applications below. No assertion about specializing the whole normalization is needed.

## 4. Zeros and infinity

For a fixed site \(x\) translate \(u=y-L_x(Z)\). The product in the lemma becomes
\[
 H_x=a_d\, C(X,Z,L_x(Z))\,\mathrm{disc}_Y C,
\]
nonzero by irreducibility. Its \(Z\)-degree is at most \(b\), since the replacement constant term has degree at most \(j\). Write \(H_x=(X-x)^\ell U_x\) with \(U_x(x,Z)\ne0\) as a polynomial. At most \(b\) labels at this site kill \(U_x(x,Z)\). At every other surviving label, in the local ring at \((x,z_i)\) the only possible prime factor of \(H_x\) is \(X-x\). Take \(V=\partial_Z\), tangent to this factor. Since \(V^2u=y_{ZZ}\), the lemma gives
\[
             \operatorname{ord}_x R_i\ \ge\
             \operatorname{ord}_x(P_i-L_x(z_i)).
\]
If the difference is identically zero the specialization detail already contradicts \(R_i\ne0\). Thus each hit outside the site exceptions yields a zero, even at a repeated root of the specialized equation.

For infinity put \(T=1/X,\ u=T^D y\), and use \(F=T^\delta C(T^{-1},Z,T^{-D}u)\). Then \(H_F=T^{2d\delta-d^2D}H(T^{-1},Z)\). After removing its power of \(T\), its value at zero is precisely the leading coefficient protected in §2. The same lemma with \(\partial_Z\) at \(T=0\) gives regularity of \(T^D R_i\), since \(T^D P_i(T^{-1})\) is regular. This charges at most \(D\) poles at infinity.

## 5. Finite poles

Let \(G\) be the product once each of the distinct irreducible factors of \(H\) of positive \(X\)-degree. Write \(h=\deg_X G<2d^2D\), \(\deg_Z G\le b\). For surviving labels \(G_i=G(X,z_i)\) retains degree \(h\), and the omitted factors are units there. Outside the roots of \(G_i\), the row expression for \(R_i\) is regular by the discriminant and the top coefficient. If \(h=0\), there are no finite poles.

For \(h>0\), take
\[
               V=a\partial_Z+c\partial_X,\quad a=G_X,\quad c=-G_Z.
\]
As \(VG=0\), \(V\) is tangent to each distinct factor. Apply §3 to \(y\) after inverting the omitted factors in \(Z\). The row values of \(Vy\) and \(V^2y\) are regular at all finite places, since \(P_i\) is. Write \(B_i=(y_Z)_i\). Differentiating along the polynomial row in \(X\) gives \((y_X)_i=P_i'\), \((y_{XX})_i=P_i''\) and \((y_{XZ})_i=B_i'\), by implicit differentiation at the generic row. Consequently both expressions
\[
 a_i B_i+c_iP_i',\qquad
 a_i^2R_i+2a_ic_i B_i'+c_i^2P_i''+(Va)_i B_i+(Vc)_i P_i'
\]
are regular. At a root of \(G_i\) of multiplicity \(r\), \(s=\operatorname{ord}a_i=r-1\) because \(h<p\) in finite characteristic. If \(s=0\), first \(B_i\), then \(R_i\), is regular. Otherwise \(B_i\) has pole order at most \(s\), so \(a_iB_i'\) has pole order at most one, and \((Va)_i=a_i(a_Z)_i+c_i(a_X)_i\) has order at least \(s-1\). Hence \(a_i^2R_i\) has pole order at most one. This proves the pole bound \(2s+1\le3s\).

The local bound can be attained. For \(Y^r=X^r+Z(1+X^{2r})\), \(z=0,P=X,D=2\), the reduced horizontal divisor has multiplicity \(r\) on the specialized row at zero. There
\[
         y_{ZZ}=-\frac{(r-1)(1+X^{2r})^2}{r^2 X^{2r-1}},
\]
with pole order \(2r-1\). The same formula holds after changing \(X\) to \(1/T\) and scaling the value by \(T^2\). Thus the excess at infinity can also be \(2r-1\) if we omit the leading-coefficient exclusion.

The resultant \(\operatorname{Res}_X(G,G_X)\) is nonzero by squarefreeness over \(\kappa(Z)\) and the characteristic bound. It has \(Z\)-degree at most \((2h-1)b\). Its order at \(z_i\) is at least \(\deg\gcd(G_i,G_i')=\sum s\), by the specialized Sylvester matrix corank (reduce a constant change of basis to expose that many vanishing columns). Distinct labels therefore cost in total at most
\[
                  3(2h-1)b\le 12d^2Db
\]
finite poles counted with order. This uses only the collisions charged by the reduced divisor, regardless of how singular the original equation is.

This gives (1) with just the first finite-pole estimate. Indeed let \(M'\) count the surviving labels. Distinct hits give at least \(M'A-nb\) finite zeros summed across the nonzero \(R_i\). Their total number of poles, including infinity, is at most \(M'D+12d^2Db\). Compare on the projective \(X\)-line and add the two global exceptional sets. The next section improves the finite term for large \(d\).

## 6. A second finite-pole bound

We work with \(E_0\) of §2, abbreviated to \(E\) throughout this section. Define
\[
 L=2d\delta-d^2D,\qquad
 V=6d\delta j-3d^2(Dj+\delta)+2Dd^3 .
\]
The hypotheses give \(L\ge d^2D\), and \(p>L\) in positive characteristic. For a rational function \(u\) of \(X\) put \(c_x(u)=\max(0,-\operatorname{ord}_x u)\), with \(c_x(0)=0\). We prove
\[
 \sum_{i,x} c_x(B_i)\le V,\qquad
 \sum_{i,x}\big(c_x(R_i)-c_x(B_i')\big)_+\le7V,\qquad
 \sum_{i,x} c_x(R_i)\le9V,                                      \tag{2}
\]
over finite \(x\) and surviving \(i\). The third inequality follows from the first two since \(c_x(B_i')\le2c_x(B_i)\). We have \(9V<(54d^2j-\tfrac{45}2 d^3)D\), proving the remaining part of (1).

### Degrees from monomial counts

Let \(\mathcal P\) be the nonnegative exponent polytope cut out by \(c\le d,\ a+Dc\le\delta,\ b+c\le j\). Use \(U_n\subset E\) for the \(\kappa\)-span of the evaluated monomials in \(n\mathcal P\). It contains 1, the spaces multiply into the summed index, and their union is the affine coordinate ring. Write
\[
 T(n)=\sum_{c=0}^{nd}(n\delta-Dc+1)(nj-c+1).
\]
Then
\[
 \dim U_n=T(n)-T(n-1)=\tfrac V2 n^2+O(n)\qquad(n\ge1).
\]
For the equality take \(j\) to be the actual total degree in \(Z,Y\), as we may throughout since \(V\) increases with \(j\). Every multiple of \(C\) supported in \(n\mathcal P\) is \(C\) times a polynomial supported in \((n-1)\mathcal P\), by additivity of the three maximum weights under multiplication. The cubic coefficient of \(T(n)\) is \(\int_0^d(\delta-Dt)(j-t)\,dt=V/6\). Over \(\kappa(Z)\) the identical two-variable argument omitting \(b\) gives dimension \(Ln+O(1)\), using the sum of \(n\delta-Dc+1\). Irreducibility over \(\kappa(Z)\) follows from primitivity there.

Two consequences will be useful.

* If \(f=y\) or \(f=y_Z=-C_Z/C_Y\) is transcendental over \(\kappa(Z)\), then
  \([E:\kappa(Z,f)]\le L\). Indeed its numerator and denominator belong to the two-variable index-one space. Clear common denominators of any \(q\) independent elements over \(\kappa(Z,f)\), putting them in some fixed index \(h\). Multiply each by \(1,f,\ldots,f^n\) and clear the common \(n\)-th denominator power. The \(q(n+1)\) independent elements over \(\kappa(Z)\) fit in index \(n+h\).
* Suppose \(u,v\) are algebraically independent ratios with a common denominator and both numerators and denominator in \(U_w\). Then \([E:\kappa(u,v)]\le w^2 V\). The same argument uses the \(\binom{n+2}{2}\) monomials of total degree at most \(n\) and index \(wn+h\).

In particular \((y_X,y_Z)\) costs at most \(V\) if independent. The derivatives \(((y_Z)_X,(y_Z)_Z)\) cost at most \(9V\) by the cubic numerators and common denominator \(C_Y^3\). These estimates would give \(11V\) for the last bound of (2) with the argument below. A mixed count at the end of this section sharpens the second field degree to \(7V\).

### Why one fibre counts the extra orders

Apply the following argument twice, with \(f=y\) and \(f=y_Z\). On a surviving row \((f_X)_i=(f_i)'\). At a finite point \(x\) charge
\[
             m_{ix}=(c_x((f_Z)_i)-c_x((f_X)_i))_+ .
\]
If any charge is positive, \(f_Z\ne0\) and on the generic point of each charged row it is nonzero as well. Form
\[
          r=1/f_Z,\qquad s=f_X/f_Z,\qquad
          S=\operatorname{Spec}\big(\text{integral closure of }
                 \kappa[X,Z,r,s]\text{ in }E\big).
\]
This is a normal affine surface finite over the indicated affine image. Crucially the image records **only** \(X,Z,r,s\).

At a charged point \(r_i,s_i\) are both regular and vanish to common order at least \(m_{ix}\), with equality for the smaller order. The row lifts to \(S\). Indeed at the generic row the local ring of \(C=0\) is regular by the separant and contains the displayed ring. Hence it contains its integral closure in \(E\). Reduce into \(\kappa(X)\) there. All reductions of integral elements are integral over the site DVR because the four displayed coordinates are regular at \(x\). They therefore lie in that DVR. This gives a point \(Q_{ix}\) of \(S\) over \((x,z_i,0,0)\), together with a local map to the site DVR. Different charges have different images by distinctness of labels.

We claim that no curve in \(r=s=0\) passes through \(Q_{ix}\). For such an irreducible curve \(T\), \(H\) vanishes on \(T\). Away from \(H=0\), the top coefficient and discriminant are invertible, so \(y\), the inverse separant and both derivatives used in \(f_Z\) are regular on the normalization there. This contradicts \(r f_Z=1\). If \(Z\) were constant on \(T\), then \(Z=z_i\), and \(H(X,z_i)\ne0\) as a polynomial forces \(X\) constant too. Finiteness excludes such a curve.

Suppose \(Z\) varies. The plane image is a component of \(H=0\) of degree over the \(Z\)-line at most \(L\). The valuation of \(T\) restricts to a positive multiple of the corresponding plane valuation because its center has codimension one on the plane. Its residue extension has degree at most \([E:\kappa(X,Z)]=d\). Both steps are separable since the individual degrees are below the characteristic when finite. In particular \(dZ\ne0\) on \(T\).

At the generic point of \(T\) the surface is smooth over the perfect ground field. The identity
\[
                            dZ=r\,df-s\,dX
\]
holds in the rational differentials. If \(f\) is regular there it restricts to \(dZ=0\) on \(T\). Otherwise put \(f=t^{-u}v\) for a local uniformizer \(t\), a unit \(v\), and \(u>0\). This pole implies \(f\) is transcendental over \(\kappa(Z)\), since the valuation is trivial on that field. Its restriction to \(\kappa(Z,f)\) has ramification index \(u\) above \(f=\infty\), hence \(u\le L\) by the preceding degree bound. Thus
\[
                   t^{u+1}df=t\,dv-u v\,dt
\]
is regular and nonzero modulo \(t\) in the surface differentials, by smoothness at the generic point of the reduced curve. Since \(r\,df=dZ+s\,dX\) is regular, \(r\) vanishes to order at least \(u+1\). In the differentials on the curve the right side of the last display vanishes, so again \(dZ=0\). This proves the claim in both cases.

In the local ring at each \(Q_{ix}\), \(r,s\) are consequently a system of parameters, hence a regular sequence by normality in dimension two. For \(I=(r,s)\) the associated graded ring is a polynomial ring in the two initial forms over the quotient by \(I\). One can see independence in grade \(l\) by reducing a homogeneous relation modulo \(r\), cancelling \(s^l\), then removing the resulting term and cancelling \(r\) by \((I^{l+1}:r)=I^l\). The colon equality follows by writing \(I^{l+1}=rI^l+(s^{l+1})\) and using regularity of \(s\) modulo \(r\).

For each charge choose \(m_{ix}\) polynomials in \(X,Z\) whose restrictions form the monomial basis of the corresponding row modulo \((X-x)^{m_{ix}}\) and vanish in all other such truncations. This is ordinary Chinese remaindering for the ideals \((Z-z_i,(X-x)^{m_{ix}})\). At the charged points the maps to these truncations kill \(I\). The chosen polynomials are independent over \(\kappa(r,s)\). Indeed in a nontrivial polynomial relation take the smallest total degree in \(r,s\) with a nonzero coefficient. In the associated graded ring at every charged point each coefficient combination of the chosen polynomials must vanish modulo \(I\). The truncations force every coefficient at that degree to vanish. This also excludes a polynomial relation between \(r,s\) themselves when there is any charge. Hence
\[
                 \sum m_{ix}\le [E:\kappa(f_X,f_Z)]
\]
whenever the left side is positive. This argument avoids assuming a finite gradient map at points unrelated to our rows.

### A mixed degree count for the second map

Write \(v=y_Z,\ a=v_X,\ g=v_Z\) and assume \(a,g\) algebraically independent. Keep one extra variable \(v\) in the monomial count. Define
\[
 T_{n,m}=U_n+U_n v+\cdots+U_n v^m,\qquad h(n,m)=\dim_\kappa T_{n,m}.
\]
For large \(n,m\), \(h\) is a polynomial. Here are details to avoid any assumption on saturation of a monomial semigroup. Every exponent in \(n\mathcal P\) is a sum of \(n\) lattice exponents in \(\mathcal P\): distribute \(c\) into \(n\) bins of capacity \(d\), then distribute \(a,b\) independently using the remaining capacities \(\delta-Dc_i,\ j-c_i\) in each bin. Thus the bigraded algebra with pieces \(T_{n,m}\) (attach two grading indeterminates) is generated in degrees \((1,0),(0,1)\). The polynomial claim follows by presenting it as a quotient of a polynomial ring in these degrees, passing to an initial monomial ideal and counting standard monomials by inclusion-exclusion over finitely many generators. Each divisibility condition shifts a product of binomial counts by fixed indices.

We have
\[
 \dim U_n\le h(n,m)\le (m+1)\dim U_n-m\dim U_{n-1}.
\]
For the upper bound the formal polynomials of degree at most \(m\) with coefficients in \(U_n\) have in the kernel all multiples of \(C_Z+T C_Y\) by polynomials of degree at most \(m-1\) with coefficients in \(U_{n-1}\), an injective multiplication in \(E[T]\). The bounds and the univariate dimension formula above imply the polynomial has degree at most two with quadratic part
\[
                        \tfrac V2 n^2+\beta nm,\qquad 0\le\beta\le V.
\]
Indeed one may scale along every positive rational ray and compare the leading forms with \(Vn^2/2\) and \(Vn^2/2+Vnm\), then take limits toward the axes.

Over \(\kappa(g)\), the span of \(T_{n,m}\) in \(E\) has dimension at most
\[
                            h(n,m)-h(n-1,m-2).
\]
To justify the subtraction, first extend scalars by an **independent** indeterminate \(G\), then evaluate \(G\mapsto g\). In the kernel lie the multiples of
\[
          G C_Y+C_{ZZ}+2vC_{ZY}+v^2 C_{YY}
\]
by the scalar extension of \(T_{n-1,m-2}\), since twice differentiating \(C=0\) gives this relation. Multiplication before evaluation is injective in \(E(G)\), and evaluation of scalar coefficients is defined since \(g\) is transcendental over \(\kappa\).

Finally,
\[
  a=-\frac{(C_{XZ}+v C_{XY})C_Y-C_X(C_{ZY}+v C_{YY})}{C_Y^2}.
\]
Both numerator and denominator fit in \(T_{2,1}\). For \(q\) elements independent over \(\kappa(a,g)\), clear denominators to put them in \(U_l\) for fixed \(l\). Their products with \(1,a,\ldots,a^t\), after common denominator clearing, are independent over \(\kappa(g)\). At \((n,m)=(2t+l,t)\) this gives
\[
 q(t+1)\le h(n,m)-h(n-1,m-2)=(2V+5\beta)t+O(1).
\]
Consequently \(q\le7V\), completing the refinement.

### Enlarging the multiplier space

There is a further saving with the same hypotheses. In the calculation for \(h(n,m)\), enlarge the coefficient space \(U_{n-1}\) by allowing \(b+c\le (n-1)j+1\). Both \(C_Y,C_Z\) satisfy \(b+c\le j-1\), so the multiplication still fits. The added dimension for large \(n\) is
\[
 \sum_{c=0}^{(n-1)d}((n-1)\delta-Dc+1)
 -\sum_{c=0}^{(n-2)d}((n-2)\delta-Dc+1)
 =Ln+O(1).
\]
Indeed the first sum counts the extra scalar exponent and the second subtracts the extra multiples of \(C\). Thus \(\beta\le V-L\). Similarly for the first map when the two gradients are independent, work over \(\kappa(v)\) and subtract this same enlarged space from \(U_n\) by \(C_Z+v C_Y=0\), extending scalars first by an independent variable as above. Powers of \(y_X\) cost index one after clearing \(C_Y\). This gives field degree at most \(V-L\). The finite charge for \(R_i\) is therefore at most \(2(V-L)+2V+5(V-L)=9V-7L\). We use the simpler \(9V\) in (1).

## 7. From components to rank

For a given primitive equation over \(\kappa[X,Z]\), geometrically integral over \(K\) as above, if \(h<p\) and \(j<p\) (or in characteristic zero), the proof starting with \(H\) needs no preliminary population or height assumption. With \(b\) as in §1 the more precise estimate is
\[
 M\le 4b-2j-2d+
 \left\lfloor\frac{nb+3\max(0,2h-1)\deg_Z G}{A-D}\right\rfloor .
\]
For \(h=1\) the polar charge can be set to zero as well. Thus the height argument is only needed to control the collision term and the characteristic from the input bounds.

For a covering polynomial of total degree at most \(J\) and value degree at most \(m\ge1\), the number of rows on nonlinear geometric components is at most
\[
           J K_m,\qquad
           K_m=\max\left\{14m,\ 8m+\frac{2mn+\min(24m^3,54m^2)D}{A-D}\right\}
\]
in characteristic zero or \(p>\max(J,2m^2D)\). Indeed (1) works also for \(d=1,j>1\) using discriminant \(1\), with \(C_{YY}=0\) in the numerator. Alternatively the first proof suffices for \(d=1\). Use \(b\le2dj\) and sum over components. Each vertical line adds at most one label. If the original MCA nonjointness condition holds, any other line adds at most \(n-A+1\) labels. To see this when there are two or more rows on the line, interpolate those two rows to write it as \(Y=U(X)+Z W(X)\) with \(\deg U,\deg W\le D\). On the \(c\) sites where this agrees identically with the received line, every row hits. On the other sites at most one does per site, and each row needs at least one such hit by nonjointness. The line population is at most \((n-c)/\max(1,A-c)\le n-A+1\). The number of nonvertical line components is at most \(m\). Charging vertical lines to \(J K_m\) gives
\[
                         M\le m(n-A+1)+JK_m.                    \tag{3}
\]
Thus above that count the columns \(z_i^aP_i(X)^c\) with \(a+c\le J\), \(c\le m\) are independent over \(K\). This applies to a scalar projection of interleaved witnesses chosen as in [the preceding plane estimate](mca-plane-population.md#6-consequences-for-over-budget-ranks).

At the BLS scalar prime put \(\mathcal B=\lfloor p/2^{128}\rfloor\). Suppose there are \(\mathcal B+1\) distinct bad scalars at the indicated agreements on length \(2^{30}\). The following are values of \(J\) through which every such matrix has full column rank. They are rounded down to two significant digits.

| Rate | Agreements | \(m=3\) | \(m=100\) | \(m=10^6\) |
|---|---:|---:|---:|---:|
| 1/2 | 553650580 | \(96\cdot10^{32}\) | \(89\cdot10^{29}\) | \(89\cdot10^{21}\) |
| 1/4 | 281018368 | \(14\cdot10^{33}\) | \(13\cdot10^{30}\) | \(13\cdot10^{22}\) |
| 1/8 | 146800640 | \(26\cdot10^{33}\) | \(26\cdot10^{30}\) | \(26\cdot10^{22}\) |
| 1/16 | 73400320 | \(24\cdot10^{33}\) | \(26\cdot10^{30}\) | \(26\cdot10^{22}\) |

### Linear growth really occurs

One cannot replace the linear dependence on \(j\) for fixed \(d,\gamma\) by a sublinear one. Take \(j\ge4\) a power of two, \(n=8j\), \(D=2j-1\) and \(A=3j+1\). In a field satisfying (1) with a primitive \(8j\)-th root \(w\), use its powers for the grid. The curve \(Y^3=Z^j\) is geometrically integral. Indeed substituting \(Y=t^j,Z=t^3\) distinguishes the exponents of \(1,Y,Y^2\) modulo three. Take
\[
                  (z,P)=(w^{3h+8i},w^{hj}),
          \qquad h\in\{0,1\},\quad 0\le i<j.
\]
These \(2j\) rows have distinct labels and lie on the curve. Give each group indexed by \(h\) its own \(3j\) sites with constant received value \(w^{hj}\), and each row a distinct remaining site with line \(P+Z-z\). Every row has \(A\) designated hits. A joint explanation on them would have slope zero on more than \(D\) sites and one at the extra site. This example has quarter rate and \((A-k)/n>1/8\). It concerns the population on a specified curve. It supplies no production budget violation.

## 8. Exact checks and limitations

Run the [verification program](../../../scripts/probes/probe_mca_scalar_curvature.py) with `python3 -B scripts/probes/probe_mca_scalar_curvature.py`. The script uses only standard Python and checks the following.

* 1,185 choices of cap data verify the weight ratio and degree arithmetic, including \(j\) much larger than \(d\).
* At each of \(1009,65537,2^{31}-1,2^{61}-1,2^{127}-1\), for \(3\le d\le8,\ 1\le r\le3\), specialize \(Y^d-Y=X^{rd}-X^r+Z\) to \(z=0,P=X^r\). Compute the curvature from the equation's partial derivatives. For \(t=X^{rd}-X^r+Z\) the reduced product \(G\) is proportional to \(t[d^dt^{d-1}-(-(d-1))^{d-1}]\), since the critical points satisfy \(dY^{d-1}=1\). Its factors over the constants are distinct translates of \(t\). At \(z=0\), the pole degree is \(3r(d-1)\) and the gcd degree is \(r(d-1)+r-1\). In particular the cubic of §1 has pole degree six and Sylvester corank two.
* For \((X-Z)^dY^d=X^d+Z\) at \(z=0,P=1\), the reduced product is \((X-Z)(X^d+Z)\). The leading coefficient itself vanishes at the collision. The pole degree is \(2d\), with gcd degree \(d\).
* Both tests check that the curvature denominator divides its numerator times \(\gcd(G_i,G_i')^3\) in the polynomial ring. This checks poles over the algebraic closure including nonsplit factors. For \(h\le50\) the script also computes the Sylvester corank by matrix elimination.
* For \(2\le r\le10\) it checks the pole order \(2r-1\) at both zero and infinity in the sharp example of §5.
* For \(d=3,4,5\) take \(Q=\prod_{i=0}^3(X-i)\) and \(Y^d-Q^{d-1}Y=ZQ^d\). It is irreducible over \(\overline K\) by linearity in \(Z\). At \(z=t^d-t,\ P=tQ\), avoiding zero and critical values, use \(14d^2+1\) distinct labels. Here \(G=Q\) up to units after discarding factors purely in \(Z\). The computed curvature is \(-d(d-1)t^{d-2}Q/(dt^{d-1}-1)^3\). The four common sites with \(L_x=0\) give its zeros and it has a pole of order four at infinity. Two further sites per row have received lines \(Q(x)t\) and \(Q(x)(t+Z-z)\), respectively, using that row's \(t,z\). These hits lie in the translated constant-term exceptions. A joint explanation on the six marked hits would require both polynomials to be multiples of \(Q\), impossible because the two prescribed slopes divided by \(Q(x)\) differ. These examples exercise the exceptional-site accounting with actual nonjoint witnesses.

The program also checks 256 pairs of leading coefficients by integer differences, the mixed difference, the two-group examples on six subgroup lengths over both 65537 and the BLS scalar field, and the rank table of §7 with exact rational arithmetic.

The checks illustrate the formulas. They neither certify the general proof in Lean nor infer a large-field bound by extrapolation. The proof does not control inseparable reduced factors in \(X\) outside its characteristic regime, and does not force a covering equation for a general MCA instance.
