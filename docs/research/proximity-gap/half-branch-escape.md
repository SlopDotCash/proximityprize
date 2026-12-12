# Ramification outside four values at the half-rate successor

Every triangle pencil required for failure at **268,435,457 errors** on the first prime has **at least five geometric branch values**. More precisely, sum the local weights \(e_x-1\) at all points whose images avoid a chosen set of three or four values. Here \(e_x\) denotes local degree. The lower bounds hold for *every* choice of the values, including values over the algebraic closure.

| Marking | \(\rho\) | \(\delta\) | Outside three | Outside four |
|---|---:|---:|---:|---:|
| Six doubles | 2 | 1 | 134,217,723 | 25,565,277 |
| Five doubles | 2 | 0 | 134,217,724 | 25,565,278 |
| Triple and three doubles | 1 | 0 | 134,217,724 | 25,565,278 |

A [simultaneous test](half-slope-quotient.md) strengthens the four-value column to at least 29,826,145 by using one quotient for three local degrees.

This necessary condition leaves open the case of many simple critical points with distinct images. It does not change the known interval for the first failure.

## Why one extra coefficient helps

The [logarithmic tangent](half-successor-log-tangent.md) gives a second map \(B\) that agrees with \(T\) at every critical point. A test linear in \(B\) can spend almost its entire degree on prescribed zeros at the grid. Its restriction to the diagonal \(B=T\) then determines which critical fibers it detects. With three target values the remaining count already forces ramification outside them. With four values the direct count loses one full copy of the degree. The key is to retain the freedom to add a multiple of \(T-B\). It leaves the diagonal unchanged and cancels the first nonzero coefficient simultaneously at every point of a chosen index in a chosen fiber. Tuning for index two pays for simple critical points. Summing the three-value test pays for higher indices.

The use of a nearby map was motivated by the tangent comparison in the [Vojta manuscript](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). The argument here uses only rational functions over the given field and its algebraic closure. No number-field height inequality or conjecture is an input.

## Input and notation

Use the [punctured four-list reduction](first-prime-punctured-four-list.md) and the [paired formulas](four-fiber-quadratic-characters.md). Work geometrically at \(p=2^{158}+192\cdot 2^{30}+1\), \(n=2^{30}\), \(d=n/4-1=268435455\), on the grid \(\mathcal H=\mu_n\). The degree-\(d\) map \(T\) has three full simple fibers in the grid. It agrees with a degree-\(\rho\) map \(r\) at a set \(M\) of \(d-\delta\) other grid sites. There is no agreement off the grid. Indeed before changing chart, \(r=T/V\) for the companion \(V\), and off the grid both maps are finite and nonzero with \(V\ne1\). The parameters in the table apply in either orientation.

Take any set \(S\) of \(m\ge3\) distinct target values disjoint from the three fixed labels. Assume \(m\rho<d-\delta\), which holds in particular for three, four and five values. For the lower bounds on outside ramification this costs no generality. Replace any fixed labels by new unbranched values, since the fixed fibers are simple. Choose a common target chart for \(T,r\) with \(S\), the fixed labels \(a_1,a_2,a_3\), all critical images and the images of the grid finite. Put
\[
 P(z)=\prod_{i=1}^3(z-a_i),\quad K(z)=\prod_{t\in S}(z-t),\quad
 r=N/Q,\quad b=6+\rho+\delta.
\]
Use coprime homogeneous forms \(N,Q\) of degree \(\rho\). Let \(c\) count distinct critical points outside the grid and the two source points \(0,\infty\). Let \(u\) count the part of \(c\) mapping outside \(S\), and let \(R\) count **all** ramification outside \(S\), with weights. Thus \(u\le R\).

Recall the [auxiliary map and local expansions](half-successor-critical-points.md#the-auxiliary-map)
\[
 L=(x^n-1)^2 T'/(n x^{n-1}),\qquad B=T-2T'/(L'/L),\qquad
 \deg B=5d+4+c.
\]
The construction commutes with constant target projectivities. In finite charts \(T-B\) has order \(e_x\) at each grid site, boundary point and remaining critical point. There are no other coincidences. At a fixed site over \(a_i\), \(B-a_i\) has order at least three. At a critical point outside the grid and boundary over \(t\), of index \(e\), the leading term of \(T-B\) is \(2e/(e-1)\) times that of \(T-t\), since \(L\) has order \(e-1\). All these indices are tame.

## A simultaneous test

Leave three members of \(S\) untuned. At each of the other \(m-3\) values \(t\), choose a local degree \(j_t\) from 1 to \(d\). Let \(N_t\) count **all** sites of exactly that degree over \(t\). Then
\[
           d+\sum_{\text{tuned }t} N_t\ \le\ (m-3)d+b+R+u .      \tag{1}
\]
In particular \(d\le b+R+u\) for three values. For four, the number of sites of any one index over any one of the four values is at most \(b+R+u\).

### Construction

Put \(k=m+3\). Work with forms \(G(z)-wA(z)\) of bidegree \((k,1)\) on the two target lines, in affine notation. Their coefficients will be linear homogeneous in \(Q,N\). Prescribe
\[
 D(z)=G(z)-zA(z)=P(z)K(z)(Qz-N),\qquad
 (z-a_i)^3\mid G(z)-a_i A(z).
\]
For each tuned value require
\[
              (j_t-1)D'(t)+2j_t A(t)=0,                        \tag{2}
\]
where primes on polynomials in \(z\) mean differentiation in \(z\). These prescriptions give a unique lift. The top coefficient of \(A\) is minus the degree-\((k+1)\) coefficient of \(D\) so \(G=D+zA\) has degree at most \(k\). At the three marks prescribe \(A(a_i)=-D'(a_i)\) and \(A'(a_i)=-D''(a_i)/2\). These six conditions and the \(m-3\) tuned values determine the remaining \(k\) coefficients by polynomial interpolation. In particular the solution depends linearly on the two parameters.

For four values this can also be seen directly. Lift \(P K\) at degree six to \(G_0-wA_0\) with the same fixed contacts. For the tuned value \(a\) the degree-seven lift is
\[
 (Qz-N)(G_0-wA_0)+(z-w)\kappa(Qa-N)P(z)^2 .
\]
Equation (2) uniquely determines the constant \(\kappa\), since \(P(a)\ne0\).

### Why the evaluation is nonzero

Write \(A=Q A_0^*-N A_1^*\) as a polynomial in independent parameters and let
\[
                         \Delta=A_0^*-zA_1^* .
\]
It has degree at most \(k\) since \(A_1^*\) has degree at most \(k-1\). It vanishes to order at least two at each fixed label. Indeed apply the two interpolation conditions to \(D_0=zPK\) and \(D_1=PK\) and subtract, using \(D_0=zD_1\). It vanishes at every tuned value by (2) since \(D_0'(t)=t D_1'(t)\). This accounts for \(6+m-3=k\) roots with multiplicity.

Suppose \(G(T)-B A(T)\) vanishes identically. If \(\Delta=0\), factor \(QT-N\) out of this identity, obtaining
\[
              P(T)K(T)+(T-B)A_1^*(T)=0 .
\]
Here \(T\ne r\) generically by degree. Evaluating the factored identity on \(M\) requires \(r\in S\) everywhere there. This contradicts \(m\rho<d-\delta\).

Thus \(\Delta\) is nonzero at each of the three untuned values \(t\). Outside the grid and boundary, an index-one site over \(t\) requires \(A(t)=0\) by the lack of diagonal coincidence. A site of index \(e=2\) or 3 requires
\[
                        (e-1)D'(t)+2e A(t)=0
\]
by the leading coefficient above. In taking that coefficient the source dependence introduces no lower terms, since \(D(t)=0\) identically. Each test is a nonzero linear form in \(Q,N\), as specialization at \((1,t)\) gives \(\Delta(t)\) or \(2e\Delta(t)\). Each therefore holds at most \(\rho\) times for a given index.

Above each untuned value the grid contributes at most \(\rho+4+\delta\) sites, using \(M\) and the \(4+\delta\) leftover grid points. The boundary adds at most two. Thus in the three fibers at most \(3(4\rho+6+\delta)\le45\) sites have index below four. If \(s\) sites have low index and \(l\) have high index, then \(s+4l\le3d\), while \(3d-s-l\le2d-2\) by the ramification formula on the projective line. This contradicts \(s\le45\).

### Counting orders

The nonzero evaluation is a section of degree \(kd+5d+4+c+\rho\), using homogeneous coordinates for \(T\) and \(B\). The fixed sites supply \(9d\) orders. Each point of \(M\) contributes at least one. At a critical site over a member of \(S\), both terms of
\[
                  D(T)+(T-B)A(T)
\]
vanish to order at least \(e\). Even on \(M\) this leaves the weight \(e-1\) in addition to its first order. Each such site counted in \(c\) gives a further unit.

Every site counted in \(N_t\) adds at least one more. Off the grid and boundary this follows from (2) for \(e\ge2\), and from \(G(t)=A(t)=0\) for \(e=1\), including when \(B\) has a pole by using homogeneous coordinates. On the grid or boundary outside \(M\) the order \(e\) already pays for the weight and this extra unit. On \(M\) over a tuned value both \(Qt-N\) and \(A(t)\) vanish there by (2), so the order is at least \(e+1\).

The resulting comparison is
\[
 9d+(d-\delta)+(2d-2-R)+(c-u)+\sum N_t
           \ \le\ kd+5d+4+c+\rho .
\]
Rearranging gives (1).

## Three and four arbitrary values

For three values use \(u\le R\) in (1). For four values write \(N_j\) for the number of index-\(j\) sites in their union, and \(U=N_1\). Applying (1) separately at each of the four values gives \(N_j\le4(b+R+u)\). The \(4d\) units of degree are spread over \(2d+2+R\) distinct sites by Riemann–Hurwitz. Summing \(3-e\) gives
\[
 2U+N_2=2d+6+3R+\sum_{\rm inside}(e-3)_+.
\]
Thus \(21R\ge 2d+6-12b\), giving the table. Also
\[
           2U\ge 2d+6-5R-4b,\qquad U=4+2R+E,                  \tag{3}
\]
where \(E=\sum_{\rm inside}(e-2)_+\). These imply \(9U\ge4d+32-8b\). If a fixed mark belongs to the four values, \(U\ge d\) already and the triple bound applies to the other three.

An alternative count for the same ramification bound uses only index two in the tuned test. Let \(G_*\) count critical sites inside on the grid or boundary. Sum the three-value inequality over the four triples. Inside sites enter once, those outside four times. Thus
\[
 4d\le4b+2d-2+c+3(R+u),\qquad c+E+G_*\le2d-2 .
\]
Consequently \(E+G_*+4\le4b+6R\). Since \(2d-2-R\le N_2+G_*+2E\), the same conclusion follows. This is the counting path checked in Lean.

## How many points can be unramified?

There must be **at least 156,587,343 unramified sites** over any four target values. The following second derivative calculation gives this improvement over (3). Let \(s\) count sites in the support of the divisor of the pullback of a quadratic differential with simple poles at the four values and no other poles or zeros. We prove
\[
                   s\ge d-4\rho-2\delta-4.                    \tag{4}
\]
It suffices to treat four values disjoint from the marks. By (3) there are more than 100 simple sites. Move a value with at least \(U/4\) of them to infinity, and write \(K_3\) for the monic cubic of the remaining values. Put \(H=T'^2/K_3(T)\). Thus \(H\,dx^2\) has order \(e-2\) over the four values and \(2e-2\) elsewhere, including in reciprocal coordinates.

Write \(T=I/J\) with coprime polynomials of maximum degree \(d\), and define
\[
 f=P(z)(Qz-N),\quad x^n-1=\beta J^4 f(x,T),\qquad
 K_0=4J'/J-(n-1)/(2x)+\beta'/\beta+H'/(4H).
\]
Every site of \(M\) is a simple contact, by \(T-r=r(V-1)\) in the initial chart with a simple unit fiber of \(V\). Any other contact lies above a mark, since off these fibers \(V=1\) is necessary for contact. Thus \(\beta\) has at most \(4+\delta\) distinct finite zeros and all finite poles are fixed contacts. The moving factor \(QI-NJ\) has degree at most \(d+\rho\), leaving at most \(\rho+\delta\) such exceptional fixed sites.

Write
\[
 t_i=\sum_{j\ne i}\frac1{a_i-a_j}+\frac{K_3'(a_i)}{4K_3(a_i)},\qquad
 L_i=a_i Q-N .
\]
At every nonexceptional site over \(a_i\),
\[
               K_0=-L_i'/L_i-(t_i+Q/L_i)T' .
\]
Indeed the second derivative divided by the first of \(\beta J^4 f(x,T)\) at the simple zero equals \((n-1)/x\). Expanding gives
\(2\beta'/\beta+8J'/J+2L_i'/L_i+(f_{zz}/f_z)T'+T''/T'\).
Use \(2T''/T'=H'/H+(K_3'/K_3)(T)T'\).

Interpolate quadratics \(A,C\) in \(z\) by \(A(a_i)=L_i w_i,\ C(a_i)=L_i'w_i\), writing \(A_2\) for the quadratic coefficient. Choose the \(w_i\) and \(D_0\) to satisfy
\[
                  D(a_i)=(Q+t_i L_i)w_i,\qquad D=D_0+4A_2z.
\]
These are three linear equations with one constant column and three of degree at most \(\rho\) in \(x\). Minors give a nonzero polynomial solution of degrees \(\deg w_i\le2\rho,\ \deg D_0\le3\rho\). For rank below three use a maximal independent minor and one extra column, setting the remaining variables to zero. Hence \(A\ne0\), the \(x\)-degrees of \(A,D\) are at most \(3\rho\) and that of \(C\) at most \(3\rho-1\).

Consider \(F=J^2(A(T)K_0+C(T)+D(T)T')\). The highest pole terms cancel since
\[
            4A_2 J^2(T^2 J'/J+TT')=4A_2 I I'.
\]
At a finite simple pole of \(T\) away from zero and the divisor of \(\beta\), the residue of \(F\,dx\) is \(-A_2 I^2/4\) by the order of \(H\). If \(F\) vanished identically, this would force \(A_2=0\), since more than \(3\rho\) such poles remain after exclusions.

Then \(D_0\ne0\), as \(Q+t_i L_i\) is nonzero for each \(i\). The affine polynomial \(A/D_0\) takes values \((a_i-r)/(1+t_i(a_i-r))\) at the three marks. Their collinearity is an identity in the indeterminate \(r\) since \(r\) is nonconstant. Clear all denominators and specialize to \(r=a_i\). This gives
\((a_j-a_i)t_j=(a_k-a_i)t_k\) for each permutation \((i,j,k)\). The three equations have determinant up to sign twice the product of the pairwise differences, forcing all \(t_i=0\). Now \(A,C,D\) equal \(Qz-N,Q'z-N',Q\) up to a common factor \(D_0/Q\). Thus
\[
                 K_0+(QT-N)'/(QT-N)=0.
\]
At a site of \(M\) with \(T\) finite, \(J,\beta\) are units, \(QT-N\) has a simple zero, and four times the residue is \(4+\operatorname{ord} H\), either \(e+2\) or \(2e+2\). Both are nonzero in this field. This proves \(F\ne0\).

The polynomial derivative terms in \(F\) have degree at most \(2d+3\rho-1\) by the cancellation above, and all logarithmic derivatives are \(O(1/x)\) at infinity. At a finite pole of \(\beta\) the factor \(J^2 A(T)\) vanishes since \(L_i=0\). All remaining finite poles are at most simple and lie in the support counted by \(s\), at zero, or among the zeros of \(\beta\). The fixed zeros therefore give
\[
             3d-\rho-\delta\le 2d+3\rho-1+s+1+4+\delta,
\]
which proves (4). Finally \(s\le U+E+R=2U-4-R\). Adding five copies of \(2U\ge d-4\rho-2\delta+R\) to the first inequality in (3) gives \(12U\ge7d-18-24\rho-14\delta\). In table order the integer floors are **156,587,343**, **156,587,344** and **156,587,346**.

## A restricted five-value test

In a chart with marks \(-1,0,1\), take
\[
 P=z^3-z,\qquad Q_4=z^4+v z^2+w,\qquad 10+8v+6w=0 .
\]
Assume \(Q_4\) squarefree and coprime to \(P\), for example \(v=0,\ w=-5/3\). Take infinity and the four roots of \(Q_4\). Use a degree-seven test with constant coefficients
\[
 D=P Q_4,\qquad A=-P'Q_4-P Q_4'/4,\qquad G=zA+D.
\]
At each mark \(a\), \(D'(a)+A(a)=0\) and \(D''(a)/2+A'(a)=-P''(a)Q_4(a)/2-P'(a)Q_4'(a)/4=0\) by the displayed linear constraint. The degree-eight homogeneous diagonal also vanishes at infinity. At every root of \(Q_4\) the identity \(D'+4A=-3P'Q_4\) cancels the index-two slope. Evaluation cannot vanish identically since on \(M\) this would require \(r\) to take one of the five values everywhere.

Count the \(9d\) fixed orders, the inside ramification and \(c-u\) as above, this time with no moving contact charge. The number of index-two sites over the four finite roots is at most \(d+6+R+u\), with outside counts now for the five values. It is at least \(2d-2-R-2E-(d-1)/2\) since each index at least three has weight at most twice its excess over two, and infinity has at most \((d-1)/2\) index-two sites. Thus
\[
                      3R+2E\ge (d-15)/2.
\]
If the indices over these five values never exceed two, at least **44,739,240** units of ramification lie outside. The restriction on the five values matters.

## Checks and limits

Run the [tangent interpolation probe](../../../scripts/probes/probe_half_branch_escape.py) and the [pole calculation](../../../scripts/probes/probe_half_branch_poles.py) with Python 3. They test the local expansions, pole and fixed-site calculations, special family and integer comparisons. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/HalfBranchEscape.lean) checks the coefficient and budget implications. The geometric interpolation, nonvanishing and divisor counts are written.

The first probe also gives five numerical fiber profiles of degree \(d\) with full ramification budget \(2d-2\). They pass the three-, four- and five-value counts and the unramified-site bound. They do not establish that a rational map with these profiles exists. In particular the present counting argument cannot rule out the general paired case.
