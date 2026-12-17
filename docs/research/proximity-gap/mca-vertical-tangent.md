# Vertical tangents of the separant at half rate

On every injective grid of size $n=2^{30}$ over a prime field of order
at least the BLS12-381 scalar prime, at $k=2^{29}$ and every positive
interleaving width, **731465906 agreements suffice for Grand MCA safety**
at tolerance $2^{-128}$. This gives **342275918 safe errors** and
first failure at least **342275919**, 45 above
[paired removal](mca-paired-removal.md). The exact threshold remains open.
This is an alternative calculation with an exact arithmetic replay.
The [balanced discriminant argument](mca-balanced-discriminant.md)
gives a stronger bound. The gains overlap.

Use [pooled degrees](mca-pooled-degrees.md) and the
[reciprocal determinant and graph costs](mca-infinity-determinant.md)
with $A=731465906$, $D=k-1$ and $\gamma=A-D$. Keep the ordinary rounds,
corners and twelve signed comparisons from pooled degrees, recalculating
all costs at this $A$. We replace the degree-seven order-two interpolation
by a signed minor. The key point is that the sites where the usual
separant estimate is tight require a vertical tangent or a vertical
component. Discriminants and resultants limit their total contribution.

## 1. A local constraint

Suppose the surviving factor $f$ has triple $(h,7,3)$, with
$7\le h\le631$, and some retained regular assignment. Write
$f=S U_3+R$ in primitive form, with $\delta=\Delta(f)\ge7D$.
The separant $S$ involves only $X,Z,Y=U_0$, and
$\Delta(S)\le\delta-D$. At a site $y$ put $T=X-y$, $u=Y-L_y(Z)$,
and use polynomial coefficients over $\mathbb F_p(Z)$. Let $g$ be the
chart order of $f$ and $\sigma$ the ordinary order of $S$ at $T=u=0$.
The latter also equals the chart order of $S$ since $u=TP+O(T^2)$
with $P$ free. In the chart of pooled degrees,
$\partial_C+T^{-1}\partial_E$ applied to $f$ gives $6S$, so
$g\le\sigma+1$. Also $g\le10$ by the primitive
[site order bound](mca-block-obstruction.md), $g\le d+w$.

Call a site exceptional when $g=\sigma+1$. Then **$T$ divides the
lowest homogeneous part of $S$**. To see this, in the translated
$f$ group the terms $T^b u^s U_1^i U_2^j U_3^\ell$ by the two integers
$t=s+i+j+\ell$ and $b-I$, where $I=i+2j+3\ell$. Different groups
cannot cancel. A chart monomial $T^a P^i B^j C^\ell E^r$ determines
the original $t$ by total degree in the four letters and determines
$b-I$ by $a-(i+2j+3\ell+4r)$, directly from the substitution.
The group containing $u^\sigma U_3$ must have $b=0$ and $I=3$.
Its only other possible terms are $u^{\sigma-1}U_1U_2$ and
$u^{\sigma-2}U_1^3$, omitting negative powers. Their initial orders
are respectively $\sigma-1$ and $\sigma-2$. Thus all coefficients
in this group vanish when $g>\sigma$, including that of
$u^\sigma U_3$. This proves the claim.

## 2. A budget for the exceptional sites

In the polynomial ring over the prime field write
$$
 S=V_0(X,Z)\prod_e H_e(X,Z,Y)^e,
$$
grouping the distinct irreducible factors of positive $Y$-degree by
their exact multiplicity $e$. Each $H_e$ is the squarefree product
for its group. Put $a_e=\deg_Y H_e$, $a=\sum e a_e\le6$, and
$u_e=\Delta(H_e)-Da_e\ge0$. Additivity gives
$$
 \deg_X V_0+\sum_e e u_e\le\delta-7D+(6-a)D.                 \tag{1}
$$
Over $\mathbb F_p(Z)$ the groups remain pairwise coprime and squarefree
in $Y$ over the fraction field in $X$ by primitivity and $p>6$.
No group has a vertical fiber on which it vanishes identically.

At each site let $v=\operatorname{ord}_y V_0$ and let $m_e$ be the
ordinary order of $H_e$ at $T=u=0$. Thus $0\le m_e\le a_e$ and
$\sigma=v+\sum e m_e$. Let $b_e$ be the indicator that $T$ divides
the initial homogeneous form of $H_e$. If $b_e=1$ then $0<m_e<a_e$,
since otherwise $H_e(y,Z,Y)$ would vanish identically or the initial
form would be a nonzero constant. At an exceptional site either
$v\ge1$ or at least one $b_e=1$.

Summing over **all** sites gives the following inequalities.
$$
\begin{aligned}
 \sum_y \big[m_e(m_e-1)+b_e-a_e(a_e-1)/2\big]
   &\le 2(a_e-1)u_e &&(a_e\ge2),\\
 \sum_y (m_e-819/1000)&\le u_e &&(a_e=1),\\
 \sum_y (m_e m_f-a_ea_f/2)&\le a_f u_e+a_e u_f &&(e\ne f).
\end{aligned}                                                   \tag{2}
$$
For the linear case fix one regular assignment. Its separant evaluates
to a nonzero polynomial, hence so does every group. On the $A$ marked
hits the evaluated polynomial $H_e$ has order at least $m_e$, since
all lower coefficients vanish identically in $Z$ before specialization.
On the other sites $m_e\le1$. Use $\Delta(H_e)=D+u_e$ and
$D+n-A<(819/1000)n$.

For the last line take the $Y$-resultant of $H_e,H_f$. Its degree
in $X$ is at most $Da_ea_f+a_fu_e+a_eu_f$ by the usual homogeneities
in the two coefficient lists and by the sum $a_ea_f$ of the $Y$-indices
in every determinant term. For the first line take the discriminant of
$H_e$ in $Y$, of $X$-degree at most
$Da_e(a_e-1)+2(a_e-1)u_e$. Indeed for degree $d$ its coefficient
degree is $2d-2$ and its total $Y$-index is $d(d-1)$, by the
resultant with the derivative divided by the leading coefficient.
Both polynomials are nonzero. Use $D<n/2$ after the following local
order calculation.

For two polynomials of degrees $d_1,d_2$ in $u$, with orders at least
$m_1,m_2$ at $T=u=0$ and $m_i\le d_i$, the Sylvester determinant has
order at least $m_1m_2$. Give column $j$ (coefficient of $u^j$)
weight $(m_1+m_2-1-j)_+$, and give the row for the first polynomial
shifted by $u^s$ weight $(m_2-1-s)_+$, interchanging subscripts for
the other polynomial. Each entry has order at least column weight
minus row weight, by the bound $(m_1-j+s)_+$ on the first rows and
its counterpart. The total difference equals $m_1m_2$.
If $m_1+m_2>0$ and both coefficients of $u^{m_i}$ vanish at $T=0$,
column $m_1+m_2-1$ gives a strict gain of one. In that column a
positive row weight gives strictness automatically, and a zero row
weight requires a coefficient of index at most $m_i$, all of which
vanish. Apply this directly to the cross-resultant.

For the discriminant at a site with $m_e>0$, make the leading
coefficient a unit there by a constant invertible fractional linear
change in $Y$, acting on the binary form of degree $a_e$. Choose the
new point at infinity away from the roots of the nonzero special
fiber. This is possible over $\mathbb F_p(Z)$, and keeps the marked
root finite. The discriminant changes by a nonzero constant, as follows
by writing it as the product of squared pairwise determinants of the
linear factors over a splitting field. The local coordinate change has
unit derivative and preserves $T$, so $m_e,b_e$ are unchanged.
Use the preceding calculation with orders $m_e,m_e-1$ for the
transformed form and its derivative. When $b_e=1$ both specified
coefficients vanish, giving the extra unit of order. The leading
coefficient is now a unit, proving the local lower bound for the
discriminant. This proves (2).

## 3. The signed minor

Use the same monomial counts $N,J$, smaller counts $N',J'$ and ranks
$R,R'$ as in [pooled degrees §3](mca-pooled-degrees.md).
Set $B_0=N-N'$, $m=20400$, $\iota=730$. For the actual maximum
$7+r$ of $t+x$, $0\le r\le3$, use
$$
 (H,V,W,L,U,F)=(10^9,27111,11709,1840,4929,F_r),\qquad
 (F_0,F_1,F_2,F_3)=(35200,35000,34250,33600).
$$
Subtract $(h,7,3,1,2,7+r)$ for the smaller space. Put $\epsilon=0$
at exceptional sites and $1$ elsewhere, with
$q=m+\iota(5-g-\epsilon)$. Since $g+\epsilon\le\sigma+1$, on every
regular assignment
$$
 \sum_{\rm marks}(g+\epsilon)\le\Delta(S)+A\le\delta+\gamma.
$$
Indeed specialization on marked hits preserves the lower bound
$\sigma$ for the order of $S$. Thus the signed determinant argument
applies to these cutoffs, with the local smaller rank still taken at
$q-g$ since the actual order of $f$ is $g$.

Define the normalized margin at the minimum weight $7D$ by
$$
 M(g,\epsilon)=
 \frac{B_0[(m+5\iota)A-\iota\gamma]+(N'-\iota B_0)7D
       -D(J-J')-n[R(q)-R'(q-g)]}{mB_0}.
$$
It suffices that
$$
 \sum_y M(g_y,\epsilon_y)+
 \frac{n(N'-\iota B_0)}{mB_0}(\delta-7D)>0 .                  \tag{3}
$$
This is the signed comparison after summing the individual site
rank differences before bounding them.

Let $P$ be the following local sum, with coefficients depending only
on the factorization degrees. Start with $v-(6-a)/2$. Add each
diagonal summand in (2) with multiplier $\lambda_e$ and each unordered
pair summand with multiplier $\mu_{ef}=\mu_{fe}$. The nonnegative
multipliers in the [verifier](../../../scripts/probes/probe_mca_vertical_tangent.py)
are tabulated in thousandths, keyed by the sorted list containing
$a_e$ copies of $e$. They satisfy
$$
 \max(1,2a_e-2)\lambda_e+\sum_{f\ne e}a_f\mu_{ef}\le e .
$$
Consequently $\sum_y P_y\le\delta-7D$ by (1) and (2).
Every $P_y$ is at least $-6$, even if all nonnegative local terms
are dropped. Indeed the negative constants for each diagonal are
bounded by $a_e\max(1,2a_e-2)$ and each pair constant by
$a_ea_f/2$, so their weighted sum is at most $a$.

Take $C=3300000$ for $r=3$ and $4000000$ otherwise, except that the
key $1112$ always uses $3000000$. The verifier checks
$$
 B_0>0,\quad n(N'-\iota B_0)\ge C m B_0,\qquad
 M(g,\epsilon)+C P>0.
$$
For ordinary sites it checks $M(g,1)>6C$ for $0\le g\le10$.
For exceptional sites it enumerates all partitions of all $a\le6$,
all $0\le m_e\le a_e$, and $v\ge0$ with $\sigma+1\le10$.
When $v>0$ it drops all the $b_e$ terms. When $v=0$ it retains just
one possible $b_e=1$, trying each $e$ with $0<m_e<a_e$.
All checks use only $h=7,631$, since after multiplication by $mB_0$
the inequalities are affine in $h$. The smaller scalar cap exceeds
the total jet cap throughout. Summation now gives (3), since
$\delta\ge7D$. This supplies a proper section for every regular
degree-seven survivor. After substitution its caps fit the original
signed index-three bound $(1001449000,50250,12000)$.

## 4. Degree six and the final budget

All six ordinary interpolation rounds have positive net dimension,
the smallest being $10620952174949$ at Replacement. The previous
twelve signed comparisons have normalized floors at least 29500.
For index three and degree at most six use the reciprocal order-two
columns with the following parameters and exact counts.
$$
\begin{aligned}
 (m,W,L,H,V)&=(1335000,610321,288319,169203000000,1818886),\\
 N&=23520985934534993823206750535,\\
 J&=24777256272436414318981778004694902,\\
 R&=9002367890497255268414302403894581,\\
 I&=9264518407341827839063009227032500,\\
 mAN-DJ-nR+2I&=38970818148781300709031246463534.
\end{aligned}
$$
For degree at most five use the rescaled price $C_*(630,4)$
of pooled degrees. The largest ordinary total, including this case,
the signed sections and the possible Last removal, is
$138051389696436483083135854877676139988$.

It remains to price a survivor $(h,6,3)$, $6\le h\le631$. Use
[the mixed graph comparison](mca-infinity-determinant.md) with the
other factors fitting $(1826-h,86,35)$. In particular the Replacement
and remaining Bridge bodies have first two coordinates $(1826-h,86)$
and respective indices $35,29$, with unchanged section caps.
The bodies for Early and Middle become $(1148,45,12)$ and $(625,19,5)$
by subtracting the minimum survivor triple. Here are the endpoint
vectors in units of $10^{30}$ rounded up after any exit fee.

| Charge | $h=6$ | $h=631$ |
|---|---|---|
| Replacement | $(1080,26722,162751)$ | $(1080,19307,118834)$ |
| Remaining Bridge | $(854,20163,151567)$ | $(854,14257,108920)$ |
| Exit | $(81,2039,15487)$ | same |
| Early with exit | $(354,9679,71314)$ | same |
| Middle with exit | $(323,14626,93562)$ | same |
| Order two | $(107,2576,8130)$ | same |

The affine argument in the cited comparison applies unchanged.
The first unrounded vector dominates the others coordinatewise, and
its height coefficient is constant. Charge it on $(1826-h,86,35)$,
add exit on $(h,6,3)$, the reserve $10^{30}$ and the regular payment
$$
 C_*(h,5)=\frac{(k+4)^3}{4}
 [22(H+hL)+5(h-5)(V+5L)+14(2h-6)W].
$$
The total before rounding is affine in $h$. Using the rounded rows
at the two endpoints gives respectively
$$
 154029176805172165487643659051625332048,\qquad
 152190735934347501821249186993105122048.
$$
Both are below the minimum budget $154095187621958656428822154526901524485$.

## Verification boundary

~~~sh
python3 -B scripts/probes/probe_mca_vertical_tangent.py
~~~

The verifier checks the interpolation counts, all separant price
certificates and the endpoint comparisons. The geometry, determinant
and interpolation arguments and their assembly into Grand MCA safety
are written proofs.

[The Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaVerticalTangent.lean)
checks the Sylvester permutation bound in §2, including the extra unit
in the indicated column, given the order inequalities on entries and
the condition that the selected columns form a permutation.

[The budget calculation](../../../ArkLib/Research/ProximityGap/Frontier/McaVerticalBudget.lean)
proves (3) after clearing denominators, given the local inequalities and
the bound on the sum of prices. It also checks the corrected order-two
surplus, both endpoint slacks and the interpolation between the endpoint
bounds under the stated affine comparison.
