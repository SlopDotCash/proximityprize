# Combining two slope equations at half rate

For the second prime \(p=2^{30}(2^{129}+13)+1\), length \(n=2^{30}\),
dimension \(n/2\), tolerance \(2^{-128}\), any injective domain and
every positive width, first MCA failure is at least **314,000,001**.
This raises the [half-rate allocation](mca-half-layers.md) by
13,000 and the [uncovered-site bound](mca-uncovered.md) by 30,971.
The proof uses the same written surface geometry, with one new
intersection estimate. The exact threshold remains open.

The low-order slope equation is relatively expensive in the scalar
variable. A second slope equation reduces the scalar cost. On any
active surface of sufficiently large value degree both equations either
price the sections by resultants or share a slope factor already in the
ambient polynomial ring. Removing the cofactor can lose contact at grid
sites. A weighted resultant bounds that loss against the value and
coordinate degrees removed at the same time.

## Slope equations

In the notation of the [tangent graph argument](mca-tangent-rank.md),
take \(e=314000000,\ t=n-e,\ d=n/2-1\). As in that argument use the
coordinate chart adapted to the retained sections. Write \(s_1\) for
the slope variable and \(S_1=-G_X/G_Y\) for its rational value on an
active irreducible surface \(G\) of plane degree \(m\), value degree
\(b\), weight \(W\), and ordinary orders \(i_x\) at the received lines.
Plane degree on a slope polynomial counts total degree in \(Z,Y,s_1\).
The corresponding value degree counts \(Y,s_1\) together.

Use the following slope polynomials, with order \(l\), slope cap \(q\),
value cap \(a\) and plane cap \(y\).

| \(l\) | \(q\) | \(a\) | \(y\) | Rows per site | Surplus |
|---:|---:|---:|---:|---:|---:|
| 11 | 2 | 15 | 323 | 54,386 | 596,477,787 |
| 10 | 2 | 14 | 980 | 136,814 | 63,981,421 |
| 17 | 5 | 24 | 96 | 64,445 | 3,876,479,055 |

The [order-two slope construction](mca-tangent-rank.md#3-a-smaller-slope-equation)
in the slope variable works unchanged with cap \(q\). For clarity,
use weight below \(lt\) for weights \((1,0,d,d-1)\) on \(X,Z,Y,s_1\),
where \(\lfloor(lt-1)/d\rfloor=\lfloor(lt+q-1)/d\rfloor=a\).
The column count is
\[
 \sum_{w=0}^a\sum_{i=0}^{\min(w,q)}(y+1-w)(lt-dw+i).
\]
At \(x\) substitute \(X=x+T,Y=L_x(Z)+TU,s_1=U+TC'\) and vanish
modulo \(T^l\). In translated coordinates group
\(T^j(Y-L_x)^h s_1^i\) by \(k=j+h,\ w=h+i\).
After substitution only the coefficients with indices
\(0\le c<l-k\) of \(T^{k+c}U^{w-c}(C')^c\) matter, with at most
\(\min(w,q)+1-(w-k)_+\) choices of \(i\).
Thus the row cost per site is at most
\[
 \sum_{k=0}^{l-1}\sum_{w=0}^{k+q}
 (y+1-w)\min(l-k,\min(w,q)+1-(w-k)_+).
\]
The section identity follows as before, with \(U\) the section
difference quotient at a hit and \(C'\) its derivative in \(T\).
If the actual slope degree is \(k\), the ordinary order of every
coefficient of this equation at a site is at least \(l-k\), by
substituting \(C'=(s_1-U)/T\).

For \(b\le118\) keep just the order-11 argument with its original
charges, including the small-degree rule for \(b\le15\).
For \(b>118\) take the last two equations. If either substitution
of \(S_1\), after clearing by \(G_Y^q\), is proper on \(G\),
the resultant costs at most
\[
                  b(y+qm)+m(a+qb)
\]
as in the original proof, also for singular assigned sections.
The prices below cover this directly.

## The common factor

Suppose both vanish on \(G\). Work in the polynomial ring
\(\kappa[X,Z,Y,s_1]\) over the algebraic closure. In each equation
choose an irreducible factor vanishing at \(S_1\) over the function
field of \(G\). Its slope degree is positive, since a nonzero
coefficient of value degree \(<b\) remains nonzero modulo \(G\).
If the two factors are nonassociate, their slope resultant is nonzero
by primitivity. It vanishes modulo \(G\), yet its \(Y\)-degree is at
most \(2\cdot24+5\cdot14=118<b\), a contradiction.
Denote the common factor by \(K_0\). Its plane degree is at most 96.

Write the order-10 polynomial as \(J=K_0 M\), with actual slope
degrees \(k,h,u\) respectively, so \(k=h+u\) and \(1\le h\le k\le2\).
Use weight \(1,0,d,d\) temporarily, and set
\[
 \beta=\deg_{Y,s_1} M-u,\qquad
 \omega=\operatorname{wt}(M)-ud,\qquad
 Q=10-k .
\]
Here \(0\le\beta\le14,\ 0\le\omega\le10t+1\).
Let \(m_x\) be the lesser of \(Q\) and the minimum ordinary order
of the coefficients of \(M\) at the site. This minimum order adds
on products by the initial form rule with \(s_1\) a free variable.
Thus all coefficients of \(K_0\) have order at least \(Q-m_x\).

The top slope coefficient \(M_u\) of \(M\) has weight at most
\(\omega\), value degree at most \(\beta\) and site orders at least
\(m_x\). Consequently
\[
                 \sum_x i_x m_x\le b\omega+\beta(W-bd).       \tag{1}
\]
Indeed over \(\kappa(Z)\) take the resultant of \(G,M_u\) in \(Y\).
The two are coprime since \(G\) is primitive and irreducible with
larger value degree. Put \(v=\deg_Y M_u\). Each determinant product
uses \(v\) coefficients of \(G\) and \(b\) of \(M_u\) with total
value index \(bv\), so has coordinate degree at most
\(vW+b\omega-dbv\). At \(x\) translate \(Y\) by the received
value \(L_x(Z)\), which leaves the resultant unchanged. In the
Sylvester matrix use rows \(Y^jG\) for \(0\le j<v\) and
\(Y^jM_u\) for \(0\le j<b\), columns indexed from zero by value degree.
The entries in column \(s\) have order at least
\((i_x+j-s)_+\) or \((m_x+j-s)_+\). For any determinant term,
use only columns \(0,\ldots,i_x+m_x-1\) when \(m_x\le v\).
The least possible sum of the corresponding row indices offset by
\(i_x\) or \(m_x\) is obtained by taking the first \(m_x\) rows of
the first block and the first \(i_x\) rows of the second. Subtract
the column indices to get \(i_xm_x\). If \(m_x>v\), extract
\((X-x)^{m_x-v}\) from \(M_u\), contributing \(b(m_x-v)\), then
use the same argument with order \(v\). Since \(i_x\le b\) this
suffices, including \(v=0\). Summation proves (1).

## Effect on the graph intersection

Use the [signed slope graph](mca-uncovered.md#keeping-the-coordinate-degree-of-a-horizontal-curve)
and its notation \(A_*,D,M_0,\lambda_x,H,F,E_\infty,E_x\).
Put
\[
 c=14+1-k,\qquad Y_*=97+1-k,\qquad T_*=10t-1+k-(k-1)d,
 \qquad N=Y_*H+T_*F-(Y_*-c)E_\infty-Q\sum E_x,
\]
and
\[
                   \Delta=\omega F+\beta E_\infty-\sum m_x E_x.
\]
We claim \(N-\Delta-A_*\) effective. In fact the coefficient of
\(s_1^i\) in \(K_0\) has respective plane, value and weight caps
\[
 Y_*+h-1-i,\qquad c-\beta+h-1-i,\qquad
 T_*-\omega+(h-1-i)d .
\]
The first follows from \(96-i\le97-u-i\), since \(u\le1\).
The second and third follow by subtracting the degrees of \(M\)
from 14 and \(10t-1+k\). Together with the site orders, these are
exactly sections of \(N-\Delta+(h-1-i)D\). On the graph use the
coordinates \(U_*,V_*\) of classes \(A_*,A_*-D\), without common
zeros. The identity obtained by homogenizing \(K_0\) at
\([U_*:V_*]\) shows that its top coefficient divided by \(V_*\)
is regular wherever \(V_*=0\), by division by \(U_*^h\).
This gives the required nonzero section.

Keep the nef divisor \(M_0-D\) and all the charges of
[the single-divisor inequality](mca-uncovered.md#finite-poles-and-lost-hits).
The only change is that the upper estimate \((M_0-D)N\) is replaced
by \((M_0-D)(N-\Delta)\). The
[intersection table](mca-tangent-rank.md#4-intersecting-the-slope-and-gradient)
on the strict surface gives
\[
\begin{aligned}
 (M_0-D)\Delta={}&2m\big[\beta(W-bd)+b\omega\big]
     -2b\beta(W-bd)-b^2\omega-m\omega\\
 &-m\sum_x m_x(i_x+\lambda_x)
     +\sum_x m_x i_x(\lambda_x+1).
\end{aligned}
\]
Since \(0\le\lambda_x\le i_x\), inequality (1) pays for the entire
negative sum. Thus for any \(W\le w\) the extra cost is at most
\[
                 (m+b^2)(10t+1)+28b(w-bd).
\]
This explains why the low order can be used together with a small
plane cap. Neither equation by itself supplies both.

## Integer replay

Use the [half-rate allocation](mca-half-layers.md) with \(K=110000\),
\(C=759738969\), primary and companion orders 269 and 444, and
successive drop-one orders 257,248,239,233,230,229,228,227,226,225.
Use the integer majorant for \(b>118\) with parameters
\((l,a,y)=(10,14,97)\) and the extra cost above.
For \(j=4\) take breakpoints at 90,75,70,68,66,65,64,62,60,57,53,45,30
percent, for \(5\le j\le8\) at 93,80,65,43 percent. Use miss
thresholds at 10,15 and each integer percentage from 18 to 28.
Take the value-price bases 590,000 for zero heads, 210,000 for one,
120,000 for four and 160,000 otherwise. The verifier checks
\(\alpha\ge10v+24\) and the value price at least 980.

The [verifier](../../../scripts/probes/probe_mca_half_layers.py)
finds unconditioned companion caps 96,793 and 628. It checks
322 feasible head counts, 351 bands, 319 auxiliary boards,
971,532 plane ranges, 258,064 determinant comparisons and 3,756,108
transverse comparisons. The peak at 109 heads is **2,147,483,580**,
68 below \(2n\). Projection and monotonicity give the stated floor.

## A smaller degree cutoff

For slope degrees \(u\le2\) and \(v\le5\), the value degrees of the
coefficients of index \(i\) are at most \(14-i\) and \(24-i\),
respectively. Every nonzero determinant term uses total slope index
\(uv\). Consequently
\[
 \deg_Y\operatorname{Res}_{s_1}\le14v+24u-uv\le108.
\]
This also proves the common-factor implication for \(108<b\le118\).
The allocation above retains 118 as its switch. Rerunning the calculation
with 108 leaves the same maximum and the same first-failure floor.

[MixedSlopeBudget](../../../ArkLib/Research/ProximityGap/Frontier/MixedSlopeBudget.lean)
proves the degree bound and vanishing of the resultant under divisibility,
and the inequality controlling the cost of the discarded cofactor given
(1). It takes the geometric intersection formula as input.
