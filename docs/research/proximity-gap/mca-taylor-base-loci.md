# Common Taylor base points for regular third-order MCA

For the three terminal comparisons in [#4782](https://github.com/SlopDotCash/proximityprize/issues/4782),
the proposed fees hold by the following written argument. At eighth rate
the old failing height 274 lies inside the new direct range. At sixteenth
rate the previous quadratic maximum falls by about 21 percent before
adding the prefix. This reprices earlier certificates. It gives no new
production error threshold.

## Statement

Use the [strict regular assignment](mca-third-quotient.md#rank-three-and-the-last-curve)
over $K=\mathbb F_p(X)$, with the same contact, characteristic, degree
and simple-site hypotheses. In particular retain each **full original
nonjoint support** in addition to the $A_{\rm hits}$ marks. Put
$M=n-A_{\rm hits}+1$, $L=k+2$, $b=k-a-1$, $q=\lceil(k-3)/3\rceil$.
Take $k\ge 5$, $3q\ge b$ and $(L-q)(h-1)\ge M$. The first inequality on
$q$ holds for powers of two. For other $k$ one can increase $q$ to
$\lceil b/3\rceil$ and retest the height condition.

Write $z=U_3$. Give monomials in $Z,U_0,U_1,U_2,z$ the three grades
total degree, jet degree and index (jet $U_i$ costs $i$). For a regular
irreducible factor $f$ of last degree $a=1$ or 2 take upper caps
$h>d\ge w+2$ with $6\le w\le 8$. Use
$$
 g=(h,d,w),\quad s=(h-1,d-1,w-3),\quad r=(h,d,w+1),
 \quad E=(h-1,d-1,w-2).
$$
In the linear case append the last exponent as fourth grade with caps
$1,0,2,1$ respectively. Define
$$
 216 P_5(H,V,W)=360(2HV-V^2)W^3-330HW^4+85W^5.
$$
Use its symmetric polarization $\Phi$ normalized on the diagonal,
replacing $P_5$ in the linear case by
$P_5(H,V,W)-P_5(H-l,V-l,W-3l)$ at last cap $l$. Take
$$
\begin{array}{c|c|c}
a&T&J\\\hline
1&\Phi(g,E,E,E,E)&\Phi(g,s,r,E,E)\\
2&\Phi(g,E,E,E,E)+\Phi(g,s,E,E,E)&\Phi(g,s,r,E,2E).
\end{array}
$$
A direct charge for the assigned labels is
$$
                  \left\lceil L^4T-b^4J/6\right\rceil .             \tag{1}
$$
This is one complete alternative to an earlier direct fee. The
subtraction in (1) cannot be applied to an independently reduced fee.

## Differentiate before deformation

Put $D=\partial_X+\sum_{j<3} U_{j+1}\partial_j$,
$S=f_z$, $R=Df$, $A=DS$, $B=R_z$, $C=f_{zz}$ and
$\mathcal V=SD-R\partial_z$. Along solutions the derivative is
$\mathcal V/S$. For ordinary jets $Y_{3+i}$ put $N_i=S^iY_{3+i}$.

Use a formal symbol for each word in $D,\partial_z$ on $f$.
With $j$ raising and $t$ last partial letters its caps are
$(h-t,d-t,w+j-3t)$, appending $1+j-t$ in the linear case.
A word with a negative cap in any inner suffix, or ending in
$\partial_z^{a+1}f$, is zero. These exclusions hold on actual
polynomials. Prepend letters and use the product rule, with $Dz=0$,
$\partial_z z=1$. No relation exchanging letters is needed.
This gives fixed finite expressions up to the required orders.
In particular the two terms in $\mathcal V$ increase caps by at most
$E$ separately, even in last exponent since $S$ omits $z$ and $R$
costs at most two there in the linear case.

For $a=1$,
$$
 \mathcal V S=SA,\qquad \mathcal V R=S\,DR-RB,\qquad
 N_0=z,\qquad N_{i+1}=\mathcal V N_i-iA N_i .
$$
Assign $S,R,A,B$ vanishing weights $3,2,1,1$. Any coefficient has
derivative in $(S,R)$, and the displayed identities show the two
heavier generators gain at least one unit. Thus every derivative
raises the filtration by at least one. Since $N_1=-R$, $N_i$ has
weight at least $i+1$ for $i\ge1$.

For $a=2$ put $u=R/S$, $t=Cu$, and
$$
 T_0=A-t,\qquad Q_0=B-t,\qquad
 F_0=DR-(A+B)u+Cu^2.
$$
Then $\mathcal V S=ST_0$, $\mathcal V u=F_0$, and
$$
 \mathcal V t=(DC)R+C\,DR-(A+B)t+t^2,\qquad
 N_{i+1}=\mathcal V N_i-iT_0N_i.
$$
The formula uses $C_z=0$. Each term fits $2E$ if $t$ costs $E$,
using $C$ of caps $(h-2,d-2,w-6)$ and $DR$ of caps $(h,d,w+2)$.
Use weight $3,2,1,1$ on $S,F_0,T_0,Q_0$. In the algebra with $R=Su$
the derivative of any original word is a multiple of $S$. Thus
$\mathcal V T_0,\mathcal V Q_0\in(S,F_0)$ and
$\mathcal V F_0\equiv-(T_0+Q_0)F_0\pmod S$.
The same filtration proof applies, now with $N_1=-Su$.

Both presentations give caps of $z$ plus $iE$ for $N_i$.
The equalities of the two quadratic presentations are polynomial
identities after clearing $S$. Only now may the retained word symbols
be replaced by independent polynomials of their stated caps, including
the symbols for $f$ and its derivatives. We use this freedom solely
for an upper bound on a dimension.

## Keep scalar degree on the original graph

Use as homogeneous coordinates the four $N_i$ for $k-3\le i\le k$,
together with $S^q$ times $1,Z,U_0,U_1,U_2,z$ and $Z^j$ through $M$.
All fit level $L$ (caps $LE$), since the coordinate caps fit $2E$,
$s\le E$ and $(L-q)(h-1)\ge M$. Every coordinate has weight at least
$b$ by the two numerator estimates and $3q\ge b$.

On $S\ne0$ the ratios recover all original slots, giving an
isomorphism onto the locally closed image. The terminal ratios are
$S^{i-q}Y_{3+i}$. At a common zero the factors are units and the
differentials retain the fixed-scalar rank. Thus through the selected
points the first three hyperplanes cut a smooth curve locally. Charge
proper cuts by degree, discarding components away from the selected
open. If the fourth hyperplane contains a remaining curve, the
[ordinary persistence proof](mca-third-quotient.md#rank-three-and-the-last-curve)
on the original chart gives one affine family. When it explains $c$
sites jointly, different bad labels require disjoint sets of at least
$\max(1,A_{\rm hits}-c)$ extra sites among the other $n-c$ sites.
This is where the full supports are used. The resulting bound is $M$.
For varying $Z$ the homogeneous coordinates include $M+1$ sections
linearly independent on the curve, since division by $S^q$ gives
$1,Z,\ldots,Z^M$. A degree-$e$ integral projective curve has at most
$e+1$ independent hyperplane sections, so its degree pays for all
these labels. A constant scalar costs one. No rank or persistence
assertion is used on a deformation.

## A common projective closure and the base count

Pass to an algebraic closure for dimension calculations. Substitute
each of the five slots by the $m$th power of a new slot, for $m=2$
in the linear and $m=6$ in the quadratic case. Scale all caps by $m$,
including the last cap when present and the cost of $t$ otherwise.
Deform the word symbols independently as above within the scaled
caps. We count the common zeros of
$$
\begin{array}{ll}
 f,S,R,A,B & (a=1),\\
 f,S,R,B-A,C\,DR-A^2 & (a=2).
\end{array}                                                     \tag{2}
$$

Here are details justifying the compactification and count. In the
chamber $H\ge V\ge W\ge 3l\ge0$ the three positive-index exponents
$(i,j,e)$ range over the nonnegative region
$i+2j+3e\le W$, $e\le l$. The last bound is omitted for $a=2$.
The exponent of $U_0$ fills the interval up to $V-i-j-e$ and that
of $Z$ fills the rest of $H$. Vertices of the first region are given
by $e=0,l$ and the origin or an axis intercept of the remaining
triangle, using $l=W/3$ in the uncapped case. For the other intervals
take successive endpoints. All vertices are integral after the
indicated scaling. The regions add under Minkowski sum within the
chamber, since these vertex formulas add and the inequalities give
the reverse inclusion. The normalized volume is the stated polynomial
by integrating the two intervals and the triangle, subtracting the
translated tail for the last cap. All systems in (2), including those
for $C,DR$ separately, satisfy the chamber bounds.

Take the projective closure of the common monomial map on the torus,
with one factor for every scaled body used in (2), including $2E$
and both summands $C,DR$ in the quadratic case. Each system has no
base point by projection. Products of sections for the two summands
evaluate as sections for their sum, up to a common nonzero scalar
on each fibre. Indeed each vertex of the sum is a sum of integral
vertices. At least one vertex coordinate is nonzero everywhere, since
a power of every monomial coordinate equals a product of vertex
coordinates. Hence the sum coordinates indexed by products give
a morphism which equals the Segre product on the dense torus, thus
everywhere. This applies also to $E+E$. In particular the last
quadratic equation is a section of the asserted degree even at the
boundary.

The mixed intersection numbers are the normalized polarizations.
For clarity, take any positive integral tensor powers of the systems
and the Segre–Veronese embedding. Its exponent set contains zero and
the unit vectors by the $f$ system. Its degree is $5!$ times the
volume of the convex hull. To see this, the degree-$d'$ Hilbert
function counts sums of $d'$ exponents. In the cone generated by
the exponents lifted to height one, all lattice points after a fixed
translation lie in the generated semigroup. Indeed rounding down a
nonnegative real representation leaves only finitely many lattice
remainders. Each is a difference of two semigroup elements since
the group is the full lattice. Sum their negative parts to obtain
one translation. The upper and translated lower counts thus have
the same leading volume. Polarize in the tensor powers using
Minkowski additivity and multilinearity of Cartier divisor
intersection. This proves the degree claim including for systems
of lower dimension.

The closure has dimension five, and the complement of the torus
has dimension at most four. At each point the independent word
systems can prescribe values separately. In the quadratic case
$C=0$ forces $A=B=0$, giving six independent conditions including
$f,S,R$, hence no such point generically. With $C\ne0$ use $DR$
for the last equation, giving five independent conditions as in
the linear case. Incidence dimension therefore rules out all boundary
zeros and leaves only isolated zeros. On the torus the scaled systems
for $f,S,R,B,DR$ in the quadratic case contain the constant and all
five linear monomials, giving arbitrary first derivatives conditional
on the values. In the linear case $S$ omits the last slot but can
still prescribe a nonzero gradient in the first four, and the other
four systems have arbitrary gradients. In both cases rank loss imposes
an additional condition. Thus all intersections are transverse, so
(2) has exactly $m^5J$ simple points.

## Restriction, weighted jets and specialization

On the generic covered hypersurface in the linear case, (2) gives
regular parameters $S,R,A,B$ at each point. In the quadratic case use
the graph of $t$, with equation $St=CR$, localized at $C\ne0$.
Over a point of (2) take $u=A/C$. The functions
$S,F_0 C,T_0,Q_0$ form regular parameters. Indeed adjoining their
zeros to $f=R-Su=0$ and eliminating $u$ by $T_0=0$ gives precisely
the transverse system (2) since
$$
 CF_0=C\,DR-(A+B)t+t^2.
$$
Hence the graph is smooth of dimension four there. In both cases
$S$ is a parameter, so the points are in the closure of the regular
open. The four parameter functions in each case are global sections
of levels at most their weights. This uses $s\le3E$, $r\le2E$ and
the displayed formula for $CF_0$. Multiplying by the local unit $C$
does not change the weighted ideals.

For integer $v\to\infty$ retain local monomials of weight below
$vb$ at every base point. By regularity the local quotient length
is $(vb)^4/(6\cdot4!)+O(v^3)$ from weights $3,2,1,1$. The filtered
space through level $vL+O(1)$ surjects onto all these quotients at
once. Use the same four functions for each parameter monomial and
multiply by fixed polynomials equal to one at one point and zero
at all the others. These exist since the projected points are distinct.
In increasing weight the evaluation matrix is triangular with identity
on each diagonal block, and the separators cost bounded level.
Products of $v$ graph coordinates vanish in the quotients by the
filtration estimates, including after multiplication by a residue
monomial of the power cover.

For the ambient dimension write $M_0(P)$ for the count at caps $mP$
in the five covered variables. On the chamber it is polynomial in
the integral caps with leading part $m^5 P_5(P)/5!$, using the
translated volume for the linear case. Indeed sum first over the
two slack intervals, then over $i$ and $j$ in the triangle. The
floor for $j$ only uses the parity of $W-3e$ in scaled coordinates.
Separate even and odd $e$. The last endpoint is even, either $2l$
or $6W/3$, so polynomial summation gives the assertion. The first
or second backward differences below stay in this chamber for all
large levels since $E$ is interior.

The generic $f$ attains all its scaled caps and is coprime to $S$.
Degree additivity therefore gives dimension
$H(P)=M_0(P)-M_0(P-g)$ modulo $f$. At level $l'$ the linear case
uses $H(l'E)$. For the quadratic case use the
[graph layer subtraction](mca-separant.md#counting-the-chart)
$$
 H(l'E)+\sum_{i=0}^{l'-1}\big(H(iE)-H(iE-s)\big),
$$
taking negative caps as empty. In fact, before imposing the graph
one has powers $t^j$ with coefficients of caps $m(l'-j)E$. Subtract
the relations $t^{j-1}(St-CR)$ times coefficients at caps
$m((l'-j)E-s)$ for $j\ge1$. These fit since $CR$ costs $s+E$.
Their leading coefficients are independent across layers by
injectivity of multiplication by $S$ modulo $f$. In both cases
the resulting upper bound has leading part
$m^5T(l')^4/4!$ by the differences of the volume polynomial and
$\sum_{i<l'}i^3=(l')^4/4+O((l')^3)$.

Finally compare the rank of all products of $v$ homogeneous graph
coordinates times each of the $m^5$ residue monomials, exponents
from zero to $m-1$. They fit level $vL+O(1)$ on the cover. Clear
the remaining powers of $S$ simultaneously and take a common ordinary
degree cutoff $D'$ containing the resulting columns. Add all
multiples of $f$ by monomials through degree $D'-mh$. These extra
columns have constant rank by injectivity. In the generic problem
they compute the entire kernel modulo $f$ within the cutoff since
$\deg f=mh$ and $S$ is a nonzerodivisor there. Thus the product
rank modulo these columns cannot increase under specialization.
Extra multiples or localization in the actual problem can only
decrease rank further. On the actual cover the residue basis is
free even after quotienting by $f$ and inverting $S$, so its product
rank is exactly $m^5$ times the original homogeneous Hilbert function.
This argument uses only coefficient matrices after differentiation.
Subtracting the simultaneous jets once and comparing coefficients
of $v^4/4!$ bounds the degree of the original image by
$m^5(TL^4-Jb^4/6)/m^5$. This proves (1).

## Exact comparisons

Run the [probe](../../../scripts/probes/probe_mca_taylor_base.py)
once per profile, in a fresh process.

```sh
python3 -B scripts/probes/probe_mca_taylor_base.py eighth
python3 -B scripts/probes/probe_mca_taylor_base.py graded
python3 -B scripts/probes/probe_mca_taylor_base.py scaled
```

Polarization by subset sums agrees with 15 independent fifth
differences of integer lattice counts at the two cover scales.
For fixed $d,w,a$ both mixed forms are affine in height since the
volume has degree one in $H$. The probe uses this to reprice each
eligible shape, separately checking the extrapolation at height 1350.

| $(h,d,w,a)$ | $T$ | $J$ | Direct fee |
|---|---:|---:|---:|
| (274,9,6,1) | 3573025/8 | 4386521/8 | 115282718335872448338277821101482534223 |
| (458,20,7,2) | 524715875/72 | 250680410/27 | 116427353016181800195975831607471290029 |
| (456,20,7,2) | 522365035/72 | 249557324/27 | 115905731404308491931513742811125910829 |

At [eighth rate](pp26-eighth.md), $k=2^{27}$ and
$A_{\rm hits}=322199888$. For $(d,w,a)=(9,6,1)$ the last direct
height advances from 273 to **342**. At 343 the complete direct
bill is 154373700612920619423244484894881327055, over budget.
The next signed minimum is E1 at height 343, interval cap loss two,
$\delta=9(k-1)$ and contact five. Its normalized margin has floor
193. Reducing marks by one in this single comparison still leaves
numerator 402013052801924485356000412109716526. This is a local
test only. Recomputing the signed endpoints gives 12,384 comparisons,
58,239 direct shapes and 59,251 signed or uniform shapes out of
117,490. The pair, exceptional, uniform, box and removal charges
retain their original proofs.

At [graded](sixteenth-contact-windows.md) and
[scaled](sixteenth-scaled-windows.md) sixteenth rate, $k=2^{26}$
and $A_{\rm hits}$ is 213630000 or 213600000 respectively. The
original windows are fixed. Each replay checks 801,151 shapes,
including respectively 253,552 and 253,479 direct ones. The 129
and 144 signed intervals require 3,062 and 3,204 height/contact
checks. Both reject the control at $h=d=13$, agreement 213700000,
where checking only contacts zero through seven falsely passes and
contact eight fails. The old direct fees at heights 458 and 456
were 146744497203167364164230306631900882422 and
146087047927280367093104016598355535704. Including the prefixes,
the new bills at those shapes are 123655654470204080251251595722981411180
and 123587955213245591066631320846158960058.

| Profile | Largest complete bill at $(h,d,w,a)$ | Bill | Spare |
|---|---|---:|---:|
| Eighth | (539,9,5,1) | 154078578464249894239121823796190074505 | 16609157708762189700330730711449980 |
| Graded | (545,17,9,1) | 153338108227978174856910907680231467126 | 757079393980481571911246846670057359 |
| Scaled | (539,17,9,1) | 151987453741406831630019209690343382261 | 2107733880551824798802944836558142224 |

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaTaylorBaseCharge.lean)
proves the filtration shift and numerator induction given the displayed
derivative rules, the scalar multiplier inequality and the three fees
given $T,J$. The generic base count, Hilbert and persistence arguments
are written. The finite comparisons are exact Python arithmetic.
