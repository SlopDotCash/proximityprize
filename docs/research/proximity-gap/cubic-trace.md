# A trace bound for cubic jet factors

The field trace gives a four-dimensional incidence chart when a Taylor
coefficient vanishes generically. There are two ways to handle zeros
of the leading coefficient. Keeping all Taylor coordinates costs one
extra unit in the total-degree cap. Clearing each prefix on a smaller
open set gives a lower cap and a separate charge for the omitted points.

## 1. The two bounds

Use the grid and packing hypotheses of
[coupled incidence](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Let $K=F(X)$ with $X$ a transcendental Taylor centre, $6\le k<A\le n$,
and $U=kn/A$. Let $y=(Y_0,Y_1,Y_2,Y_3)$ and $z=Y_4$. Consider
$$
 H=\sum_{i=0}^q B_i(y)z^i\in K[y,z],\qquad B=B_q\ne0,\qquad S=H_z.
$$
Assume $H$ irreducible of total jet degree $d$, weight $w$ for weights
$0,1,2,3,4$, and last degree $q\ge2$. Assume characteristic
$p>k(2d+5)$. Put
$$
 a=d-q,\qquad b=w-4q,\qquad E=\max(1,a),\qquad G=b+1.
$$
Both $a$ and $b$ are nonnegative. Let $T=T(d,w)$ be the multiplier
in [coupled incidence (25)](coupled-incidence.md#5-the-charts-used-for-final-factors)
and $V_3$ its four-variable volume. The count concerns polynomials of
degree below $k$ with at least $A$ hits whose Hasse jets solve $H=0$
identically and satisfy $S\ne0$ in $F(X)$.

**Theorem.** For $q=3$ a valid upper bound is
$$
 U^4\min\left\{T,\ \max\left\{\frac An T,\
            3V_3(d-2,w-11)+\frac{T}{U}\right\}\right\}.     \tag{1}
$$
More generally the proof gives the following bound for every $q\ge2$,
including $q=3$.
$$
 U^4\min\left\{T,\ \max\left\{\frac An T,\
  \min\left(qV_3(a+1,G),\ qV_3(E,G)+\frac{T}{U}\right)\right\}\right\}. \tag{2}
$$
In particular the second entry of the inner minimum recovers the
[quadratic estimate](quadratic-discriminant.md#1-statement) at $q=2$.
Equation (1) conservatively adds $T/U$ to the full-graph entry of (2).
For a reducible squarefree product, sum the individual bounds for its
irreducible factors. A maximum over unknown splits must include all
feasible splits.

## 2. The regular graph and generic vanishing

Put $R=K[y]$, $M=\operatorname{Frac}(R)$ and
$\mathcal L=\operatorname{Frac}(R[z]/(H))$. Gauss's lemma and $q<p$
give a separable extension of $M$ of degree $q$. Write
$$
 D_0=\partial_X+Y_1\partial_0+2Y_2\partial_1+3Y_3\partial_2,
 \qquad D=D_0+4z\partial_3,
$$
where $\partial_i$ differentiates in $Y_i$. The derivations on $M$
extend uniquely to $\mathcal L$. Define $c_j=D^jY_0/j!$ for $0\le j\le k$.
The first five coordinates are $y,z$. Implicit differentiation gives
$Dz=-(D_0H+4z\partial_3H)/S$, computing the numerator with $z$ fixed.
Thus all the $c_j$ are regular after inverting $S$ and specialize to
the actual Taylor coefficients at every regular solution.

The [retained fifth-coefficient chart](quadratic-discriminant.md#3-the-regular-chart-and-the-cost-of-a-proper-cut)
works for this arbitrary $q$. Indeed $H^{[1]}$ is linear in $c_5$
with coefficient $5S$ and the equations $H,H^{[1]}$ have actual
tridegrees $(d,w,0),(d,w+1,1)$. The jet-raising derivation introduces
a new slot from the highest occurring slot of a highest-weight part,
also when restricted to total degree $d$. This proves the degree
assertions since $d<p$. Coprimality follows from $H\nmid S$.
For the recurrence at offset $h\ge2$, once the term in $c_{4+h}$
has been removed, each positive excess of a slot over four is below
$h$ and their sum is at most $h$. This gives the same denominator
$S^{h-1}$ and numerator caps
$(1+(h-1)(d-1),4+h+(h-1)(w-4),h)$ as in that chart. These arguments
use no restriction on the number of occurrences of $z$.

Consequently the regular count is at most $T U^4$. If $c_k\ne0$ in
$\mathcal L$, its numerator cuts the graph properly in level at most
$k$ and every polynomial solution lies on this cut. This gives
$kT U^3=(A/n)T U^4$. Also $B=0$ cuts the graph properly in level
at most one since $H\nmid B$ and $B$ has caps $(a,b,0)$. It costs
at most $T U^3$. Both properness assertions persist after scalar
extension by flatness applied to multiplication on the localized domain.

For the rest of the proof assume
$$
            c_k=0\text{ in }\mathcal L,\qquad D^{k-4}z=0.   \tag{3}
$$
The second equality follows from $c_k=(4!/k!)D^{k-4}z$.

## 3. Differentiation at a discrete valuation

Let $O$ be a discrete valuation ring of $M$ with uniformizer $\pi$.
Localize its integral closure in $\mathcal L$ at a maximal ideal to
obtain a discrete valuation ring $W$ with uniformizer $t$, valuation
$v(t)=1$ and $v(\pi)=e$. Set $v(0)=+\infty$.

Here the integral closure is finite over $O$. Scale an $M$-basis to
be integral and take its dual lattice under the nondegenerate trace
pairing. The dual contains the integral closure because traces of
integral elements belong to the integrally closed ring $O$. Finiteness
follows by Noetherianity. The closure is torsion free and hence free
of rank $q$ over $O$. Its localizations at maximal ideals are
one-dimensional Noetherian normal local domains, hence discrete
valuation rings. Reducing modulo $\pi$ gives $\sum e f=q$ over the
places, with $f$ the residue degree. In particular $e\le q<p$ and
each residue extension is separable.

For a derivation $\delta$ of $\mathcal L$ satisfying $\delta O\subseteq W$
put $\lambda=\max(0,e-v(\delta\pi))$. Then for $u\ne0$,
$$
                    v(\delta u)\ge v(u)-\lambda,            \tag{4}
$$
with equality if $\lambda>0$ and $p\nmid v(u)$.

To prove this, discard the immediate case $\delta=0$. Values of
$v(\delta u)$ for $u\in W$ are bounded below by finite generation
before localization and the quotient rule on unit denominators.
Let the minimum be $m$. For each $u\in W$, lift the separable minimal
polynomial of its residue to $P\in O[T]$ and write $P(u)=t b'$ with
$b'\in W$. Differentiate. Since $P'(u)$ is a unit and the coefficient
derivatives are integral, taking minima gives
$$
 m\ge\min(0,v(\delta t),1+m),\qquad m\ge\min(0,v(\delta t)).
$$
If $v(\delta t)\le0$, differentiation of $\pi=t^e u_0$ for a unit
$u_0$ gives $v(\delta\pi)=e-1+v(\delta t)$. The derivative of the power
strictly dominates the unit derivative and $p\nmid e$. Thus
$\lambda=1-v(\delta t)$. If $v(\delta t)>0$, both terms have valuation
at least $e$ and $\lambda=0$. Writing $u=t^{v(u)}$ times a unit and
differentiating now proves (4), including the equality assertion for
negative valuations.

## 4. Integrality at finite divisors

First $B$ omits $Y_3$. Otherwise choose an irreducible $J\mid B$
depending on $Y_3$ and take $O=R_{(J)}$. Then $\partial_3 J$ is a unit
there by degree and $d<p$. Some place above $J$ has a pole of $z$ of
order $h$ with $1\le h\le\operatorname{ord}_J B$. Indeed choose
$\beta\in K$ with $H(y,\beta)$ a unit at $J$, using primitivity and
infinitude of $K$. The element $(z-\beta)^{-1}$ is integral over $O$
by the reversed translated equation and has norm $\pm B/H(y,\beta)$.
The valuation of the norm is the sum of the valuations upstairs
weighted by residue degrees. This follows by computing the length of
the integral closure modulo the element, first by the determinant of
multiplication and then by localization. Choose a positive summand.

At this place (4) shows that $D_0$ increases pole order by at most $e$,
while $\partial_3$ increases it by exactly $e$ for pole orders strictly
between zero and $p$. Thus $4z\partial_3$ strictly dominates in $D$,
and $D^jz$ has pole order $h+j(h+e)$ through $j=k-4$.
Here $h+e\le a+q=d$, so all required orders are below $p$.
This contradicts (3).

Put $x=Bz$ and $\mathcal A=BD$. The monic equation
$$
 x^q+\sum_{i<q} B_i B^{q-1-i}x^i=0                         \tag{5}
$$
gives integrality of $x$ over $R$. As $DB=D_0B$, we have
$$
 N_j=B^j c_j,\qquad
 (j+1)N_{j+1}=\mathcal A N_j-j(D_0B)N_j.                   \tag{6}
$$
At any $J\mid B$, every factor of $B$ omits $Y_3$ by additivity of
degree. Hence $\mathcal A J=BD_0J$ is divisible by $J$.
Also $\mathcal A O\subset W$ since $\mathcal A=BD_0+4x\partial_3$.
Equation (4) has $\lambda=0$, so (6) starting from $N_0=Y_0$ gives
integrality at every such place.

At $J\nmid B$, $z$ is integral and $DO\subset W$. If a derivative
$D^jz$ had a pole before $j=k-4$, (4) would force $\lambda>0$ and its
order would be at most $je$. Every subsequent derivative would raise
that pole order by exactly $\lambda$ since $(k-4)e<p$. This contradicts
(3). Thus $N_j$ for $0\le j<k$ are integral at all finite places.
They are integral over $R$ because the coefficients of their field
characteristic polynomials belong to every $R_{(J)}$, whose intersection
is $R$. Indeed at each $J$ integrality in all the localizations of
the integral closure over $R_{(J)}$ gives integrality over $R_{(J)}$.

## 5. Degree bounds and trace coordinates

Use separately the valuations on $M$ given by minus total degree and
minus derivative weight in $y$, with uniformizers $1/Y_0$ and $1/Y_1$.
At an extension put $\rho=-v/e$. In the two gradings respectively
write $(a',h,\epsilon)=(a,1,0),(b,4,1)$. The coefficient of $x^i$
in (5) has degree at most $(q-i)(a'+h)$, so
$\rho(x)\le a'+h$ by the monic equation. On base fractions $D_0$
raises degree by at most $\epsilon$ and $\partial_3$ lowers it by
at least $h-\epsilon$. Thus $\mathcal A$ increases pole degree by
at most $a'+\epsilon$ on $M$. Applying (4) to
$\pi^{a'+\epsilon}\mathcal A$ gives $\lambda=0$, so the same increment
bound holds on $\mathcal L$. It holds for multiplication by $D_0B$
as well. Equation (6) gives at every corresponding place
$$
              \deg_\infty N_j\le1+ja,\qquad
              \mathrm{wt}_\infty N_j\le jG.                \tag{7}
$$

For any integral element $u$ with simultaneous bounds $D',W'$ at
all these places, use the $K$-linear map
$$
 \Psi(u)=\big(\operatorname{Tr}_{\mathcal L/M}(x^iu)\big)_{0\le i<q}.
$$
Its entries belong to $R$ by integrality and normality. The map is
injective since $1,x,\ldots,x^{q-1}$ is a field basis and the separable
trace pairing is nondegenerate. Extend either infinity valuation once
to a splitting field. Every conjugate inherits a bound from one of
the places already controlled, so the trace has caps at most
$$
               D'+(q-1)(a+1),\qquad W'+(q-1)(b+4).
$$
In particular, a filtered level $m$ injecting linearly into integral
elements with bounds $mE',mG$ has normalized leading Hilbert coefficient
at most $qV_3(E',G)$ by the four-variable monomial count. The two added
constants are independent of $m$. This argument takes place over $K$
before scalar extension. Dimensions persist under field extension
and passage to the reduced geometric chart can only lower them.

## 6. The full graph and the smaller open chart

For the first entry of the inner minimum in (2) take the affine graph
closure with ring $K[c_0,\ldots,c_{k-1}]\subset\mathcal L$, giving $c_j$
level $j+1$. It has dimension four and its localization at $S$ equals
$(R[z]/(H))[1/S]$ by §2. Thus it contains all regular solutions, even
on $B=0$. The Taylor coordinates give an injective map to degree-below-$k$
polynomials and every affine prefix condition has level at most the
prefix length.

Multiplication by $B^m$ in the function field injects level $m$ into
integral elements. A spanning monomial with $\sum(j+1)m_j\le m$ becomes
$$
                B^{m-\sum jm_j}\prod_j N_j^{m_j}.
$$
Equation (7) bounds the weight by $mG$ and the total degree by
$$
                 ma+\sum_j m_j\le m(a+1).                  \tag{8}
$$
The trace estimate and [filtered incidence (19)](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
give the multiplier $qV_3(a+1,G)$. The multiplication was performed
only in estimating vector-space dimensions. All incidence equations
use the actual Taylor coordinates on this graph.

The extra term in (8) matters. When $\deg B=a\ge1$, the image of
$c_0^m$ is $B^mY_0^m$ of degree $m(a+1)$. A claim of degree at most
$m\max(1,a)$ for this entire image would leave a gap.

For the second entry of the inner minimum, work on $BS\ne0$. Use the
finite $R$-algebra
$$
                   C=R[x,N_0,\ldots,N_{k-1}]\subset\mathcal L.
$$
It is finite by integrality and has dimension four. After inverting
$B$, the elements $z=x/B$ and $c_j=N_j/B^j$ are available. Localizing
further at $S$ gives the regular graph on this open set by §2.
For each prefix length $1\le s\le k$ give
$$
              B^{s-1},\qquad B^{s-1-j}N_j\quad(0\le j<s)
$$
level $s$. These elements have caps $(sE,sG)$ by (7), since
$1+(s-1)a\le sE$. Assign the remaining finite algebra generators
sufficiently large positive levels to respect the same two linear
bounds. Take the filtration spanned by products within each total level.
Its Rees algebra is finitely generated by the weighted generators and
the level-one copy of $1$. The trace estimate now applies directly at
caps $(mE,mG)$.

On this open chart, clearing each prefix condition by $B^{s-1}$
preserves its zero set and puts it in level $s$. The Taylor map still
has finite fibres since it recovers the first five coordinates and
these determine the regular graph. Filtered incidence costs
$qV_3(E,G)U^4$. The separate $B=0$ cut in §2 costs at most $T U^3$.
This proves the second bound and completes (2).
