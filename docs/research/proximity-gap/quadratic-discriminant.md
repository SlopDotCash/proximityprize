# Counting regular solutions of a quadratic jet equation

This written argument refines the terminal quadratic count in
[coupled incidence, §§4–6](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees).
It can be combined with [product-dependent supports](product-caps.md)
after the quotient deletions. The argument applies at every derivative
weight of a last-degree-two factor.

## 1. Statement

Use the packed field $F$, length $n$, dimension $k\ge6$, and agreement
threshold $k<A\le n$ of coupled incidence. Write $B_0=kn/A$.
Let $H$ be irreducible over $K=F(X)$ in the five jet variables, of total
jet degree $d$, derivative weight $w$ with weights $0,1,2,3,4$, and degree
two in $Y_4$. Thus $d\ge2$ and $w\ge8$. Assume characteristic
$p>k(2d+5)$. Count degree-below-$k$ polynomials with at least $A$ hits
which solve $H$ identically on their Hasse jets and for which the separant
$H_{Y_4}$ on those jets is nonzero in $F(X)$.

Let $T=T(d,w)$ be the multiplier in (25) of coupled incidence and $V_3$
the volume in its §4. Put $E'=\max(1,d-2)$ and $F'=w-7$. The count is
at most $B_0^4$ times
$$
\boxed{\displaystyle
\min\left(T,\ \max\left(\frac An T,\
             2V_3(E',F')+\frac{T}{B_0}\right)\right).}       \tag{1}
$$
For two distinct last-linear factors the sum over the actual split still
applies. The terminal maximum must include all feasible splits as well
as the irreducible case (1).

The proof uses the filtered incidence and proper-cut estimates of coupled
incidence. One branch cuts the four-dimensional chart with a nonzero
Taylor coefficient of index $k$. In the other branch a quadratic cover
gives smaller filtration degrees for the entire Taylor recurrence.

## 2. Factorization and derivations over the rational function field

Write $y=(Y_0,Y_1,Y_2,Y_3)$ and $z=Y_4$. In the UFD $K[y]$ write
$$
 H=Bz^2+Lz+P,\qquad L^2-4BP=V^2R.
$$
Here $B\ne0$, the three coefficients have no common irreducible divisor,
and $R$ is squarefree, including any residual scalar in $K^\times$.
By Gauss's lemma the discriminant is nonzero and nonsquare over $K(y)$.
In the function field of $H$ we have a basis $1,r$ over $K(y)$ with
$$
 r^2=R,\qquad z=(-L+Vr)/(2B),\qquad H_z=Vr.
$$
All factorizations are over $K$ before extending the field for incidence.

Take $\partial_X$ on $K$ fixing $F$ and holding the jet variables fixed.
Write $\partial_i=\partial_{Y_i}$ and set
$$
 D_0=\partial_X+Y_1\partial_0+2Y_2\partial_1+3Y_3\partial_2,
 \qquad \mathcal D=D_0+4z\partial_3.
$$
The two derivations $D_0,\partial_3$ extend uniquely through the separable
quadratic extension by $\delta r=(\delta R)r/(2R)$. Hence so does the
trajectory rule for $\mathcal D$. Taylor coefficients at a transcendental
centre, identified with $X$, satisfy
$$
 c_j=\mathcal D^jY_0/j!,\qquad
 c_k=(4!/k!)\mathcal D^{k-4}z.
$$
These identities follow by successive differentiation of the jet coordinates
and of $H=0$, which uniquely determines $\mathcal D z$ wherever $H_z\ne0$.
All factorials used are units. Actual polynomial solutions satisfy $c_k=0$.

Put $\mathcal A=B\mathcal D$ and $A_0=BD_0-2L\partial_3$. Then
$$
 \mathcal A f=A_0f+2Vr\partial_3 f\quad(f\in K(y)),\qquad
 \mathcal A r=\frac{A_0R}{2R}r+V\partial_3R.                 \tag{2}
$$

## 3. The regular chart and the cost of a proper cut

Retain $c_0,\ldots,c_5$ with the two initial equations
$$
 H=0,\qquad H^{[1]}=H_X+\sum_{i=0}^4(i+1)c_{i+1}H_{Y_i}=0.
$$
On $S=H_z\ne0$ the second equation solves for $c_5$ with coefficient
$5S$. The coordinate ring of this graph over $K$ is a domain,
with function field as in §2. Its dimension
is four. The equations are coprime since $H$ does not divide $S$. Their
actual degrees in total degree, derivative weight and $c_5$ degree are
$(d,w,0)$ and $(d,w+1,1)$. Indeed the raising derivation sends a nonconstant
highest-weight part to a nonzero polynomial by differentiation in its
highest occurring slot. The new slot cannot cancel. Applying this also
to the highest-weight part among terms of degree $d$ proves the total
degree assertion. The $X$ derivative preserves both gradings as upper bounds.

Use caps $(E,F_1,1)=(d-1,w-3,1)$. The two finite differences of the capped
monomial count (22) give filtered degree at most $T$ by (25). Passing
to the regular graph discards any components outside the chart.

For completeness the cleared recurrence for $h\ge1$ has
$$
 c_{4+h}=N_h/S^{h-1},\qquad
 \deg N_h\le1+(h-1)(d-1),\quad
 \mathrm{wt}(N_h)\le4+h+(h-1)(w-4),\quad
 \deg_{c_5}N_h\le h.
$$
Start at $N_1=c_5$. At offset $h\ge2$ expand $H$ along the trajectory.
Slot $i$ at offset $a$ supplies $\binom{i+a}{i}c_{i+a}$ and the offsets
sum to at most $h$, allowing for coefficients in $K$. Remove the unknown
term $\binom{4+h}{4}S c_{4+h}$. The positive excesses $i+a-4$ now sum
to at most $h$ and each is at most $h-1$. Thus the sum of denominator
exponents is at most $h-2$, whether there is one positive excess or more.
Clearing to $S^{h-2}$ costs at most $(h-2)(d-1,w-4)$ beyond the starting
bounds $(d,w+h)$, including the previous numerators. The $c_5$ degree
is at most the sum of positive excesses. Division by the displayed
coefficient gives the induction.

For a prefix of length $s\ge6$ clear to $S^{s-6}$. The resulting caps
are at most $(1+(s-6)E,s-1+(s-6)(w-4),s-5)$, within $s(E,F_1,1)$.
Shorter prefixes already fit. The numerator for $c_k$ itself fits level
$k$ by the same recurrence with $h=k-4$. The retained coordinates give
finite fibres for the map to the first $k$ coefficients.

Consequently if $c_k$ is generically nonzero, cutting by its numerator
and applying (19) gives at most
$$
                    kT B_0^3=(A/n)T B_0^4.                \tag{3}
$$
Properness survives passage to an algebraic closure. Multiplication by
the numerator is injective on the localized graph ring and stays injective
after field extension by flatness. This rules out vanishing on any entire
geometric component. The same reasoning applies to the cut $B=0$ since
$H$ cannot divide $B$. Its level is at most one by the caps $(d-2,w-8,0)$,
so the regular solutions on $B=0$ cost at most $T B_0^3$.

## 4. A pole above a divisor of the leading coefficient

Suppose $\partial_3 B\ne0$. Choose an irreducible $J\mid B$ with
$\partial_3J\ne0$. This derivative is a unit at $J$ by degree. Put
$O=K[y]_{(J)}$ and $S_0=O[r]/(r^2-R)$. Squarefreeness gives
$\operatorname{ord}_J R\in\{0,1\}$.

Each localization of $S_0$ at a maximal ideal is a discrete valuation
ring. Indeed it is a one-dimensional Noetherian local domain. When $R$
is a unit the residue algebra modulo $J$ is a separable quadratic algebra,
so after localization $t=J$ generates the maximal ideal. When $R=Ju$
with $u$ a unit, $t=r$ generates it and $J=t^2/u$. Write $e=\operatorname{ord}_t J$,
respectively one and two.

There is a localization where $z$ has a pole. Otherwise conjugation,
which permutes the localizations, would give regularity also for the
conjugate. The trace $-L/B$ and norm $P/B$ would then belong to $O$,
contrary to primitivity at $J$. Fix a pole of order $a>0$. The formula
for $z$ gives $a\le e\operatorname{ord}_J B\le2d$.

For $\delta=\partial_3$ or $D_0$, the operator $J\delta$ sends the local
ring into its maximal ideal. This holds on $O$, and
$J\delta r=(J\delta R/(2R))r$ belongs to that ideal in either case.
The quotient rule extends the assertion to localized fractions. Also
$$
 \frac{J\delta t}{t}\equiv\frac{\delta J}{e}\pmod{t}
$$
by the two formulas for $t$. Thus for $f=t^{-h}$ times a unit,
$$
 \frac{J\delta f}{f}\equiv-\frac h e\delta J\pmod{t}.
$$
For $0<h<p$, $\partial_3 f$ has pole order exactly $h+e$ and $D_0 f$
has order at most $h+e$. The term $4z\partial_3 f$ strictly dominates
in $\mathcal D f$. Induction gives pole order $a+j(a+e)$ for
$\mathcal D^jz$ through $j=k-4$, always below $p$. This proves (3)
whenever $B$ depends on $Y_3$, including ramified branches.

## 5. A noninvariant discriminant divisor

Assume now $\partial_3 B=0$ and $R\nmid A_0R$. Pick an irreducible
$J\mid R$ with $J\nmid A_0R$. Write $\nu=\operatorname{ord}_J$,
$m=\nu(V)$. Then $\nu(R)=1$ and $A_0J$ is a unit at $J$. We have
$J\nmid B$ since any divisor of $B$ omits $Y_3$ and would have
$A_0J=BD_0J$ divisible by $J$.

Write $\mathcal D^jz=a_j+b_jr$. We claim
$$
 \nu(b_j)=m-j,\qquad \nu(a_j)\ge\min(0,m-j+1).
$$
This holds at $j=0$ from §2. Denote the current coefficients by $a,b$
and the next by $a',b'$. Equation (2) gives
$$
 Ba'=A_0a+2VR\partial_3b+bV\partial_3R,\qquad
 Bb'=2V\partial_3a+A_0b+b\frac{A_0R}{2R}.
$$
Put $s=m-j$. Writing $b=J^s$ times a unit and $R=J$ times a unit,
the last two terms in $Bb'$ jointly have valuation $s-1$ with leading
factor $(s+1/2)A_0J$ times a unit. This is nonzero since $m\le d-1$
by the discriminant degree and $|2s+1|<p$. The remaining term has
valuation at least $m$ for $s\ge0$ and at least $m+s$ for $s<0$.
Indeed differentiation preserves regularity and lowers valuation by
at most one. The same rules give $\nu(Ba')\ge\min(0,s)$.
Since $B$ is a unit this proves the claim, including repeated factors
of $V$ above $J$.

Thus $b_{k-4}\ne0$. Independence of $1,r$ proves generic nonvanishing
of $c_k$ and gives (3). Only the chosen divisor of $R$ was needed.

## 6. The invariant case

It remains to consider $\partial_3 B=0$ and $R\mid A_0R$, including
constant $R$. Equation (2) preserves $K[y,r]/(r^2-R)$ under $\mathcal A$.
Assign $r$ the pair $(\deg R,\mathrm{wt}(R))/2$. Reduction to the basis
$1,r$ never raises either filtration degree. One may double the gradings
and caps to use integers.

The discriminant gives caps $(d-1,w-4)$ for $Vr$ by additivity of each
degree in $V^2R$. On $K[y]$, $D_0$ increases the pair by at most $(0,1)$.
Hence $BD_0$ and $(-2L+2Vr)\partial_3$ each increase it by at most
$(d-2,w-7)$. This also bounds the degrees of $A_0R/R$ by additivity.
The term $V\partial_3R$ has caps at most the pair for $r$ plus
$(d-2,w-7)$, since differentiation subtracts $(1,3)$ and the pair for
$Vr$ is bounded as above. This proves the same increment for $\mathcal A$
on the whole algebra by the product rule.

Since $\mathcal A B=BD_0B$,
$$
 \mathcal D(N/B^t)=(\mathcal A N-tN D_0B)/B^{t+1}.
$$
Here $D_0B$ has caps $(d-2,w-7)$. Starting at $Y_0$ gives $c_j=N_j/B^j$
with caps $(1+j(d-2),j(w-7))$ for $N_j$. An affine condition on a prefix
of length $s$ clears to $B^{s-1}$, giving caps at most
$(1+(s-1)(d-2),(s-1)(w-7))\le s(E',F')$.

On the open set $B\ne0$, $Vr\ne0$ the chart retains the first four
coefficients and recovers $r$ from $c_4=z$ since $V\ne0$. All regular
solutions with $B\ne0$ lie there by $H_z=Vr$. The chart has dimension
four and finite fibres. Its filtered Hilbert function is bounded by twice
the four-variable count, using the free basis $1,r$ with nonnegative
degrees. Its filtered degree is therefore at most $2V_3(E',F')$.
Applying (19) and adding the $B=0$ charge of §3 gives the second entry
of the maximum in (1). Taking also the original bound $T$ proves (1).

## 7. Why the proper cut needs a hypothesis

Take $H=Y_4^2-Y_3$. This irreducible equation has $B=1$ and invariant
discriminant $4Y_3$. On the regular chart
$2Y_4\mathcal D Y_4=4Y_4$, so $\mathcal D Y_4=2$ and
$\mathcal D^2Y_4=0$. Thus $c_k=0$ holds generically for every $k\ge6$
in the stated range. The invariant chart covers this case.
