# Cancelling the poles at every marked site

There is a common factor in a rational expression built from three
consecutive partials of the list interpolation equation. The
[second invariant](amplified-hankel.md#locator-cancellation) already
uses this cancellation in characteristic large enough for the
exponential series. Here is a direct polynomial proof over **every
field**, a conditional count at half rate and an obstruction to
turning that count into a universal one. The
[Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ContactDeficit.lean)
proves the local identity, the divisibility and the degree bound.
The population argument and counterexample are written.

## A common polynomial identity

Let $A,B,S$ be three consecutive specialized partials ending in the
separant. Set
$$
 N(A,B,S)=2AS-B^2-B'S+BS'.
$$
At a site $a$ of [forward order](saturated-contact.md) $g>0$, put
$T=X-a$ and $P=T^{g-1}$. By the forward derivative chain there
are polynomials $s,e,f$ with
$$
 S=Ps,\qquad TB+S=TPe,\qquad TA+B=TPf.
$$
Then $N(A,B,S)=P^2N(f,e,s)$. Indeed
$$
 T^2N=2T(TA+B)S-(TB+S)^2+(TB+S)S
 -T(TB+S)'S+T(TB+S)S'.
$$
Substitution cancels both occurrences of $P'$ and gives the claim.
At order zero use $P=1$. This proves divisibility with multiplicity
without dividing by an individual partial.

Now take distinct marked sites $E$, assume $S\ne0$, and give
$A,B,S$ degree bounds $h-2,h-1,h$ with $h\ge2$. Suppose
$h+|E|\le u+\sum_{a\in E}g_a$. The product of the local $P$'s
has degree at least $h-u$. It divides $S$ and its square divides
$N$. Since $\deg N\le2h-2$, this gives
$$
 N/S^2=R/Q^2,\qquad Q\ne0,\quad
 \deg Q\le u,\qquad R=0\ \text{or}\ \deg R\le2u-2 .
$$
In particular $u=0$ forces $N=0$ on that trajectory. In the Lean
theorem `height` the three input degree bounds use natural degrees.

## What a proper determinant would buy

Use the [half-rate residual census](residual-synthesis.md).
Here $n=2^{30}, k=2^{29}, D=k-1$ and the field has characteristic
at least the BLS scalar prime. For $a_*$ marked hits set
$\gamma=a_*-D+4$. In the preceding lemma use $h=\Delta-D+4$
and $u=\Delta+\gamma-\sum g_a$ with $\Delta$ the discounted
degree of the irreducible factor $H$. The partials are in slots
$2,3,4$. On the regular chart use the trajectory derivation
$\mathcal D$ and write $W=N/S^2$. In the notation of
[the invariant calculation](twenty-nine-quarter.md#a-fourth-invariant-with-a-cubic-denominator)
this is $2I_2$.

For $m=4U$ use the determinant
$$
 \mathcal H_m=\det\left(\frac{\mathcal D^{i+j}W}{(i+j)!}\right)_{0\le i,j<m}.
$$
For $u<U$ the height lemma gives a Taylor recurrence of length at
most $2U$. Thus at least $m-2U$ columns vanish modulo the target
ideal after unitriangular column operations. This is the
[Hankel multiplicity lemma](../../../ArkLib/Research/ProximityGap/Frontier/HankelMultiplicity.lean)
with zero shift. The [separant filtration](separant-ladder.md)
at caps $(d-1,w-3)$ gives level $j+2$ for
$S^{j+2}\mathcal D^jW/j!$. For $j=0$ this uses the combined weight
$2w-6$ of $AS$. For the induction, applying $S\mathcal D$ and
subtracting $(j+2)\mathcal D S$ times the previous numerator costs
one level. The cleared determinant has level $m(m+1)$.
**If it is nonzero in the function field**, the
[filtered intersection count](amplified-hankel.md#level-and-multiplicity)
charges at most
$$
 \mathcal E (k+4)^3\frac{m(m+1)}{m-2U}
 =\mathcal E (k+4)^3(8U+2)
$$
for the low-deficit trajectories. Here $\mathcal E$ is the ladder
degree for the given last degree $q$, just its first term for $q=1$.

For $u\ge U$ use a [cofactor section](focused-grades.md#six-degrees-and-four-grades)
at spacing $\eta=\gamma-U$. The denominator in the height cut is
three since $3\eta\ge D$. Use the true last-degree shift $q$.
The supports $(m_0,W_0,v,c,h_0)$ are
$(480000,355147,645868,66492,2256774)$ for weight 11 and
$(480000,353737,645868,66269,2261364)$ for weight 12.
The margins below are $\lfloor(S_{\rm source}-1)/M\rfloor-\eta$
using the shifted mass $M$. Each row is for **exact** weight
and degree, and a lower bound on grade.

| $w$ | $d$ | Minimum grade | $q=1$, $a_*=722360000$, $U=3500000$ | $q=2$, $a_*=722375000$, $U=1800000$ |
|---:|---:|---:|---:|---:|
|11|24|94|644249|792096|
|11|25|93|581609|725917|
|11|26|90|92371|224589|
|11|27|81|466730|594833|
|12|22|74|82980|120428|
|12|23|69|1483068|1531939|

Adding the proper cofactor charge to the determinant charge gives
at most $137726748161656664506320319868462650984$ for last degree
one or $135809033204812459886847806327627759848$ for last degree
two. Both are below the required population
$146759943553630590310599705471681762236$.
The [arithmetic verifier](../../../scripts/probes/fourth_order_lists/contact_deficit.py)
checks these conditional implications. It makes no determinant
nonvanishing assertion.

    python3 -B scripts/probes/fourth_order_lists/contact_deficit.py

## Failure of nonvanishing at exact saturation

Take $a_*=722360000$ and $b=26D+4-19a_*=233803690$.
Choose a set $E$ of $a_*$ sites, a subset $E_1$ of size $b$, and
let $P,Q$ be their monic locators. Prescribe zero exactly on $E$.
Put $L_i=P^{[i]}+Y_i$, $L=L_0$, $M=P^{16}Q+Y_0^{21}$ and
$\theta=PY_1-P'Y_0$. With Hasse jets define
$$
 J(L)=L^3L_4-L^2L_1L_3-\tfrac12L^2L_2^2+LL_1^2L_2-\tfrac14L_1^4.
$$
Then $J(L)/L^4$ is the fourth Taylor coefficient of the formal
logarithm of $1+\sum_{i=1}^4(L_i/L)z^i$. Define $J(P)$ by setting
all jets to zero. Consider
$$
 H=MJ(L)-P^{12}QL^4J(P)+Y_0^{27}+\theta^{11}.
$$
It is linear in $Y_4$ with separant $ML^3$ monic in $Y_0$.
Any common factor of its two coefficients must divide $P^{11}$,
the coefficient of $Y_1^{11}$ in its constant part, and also
the monic separant. Hence $H$ is primitive and irreducible.
It has weight 11, total degree 27 and grade 83. On the generic
equation $B/S=-L_1/L$, $A/S=-L_2/L+(L_1/L)^2$ and
$\mathcal D(B/S)=-2L_2/L+(L_1/L)^2$. Thus **$W=0$ identically**.

To check the discounted degree, combine the part with coefficient
$P^{16}Q$ and the subtraction into
$P^{16}QL^4(J(L)/L^4-J(P)/P^4)$. With jet weights $a_*-i$ this
has degree at most $20a_*+b-4$. Its pure $X$ term cancels, so
switching to weights $D-i$ saves at least $a_*-D$, giving $27D$.
For the other terms $21D+4a_*-4$ and $11(a_*+D-1)$ are both below
$27D$, attained by $Y_0^{27}$.

At every marked hit the forward substitution factors $L$ and $P$
as $T$ times units in the field of free jet coefficients. In the
difference of logarithmic coefficients the contributions of
$\log(1+z/T)$ cancel by the Hasse product rule. Thus the combined
part has order at least $20+\mathbf1_{E_1}$. The three remaining
terms have orders at least $21,27,22$ respectively since the two
terms of $\theta$ cancel to first order. The coefficient of the
last free variable is $TML^3$ of order exactly $20+\mathbf1_{E_1}$.
These are therefore the exact free orders.

The zero message solves $H$ regularly with separant $P^{19}Q$,
and $\sum g_a=20a_*+b=27D+\gamma$. It has zero deficit and four
independent Taylor tail differentials by [saturated contact](saturated-contact.md).
Even those assumptions together fail to force a proper determinant.
This example only supplies one trajectory. A large list would need
a simultaneous population argument.
