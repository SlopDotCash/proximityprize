# Retaining both quartics at rate one sixteenth

Take $n=2^{30}$, $k=2^{26}$ and a prime $p\ge P_{\rm BLS}$. On any
injective grid, for every positive interleaving width and every centre,
the list with at least **204,307,547 agreements** has size at most
$\lfloor p/2^{128}\rfloor$. Thus **869,434,277 errors** are safe and
the first failure is at least **869,434,278**, gaining 1,702 over
[the previous quartic bound](graph-sixteenth.md). This is a
computer-assisted written bound. The exact threshold remains open.

The key change is to track degree in $Y_4$ alone throughout the
Taylor graph calculation. At the two terminal triples
$$
 T=(52,28,4),\qquad U=(58,27,4)
$$
this gives one bound for every degree in the positive slots. We can
therefore stop after Late and spend more on that deletion stage.

## The last degree on the ladder

Work over the packed rational function field as in the
[finite Taylor graph](finite-taylor-graph.md). Let $H$ be an
irreducible equation of triple $(d,w,q)=T$ or $U$, recording total
jet degree, derivative weight and degree in $z=Y_4$. Write
$$
 \mathcal P=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i},
 \quad C_i=\partial_z^i H,\quad S=C_1,\quad R=\mathcal PH,
 \quad\mathcal V=S\mathcal P-R\partial_z .
$$
Use the following directions in the same order of coordinates,
$$
 P_i=(d-i,w-4i,q-i),\quad E=(d-1,w-3,q),\quad
 R_*=(d,w+1,q+1),\quad Z_*=(d,w+2,q+2).
$$
The cap increments for $\mathcal P,\partial_z$ are respectively
$(0,1,1)$ and $(-1,-4,-1)$. Thus $\mathcal V$ costs at most $E$.
Give $t_j=C_{j+1}R^j/S$ cost $jE$ for $1\le j\le3$ and put $t_4=0$.
The [ladder reductions](separant-ladder.md#why-adjoin-several-fractions)
preserve all three caps by
$$
 P_{j+1}+(j-i+1)R_*+(i-1)E=P_i+jE\quad(1\le i\le j\le3).
$$
Also
$$
 \mathcal Vt_j=(\mathcal PC_{j+1})R^j+
 jC_{j+1}R^{j-1}\mathcal PR-t_{j+1}
 -jt_jR_z-t_j(\mathcal PS-t_1)
$$
fits $(j+1)E$. Hence $N_j=S^jc_{4+j}$ fits $(1,4,1)+jE$ by
$N_0=z$ and $(5+j)N_{j+1}=\mathcal VN_j-j(\mathcal PS-t_1)N_j$.

As in [differentiation and vanishing](finite-taylor-graph.md#differentiation-and-vanishing),
first use formal symbols for operator words on $H$. A word with $a$
raising operators and $b$ last partials has caps
$(d-b,w+a-4b,q+a-b)$. Kill symbols with a negative cap on an inner
suffix or ending in $\partial_z^5H$. Fix both the ladder presentation
and the local vanishing identities below in this algebra, with
$u=R/S$. They are polynomial identities after clearing $S$, so one
can then assign independent generic polynomials to the surviving
symbols without differentiating those assignments.

## Homogeneous pieces and base points

Use the [twelfth-power cover](separant-ladder.md#a-finite-free-cover)
$Y_i=V_i^{12}$ with all caps multiplied by twelve. Add unit slack
variables $a,b,c$ and give $V_i$ degree $(1,i,0)$ for $i<4$ and
$V_4$ degree $(1,4,1)$. Require a nonzero member of each group
$$
 (a,V_0),\qquad (b,V_1,V_2,V_3),\qquad(c,V_4).
$$
Scaling orbits have dimension three by triangularity. Every system
of degree $12(t,s,r)$ with $t\ge s\ge4r\ge0$ is generated here.
Take $12r$ copies of a nonzero third member, fill the residual
weight with a nonzero second member whose weight divides twelve,
then fill the remaining total degree from the first group. This
works for $P_0,\ldots,P_4,E,R_*,Z_*$. The diagonal $E$ satisfies
the strict inequalities.

Thus generic $C_0,\ldots,C_j$ for $0\le j\le3$ cut properly or
have empty intersection on this open by independent variation of
values. The Koszul complex is exact there in positive degrees.
Off the open a fixed power of the product of the three group ideals
annihilates its positive homology by finite generation. In degree
$(t,s,r)$ a monomial has at least $t-s$ factors from the first group,
at least $(s-4r)/3$ from the second and exactly $r$ from the third.
All three grow along the diagonal even with fixed shifts, so large
residual dimensions are given by backward differences.

In the strict chamber the normalized volume is
$$
 V(t,s,r)=V_4(t,s)-V_4(t-r,s-4r),\qquad
 V_4(t,s)=\frac{5ts^4-(25/12)s^5}{24}.
$$
Indeed deleting $r+1$ copies of $V_4$ counts the omitted monomials
in the ordinary two-cap count, with the unit shifts immaterial to
its leading term. The count has period dividing twelve in this
chamber by the weights $1,2,3,4$. Write $\Phi$ for the symmetric
polarization of $V$ with $\Phi(v,\ldots,v)=V(v)$. On the cover
five differences therefore give $12^5\Phi$. The
[ladder summation](separant-ladder.md#a-degree-bound-for-the-graph)
now gives the normalized upper coefficient
$$
 T_*=\sum_{j=0}^3\frac{\Phi(P_0,\ldots,P_j,E^{[4-j]})}{j!}.
$$
Here $E^{[i]}$ denotes $i$ copies. For largest fraction index $j$
the coefficient is reduced modulo $C_0,\ldots,C_j$, and summing
the residual dimensions over fraction exponents with costs
$1,\ldots,j$ supplies the factor $1/j!$.

For the subtraction put $B=C_2$, $U_1=\mathcal PS$, $W_1=R_z$,
$Z=\mathcal PR$. The equations
$$
 H=S=R=W_1-U_1=BZ-U_1^2=0
$$
have directions $P_0,P_1,R_*,E,2E$ since $P_2+Z_*=2E$.
At $B=0$ they impose six independent values including $U_1=W_1=0$,
leaving dimension at most two in the eight-dimensional open
for generic symbols. This contradicts the orbit dimension.
With $B\ne0$ the five independent conditions likewise exclude
$abc=0$. On $a=b=c=1$ the systems for $H,S,R,W_1,Z$ contain all
linear monomials, so after fixing values a singular zero would
impose an extra condition. Hence the zeros are simple. Applying
the same Koszul calculation gives $12^5J$ affine points, where
$$
 J=\Phi(P_0,P_1,R_*,E,2E).
$$
Indeed the kernel of restriction to their orbit closures vanishes
in high diagonal degrees by the same support argument, and fixed
affine point separators homogenize there.

Above each point take $u=U_1/B$. Locally the graph has equations
$H=0,R=Su$ since $u=t_1/B$. As in the
[weighted jet subtraction](finite-taylor-graph.md#subtracting-simultaneous-weighted-jets),
regular parameters of weights $3,1,1,2$ are
$$
 S,\quad U_1-t_1,\quad W_1-t_1,\quad BZ-(U_1+W_1)t_1+t_1^2 .
$$
Eliminating $u$ recovers the transverse system above. Each parameter
fits a ladder level at most its weight. The last equals $B\mathcal Vu$
with $B$ a unit. The formal derivation raises filtration by one,
so $N_j$ has weight at least $j$.

Take $L=k+1300$, $h=k+600$. Since $8(A-k)\ge n$ for $A=204307547$,
the finite graph uses Taylor coordinates through $c_{k+604}$ and
powers of $Y_0$ through $4096$. The additional derivative order is
at most $511+63+7=581$ and $(L-h)(d-1)\ge4096$. Clearing with $S^h$
puts all sections in level $L$ and weight at least $h$.
Products of $m$ sections vanish in the simultaneous local quotients
of weight below $mh$, each of length $(mh)^4/(6\cdot4!)+O(m^3)$.
The full ladder space at level $mL+O(1)$ surjects onto these
quotients. Multiply the parameter monomials by fixed point
separators to get a triangular evaluation matrix with identity
diagonal blocks.

For specialization include all free residue multiples of the
products, which preserve vanishing and cost bounded additional
levels. Clear denominators and in a sufficiently large ordinary
degree cutoff $M$ adjoin columns for multiples of $H$ through
multiplier degree $M-12d$. Those columns have constant rank by
injectivity. Rank modulo them cannot increase on specialization.
Generic $H$ has degree $12d$ and is coprime to $S$, and further
localization on specialization can only decrease rank. Freeness
gives $12^5$ copies on the actual cover even after quotient and
localization. Comparing coefficients of $m^4/4!$ gives the graph
degree bound $L^4T_*-h^4J/6$. The [finite graph argument](finite-taylor-graph.md)
thus bounds all regular trajectories, including dependent tails.

| Triple | $T_*$ | $J$ | Graph ceiling | Maximum proper split ceiling |
|---|---:|---:|---:|---:|
| $T$ | $26127026/3$ | $23099042/3$ | 150624424829338417317205392109572599524 | 75025931209614720818206573206776320032 |
| $U$ | $232913576/27$ | $69059696/9$ | 149038557099541607725089681741544842506 | 71353393825810024750118254491960249871 |

Every proper partition of four has a part of size one or two.
Enumerating that constituent and using the previous partition
recursion on the rest proves that both ceilings cover splits too.

## Deletion and accounting

Use $D=k-1$, $\gamma=A-D+4$ and the
[previous interpolation](finite-sixteenth.md#interpolation-and-deletion)
through Middle, including primary multiplicity 15. The primary cutoff
$398861940503$ leaves $1962A-398861940503-14\gamma=68685079$.
The two Early and 145 Middle margins have respective minima
$419673657165576077007$ and $200443325618362872399435793$,
leaving 9,798 triples within $(139,35,7)$.

Keep the 26 [Late tests](graph-sixteenth.md#deletion-schedule)
and take the support with multiplicity, weight, total degree, last
degree and combined positive-slot degree
$$
 (m,W,v,c,x)=(3000000,4386600,9135000,643374,3729966).
$$
The [clipped count](decreasing-cap.md#decreasing-the-cap) and
[triangular count](triangular-count.md) give the same jet count,
total-degree moment, weight moment and local rank bound,
$$
\begin{aligned}
 Z&=4545321999900571258086296822703,\\
 P&=24824866310264420251845757083929436048,\\
 U_{\rm wt}&=15700083650913665277589600271444066327,\\
 \rho&=1027604886758258887852622301874910108 .
\end{aligned}
$$
Start with $mAZ-DP+U_{\rm wt}-n\rho$. Add the
[negative width correction](joint-quarter.md#a-correction-for-negative-coefficient-widths)
$\sum_{t=i}^v(Dt-mA-W)Z_t$ where $i=\lfloor(mA+W)/D\rfloor+1$.
Since $W<i\le v$ the layer sizes $Z_t$ are constant there by
padding with $Y_0$.

A product dominating a test $(d,w,q)$ has positive-slot degree
at least $\mu=\lceil w/4\rceil$ since each slot contributes at most
four weight units. This bound is independent of the actual last
degree. Positive-slot degree is additive, so after $j$ divisions
in the [quotient chain](clipped-rank.md#quotients) we can use
$$
 h_j=W+1-wj,\quad r_j=c+1-qj,\quad x_j=x-\mu j,\quad
 B_j=\max(mA+W-j(dD+\gamma),D(h_j-1)).
$$
For $1\le j\le\min(v/d,W/w,c/q,x/\mu)$ let $Z_j^+,X_j^+$ count
monomials in the positive slots and their aggregate lengths with
weight $<h_j$, last degree $<r_j$ and length $\le x_j$.
Increasing the cutoff to $B_j$ increases the width loss weakly.
Drop the total cap and integrate the available total degrees for
each length $s$ using the upper bound $1+(B_j+u)/D-s$ for
$0\le u\le\gamma$. This is nonnegative since $s\le h_j-1$.
As in the [quartic integral](graph-sixteenth.md#the-final-comparison)
the loss is at most
$$
 \frac{\gamma}{2D}\sum_j
 \big((2D+2B_j+\gamma)Z_j^+-2DX_j^+\big).
$$
The verifier checks $2x_j\ge h_j-1$ throughout and sums on residue
classes modulo twelve after splitting at the affine sign changes.
The least remaining surplus occurs at $(54,28,3)$ and is
$$
 \frac{220936207429651934979966742617449765900074779}{22369621}>0 .
$$
The verifier also recomputes this loss by taking $j$ as an extra
lattice coordinate.

Delete a missed factor at the earliest applicable stage and restart.
There are 9,496 terminal triples including the empty product.
Use [the previous costs](finite-sixteenth.md#charging-the-trajectories)
with $A$ as above and the new Late support. In particular the
aggregate deletion pairs for terminal $(d,w,q)$ remain
$(396-d,187-w),(168-d,43-w),(139-d,35-w)$, and the last pair
uses $(v,W)=(9135000,4386600)$. All starting levels are below
$k-2600$. Keep the previous regular charges except for $T,U$,
where the table above applies directly. No Final deletion is needed.

The largest total occurs at $(60,27,3)$. Its ceiling is
$153826277236054916217537628430137113169$, leaving
$268910385903740211284526096764411316$ below the BLS budget.
The [exact verifier](../../../scripts/probes/fourth_order_lists/retained_sixteenth.py)
also checks the ten polarizations by direct fifth differences of
covered lattice counts at diagonal levels 13 and 19. Run from the
repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/retained_sixteenth.py
