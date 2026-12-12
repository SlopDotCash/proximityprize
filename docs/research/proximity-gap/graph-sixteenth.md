# Two quartic graphs at rate one sixteenth

Take $n=2^{30}$, $k=2^{26}$ and any injective grid over a prime
field $p\ge P_{\rm BLS}$. At every positive interleaving width and
every centre the number of words with **204,309,249 agreements**
or more is at most $\lfloor p/2^{128}\rfloor$. Thus **869,432,575
errors** are safe. The first failure is at least **869,432,576**,
a gain of 1,753 errors over [the finite graph](finite-sixteenth.md).
This is a computer-assisted written result. The exact crossing
remains open.

Two quartics determine the new comparison. A small degree in the
positive derivative slots allows a third cap on the Taylor graph.
A larger degree in those slots makes an auxiliary equation cheaper
to find by repeated division. The resulting equation has raw
degree above $k$, so we count its intersection on the separant
ladder where the equation has a much smaller level.

## Deletion schedule

Use [the earlier interpolation](finite-sixteenth.md#interpolation-and-deletion)
with $A=204309249$, $D=k-1$, $\gamma=A-D+4$, primary multiplicity
15 and the following supports. The columns bound local order,
derivative weight, total jet degree, degree in $Y_4$ and degree in
$Y_1,\ldots,Y_4$ together, respectively.

| Stage | $m$ | $W$ | $v$ | $c$ | $x$ |
|---|---:|---:|---:|---:|---:|
| Primary | 1962 | 2813 | 5943 | 414 | unrestricted |
| Early | 1100 | 1590 | 3355 | 235 | unrestricted |
| Middle | 10805 | 15441 | 33166 | 2135 | unrestricted |
| Late | 240000 | 351120 | 730658 | 51480 | 300960 |
| Final | 700000000 | 1023538971 | 2131500000 | 150120313 | 870325554 |

The primary cutoff is $398861940503$ and the margin is
$mA-398861940503-14\gamma=72000575$. The initial squarefree
product has caps $(396,187,27)$ on total degree $d$, weight $w$
and last degree $q$. At each step use the earliest applicable
comparison, delete one missed factor and restart. The two Early
and 145 Middle tests leave caps $(168,43)$ and $(139,35,7)$
respectively. Set
$$
                  T=(52,28,4),\qquad U=(58,27,4).
$$
In the [previous Late tests](../../../scripts/probes/fourth_order_lists/finite_sixteenth.py)
replace $T,U$ by $(53,28,4),(59,27,4)$ and add $(58,27,5)$.
Test coordinatewise domination as before. Use the same negative
width correction for Early and Middle and the signed initial
surplus for Late since $Dv\le mA$ there.

| Stage | Tests | Minimum margin |
|---|---:|---:|
| Early | 2 | 473662467492479525475 |
| Middle | 145 | 245616657617342852270616953 |
| Late | 26 | 1952933847546440046353988905765664 |

Of the 9,496 remaining triples including the empty product, only
$T,U$ dominate either $T$ or $U$. Keep all earlier terminal
charges except at these two triples. At either one, a reducible
product can be counted directly by its constituents. For an
irreducible $H$, write $x(H)$ for its positive-slot degree.
Use the graph below when $x(H)\le18$, and Final when $x(H)\ge19$.

## Three simultaneous caps

Extend [the strict graph argument](strict-graph.md) to last degree
four. Set
$$
 E=(d-1,w-3,18),\qquad P_i=(d-i,w-4i,18-i),\qquad
 R_*=(d,w+1,19),\qquad Z_*=(d,w+2,20).
$$
Give $t_j=C_{j+1}R^j/S$ cost $jE$ for $1\le j\le3$ and set $t_4=0$,
with $C_i=\partial_{Y_4}^iH$, $S=C_1$, $R=\mathcal PH$.
The reductions preserve caps because
$$
 P_{j+1}+(j-i+1)R_*+(i-1)E=P_i+jE\qquad(1\le i\le j\le3).
$$
The trajectory numerator derivation raises levels by at most one
by the same identity for $\mathcal V t_j$ as in the
[separant ladder](separant-ladder.md#why-adjoin-several-fractions).
In particular $(\mathcal P C_4)R^3$ and $C_4R^2\mathcal PR$
fit $4E$. Both presentations for the Taylor numerators are fixed
before deforming any coefficient symbols.

On the twelfth-power cover, the required leading coefficient
systems end at $P_3$. All of $P_0,\ldots,P_3,R_*,Z_*,E$ satisfy
$t\ge b$ and $1\le x\le b\le2x$ in coordinates $(t,b,x)$.
In particular $P_3=(49,16,15)$ or $(55,15,15)$, and equality
$b=x$ still gives generation on the
[three-group open](strict-graph.md#homogeneous-pieces-in-the-strict-chamber).
$P_4$ occurs only as a coefficient. The diagonal $E$ is strictly
inside the chamber, so positive Koszul homology drops out of large
residual pieces and the covered backward differences compute the
coefficient dimensions. The fourth ladder term comes from
fraction monomials with positive exponent of $t_3$ and costs
$1/(1\cdot2\cdot3)$ times its polarization. The common-base
calculation is unchanged since $P_2+Z_*=2E$ and the same five
systems admit the value and derivative variations used in
[the subtraction](strict-graph.md#base-subtraction).

Writing $\Phi$ for the polarization in that proof and $E^{[r]}$
for $r$ repetitions, use
$$
 T_4=\sum_{j=0}^3\frac{\Phi(P_0,\ldots,P_j,E^{[4-j]})}{j!},
 \qquad J=\Phi(P_0,P_1,R_*,E,2E).
$$
For the [sixteenth-rate graph length](finite-sixteenth.md#charging-the-trajectories)
retain coefficients through $c_{k+604}$ and powers of $Y_0$
through 4096. Indeed $8(A-k)\ge n$, the extra derivative orders
sum to at most $511+63+7=581$, and $700(d-1)\ge4096$.
The graph degree and hence the regular population are bounded by
$(k+1300)^4T_4-(k+600)^4J/6$.

| Triple | $T_4$ | $J$ | Graph ceiling | Maximum proper split ceiling |
|---|---:|---:|---:|---:|
| $T$ | $210238651/24$ | $22979965/3$ | 151791772775656638375745293990857906749 | 75025931209614720818206573206776320032 |
| $U$ | $138956423/16$ | $7655784$ | 150281292416320080926964434372357728624 | 71353393825810024750118254491960249871 |

Every proper partition of last degree four has a constituent with
last degree one or two. Choose such a constituent first and apply
the previous full partition recursion to the remainder. The last
column shows that the same ceilings cover reducible products for
all positive-slot degrees. The verifier checks all ten mixed
degrees by covered fifth differences at diagonal levels 13 and 19.

## The Final comparison

On the Final support the clipped Gaussian and Brion counts of
[decreasing cap](decreasing-cap.md#decreasing-the-cap) and the
[triangular count](triangular-count.md) agree. The jet count,
total-degree moment, weight moment and local rank bound are
$$
\begin{aligned}
 Z&=3143725859314561602099408821269162831005289,\\
 P&=4006301662538490137847761193918673714960931318653476,\\
 U_{\rm wt}&=2533718812717547320019655044043278267522008487561144,\\
 \rho&=165837395683947562781643111707783734266239928326669.
\end{aligned}
$$
Start with $mAZ-DP+U_{\rm wt}-n\rho$. Add the
[negative width correction](joint-quarter.md#a-correction-for-negative-coefficient-widths)
$\sum_{t=i}^v(Dt-mA-W)Z_t$ where $i=\lfloor(mA+W)/D\rfloor+1$
and $Z_t$ is the number at total degree $t$. Since $i>W$, these
layers all have the same count, obtained by padding positive
monomials with $Y_0$. The resulting surplus is
$2679703306514881938471979702523614962434628194391762126975$.

The degree $x(H)$ is additive on products. In the
[clipped quotient chain](clipped-rank.md#quotients) the nonnegative
width difference at step $j$ can therefore be charged on the
enlarged support with positive cap $x_j=x-19j$. Use
$$
\begin{aligned}
 h_j&=W+1-wj,\quad r_j=c+1-4j,\quad L_j=mA+W-j(dD+\gamma),\\
 J_{\max}&=\min(\lfloor v/d\rfloor,\lfloor W/w\rfloor,
                   \lfloor c/4\rfloor,\lfloor x/19\rfloor).
\end{aligned}
$$
For $1\le j\le J_{\max}$ let $Z_j^+,X_j^+$ count positive
monomials and their aggregate lengths under weight $<h_j$, last
degree $<r_j$ and length $\le x_j$.

For $U$ the cutoff can eventually fall below $D(h_j-1)$.
Put $B_j=\max(L_j,D(h_j-1))$. Raising the cutoff only increases
the width loss $(L_j+\gamma-Dt)_+-(L_j-Dt)_+$ and we may drop
the total-degree cap in this upper estimate. Integrate the
prefix through $(B_j+u)/D$ over $0\le u\le\gamma$. For a
positive monomial of length $s$ the available number of total
degrees is at most $1+(B_j+u)/D-s$, since $s\le h_j-1$.
This gives
$$
 \mathcal L\le\frac{\gamma}{2D}
 \sum_{j=1}^{J_{\max}}\left[(2D+2B_j+\gamma)Z_j^+-2DX_j^+\right].
$$

The [omitted-corner formula](decreasing-cap.md#decreasing-the-cap)
applies since $2x_j\ge h_j-1$ throughout. Split at changes of
positivity of $h_j-4r_j$, $h_j-x_j-1$, $h_j-x_j-1-3r_j$ and
$L_j-D(h_j-1)$. The summands have degree at most five on each
residue modulo twelve in each piece, so Newton differences sum
them exactly. The following boundaries include the exclusive end.

| Triple | Boundaries |
|---|---|
| $T$ | 1, 17023713, 35254810, 36554964 |
| $U$ | 1, 19151678, 33517665, 36750001 |

The verifier independently recomputes the numerator by treating
$j$ as a lattice coordinate. On each affine piece of $B_j$, count
tuples $(j,i,b,a,r,u)$ with $i,b,a,r\ge0$ the four exponents
under the three positive-slot constraints. Set $1\le u\le y$
successively for $y=1,j,i+b+a+r$. This gives the sums of $Z_j^+$,
$jZ_j^+$ and $X_j^+$ over the piece without partition interpolation.

The lower margins for $T$ and $U$, respectively, are
$$
 \frac{6031777262864690797312746547696085001621461659669845517775}
      {67108863},\qquad
 \frac{18190294458266686570789173443377104233840119838664148693455585}
      {22369621}.
$$
Both are positive. For $T$ we also have
$D(h_j-1)\le L_j\le L_j+\gamma\le D(v-dj)$ by affine endpoint
checks. Thus the only slack in integrating the test prefixes is
floor rounding, at most $\gamma\sum_j Z_j^+$. Even after this
allowance the test margin is negative at $A-1$, and also at $A$
if the cap drops by only 18. These failures apply to these fixed
comparisons alone. For $U$ only the one-sided bound is used.

## Charging the Final intersection

For either irreducible quartic with $x(H)\ge19$ the comparison
produces an auxiliary $Q$ vanishing at the regular target jets
with $H\nmid Q$. Every source in the chain has total degree
at most $v$ and weight at most $W$. Work on the **ordinary two-cap
ladder** of $H$ with direction $(d-1,w-3)$, without a cap on
positive length. Thus $Q$ fits level
$$
 b=\max\left(\left\lceil v/(d-1)\right\rceil,
             \left\lceil W/(w-3)\right\rceil\right).
$$
The ladder graph on $H=0,S\ne0$ is smooth and isomorphic to that
open of the hypersurface. The cut by $Q$ is proper or empty there.
By the [filtered section inequality](tangent-caps.md#3-keeping-the-multiplicity-during-incidence)
the resulting threefold cycle, including generic lengths, has
degree at most $bT_{\rm ladder}(d,w,4)$.

Apply [differential cuts](differential-cuts.md#the-count) in dimension
three to this single section on the smooth chart. Equivalently work
on the ambient ladder over $S\ne0$ and start with $H,Q$, of levels
at most two and $b$. The graph derivation raises levels by at most
one. The prefix and $c_k$ bounds follow from the
[ladder numerator recurrence](separant-ladder.md#why-adjoin-several-fractions)
since $S$ fits one level and $S^j c_{4+j}$ fits $j+1$.
Hence charge $bT_{\rm ladder}(d,w,4)(k+80)^3$.

| Triple | $b$ | $T_{\rm ladder}$ | Total ceiling including earlier charges |
|---|---:|---:|---:|
| $T$ | 41794118 | $215097715/24$ | 117888213290311513573686492431097803947 |
| $U$ | 42647458 | $141093959/16$ | 118343183489903354396225608806302109355 |

Both levels are below $k-2600=67106264$. This checks the starting
level on the actual equations despite $v>k$. The cycle charges
are below $p$. Also $k>10^4$, $6A\ge n$, $10(A-k)\ge n$ and
$p>k+1300$. The original supports through Late have raw caps,
including twice the primary caps, at most 730658. The verifier
checks the characteristic bounds on rank parameters, the primary
cutoff plus four and all $mA+W$ and $10kv$ including Final.
All selected finite graph degrees are below $10^{44}<p$ before
counting trajectories.

## Population

Keep [the earlier outside, singular and deletion charges](finite-sixteenth.md#charging-the-trajectories)
with residual compressed pair $(792-2d,375-2w)$ and aggregate
deletion caps $(396-d,187-w),(168-d,43-w),(139-d,35-w)$.
Use the actual terminal pair for retained products. A Final cut
deletes the only remaining factor, so use $(d,w)=(0,0)$ for those
earlier charges and add just the corresponding Final intersection
cost. The two Final cases are alternatives. All other triples keep
the previous partition bound, except for the two new graph costs
above.

| Terminal last degree | Maximizer | Rounded ceiling |
|---:|---|---:|
| 0 | Empty after Final on $U$ | 118343183489903354396225608806302109355 |
| 1 | $(58,30,1)$ | 113692186570650179090779748523656596796 |
| 2 | $(46,31,2)$ | 153452810970683198226373058703945568032 |
| 3 | $(60,27,3)$ | 153783352484450636321010988709725729074 |
| 4 | $(52,28,4)$ | 153850762746693280867799171531362648418 |
| 5 | $(76,25,5)$ | 153333691925949531494961952236628530083 |
| 6 | $(41,30,6)$ | 152971839893540588858819746631973118766 |
| 7 | $(47,28,7)$ | 139072280695213406795021725014949926777 |

The maximum leaves $244424875265375561022982995538876067$ below
the minimum sponsor budget. Run the [verifier](../../../scripts/probes/fourth_order_lists/graph_sixteenth.py)
with assertions enabled to check the five ranks, twelve small
direct controls, 238,396 cofactor inequalities, both Final comparisons
and the full enumeration. The geometric arguments and the resulting
list bound remain outside Lean.

~~~sh
python3 -B scripts/probes/fourth_order_lists/graph_sixteenth.py
~~~
