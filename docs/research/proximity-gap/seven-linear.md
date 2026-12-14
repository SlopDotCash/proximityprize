# A weight-seven linear factor at 722 million agreements

Use the [packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
with any positive interleaving width, one centre, an injective grid over
a prime field of order at least the BLS scalar prime and
$$
 n=2^{30},\quad k=2^{29},\quad D=k-1,\quad
 A=722000000,\quad \gamma=A-D+4=185129093.
$$
Let $H=SY_4-P$ be primitive and irreducible over $F(X)$ with derivative
weight seven and total jet degree $13\le d\le52$. The table counts
distinct polynomial trajectories of degree below $k$ with at least
$A$ hits solving $H$ regularly, so $S$ evaluates nontrivially.
The isolated column assumes independent differentials of the four
Taylor coefficients $c_k,\ldots,c_{k+3}$ on the regular chart.

| $d$ | Isolated ceiling | All regular ceiling |
|---:|---:|---:|
| 13 | 29944553264321230892288816885047113216 | 29955260304390089312699838042977817202 |
| 24 | 60609105081653946179298659580670055712 | 60629292427587416063972852344982832872 |
| 30 | 77335224254744518154031301051009842528 | 77360582676604139746485405600621932328 |
| 31 | 80122910783592946816486741296066473664 | 80149131051440260360237497809895115570 |
| 51 | 135876641360561520065595546197199096384 | 135920098548162672635279341995358780424 |
| 52 | 138664327889409948728050986442255727520 | 138708646922998793249031434204631963666 |

Both ceilings increase with $d$ and stay below $1750k^4$. This removes
the whole weight-seven row of [residual deletions](residual-deletions.md).
The proof also restricts split products below. It is a written argument
with exact arithmetic checks. Higher-weight products remain open.

## When the separant involves the third slot

Choose one set $I_f$ of $A$ hits per trajectory. Let $g_a$ be the free
forward order of $H$, let $\Delta$ weight $X$ by one and $Y_i$ by
$D-i$, and put
$$
 E_f=\sum_{a\in I_f}g_a-\Delta(H)\le\gamma.
$$
Indeed the evaluated last partial has degree at most $\Delta(H)-D+4$
and order at least $g_a-1$ at a hit.

Suppose $B=S_{Y_3}\ne0$. The two slots $Y_3Y_4$ consume all seven
units of weight, so $B\in F[X,Y_0]$ has ordinate degree at most
$d-2$ and height at most $\Delta(H)-2D+7$ for weights $(1,D)$.
Exclude at most $d-2$ polynomial roots of $B(X,f)=0$ once.
Translate at a mark to $T=X-a$, $Z=Y_0-y_a$, and let $\nu_i$
minimize $iu+j$ over terms $T^u Z^j$. Then
$$
 g_a\le\min(\nu_1(B)+2,\nu_2(B)).
$$
Indeed the coefficient of $U_3U_4$ in the forward chart
$Y_i=U_{i-1}+TU_i$ for $i>0$, $Y_0=y_a+TU_0$, is
$T^2 B(a+T,y_a+TU_0)$. Any other source for this term would have
weight above seven. The second inequality is the
[top-weight bound](top-jet-contact.md#statement) with length and
minimum length both two.

For any distribution on the remaining marked words put
$p_a=\Pr(a\in I_f)$, $\alpha=A/n$ and
$V=\sum_a(p_a-\alpha)^2/n$. Apply the
[arbitrary-length layer estimate](squarefree-layers-half.md#layer-estimate-for-arbitrary-length)
with $r=2$ and ordinate degree at most $50\le56$. At $V\le0.0062$
it gives
$$
 \mathbb E E_f\le -2D+7+2n(0.537+8V)=9+n(0.074+16V).
$$
Thus if every selected word has $E_f>x$ and
$9+n(0.074+16V_0)<x$ for $0<V_0\le0.0062$, every distribution has
$V>V_0$. No multiplicity restrictions on $B$ are needed.

### Nine excess intervals

Use [triangular interpolation](triangular-contact.md#formula) with order,
weight, total degree, last exponent and grade caps
$$
 (m,W,v,c,C)=(24000,18005,32134,3268,112908).
$$
Grade is $3t+2x'$ for total degree $t$ and positive-slot length $x'$.
Write $Z$ for the jet count, $R$ for the rank bound, $P_+$ for the
positive tuples under the weight and last caps, and $S_0$ for
$mAZ-\sum(Dt-w_{\rm mon})-nR$. Let $\mathcal M$ sum the counts
after subtracting $j(7,13,1,39)$ from the four caps for all $j\ge1$.
This bounds the corresponding sum at actual degrees since $d\ge13$
and the grade is at least $3d$.

| Quantity | Value |
|---|---:|
| $Z$ | 4390352891808807801 |
| $R$ | 27918470635359968483855 |
| $P_+$ | 181646294831802 |
| $S_0$ | 158035675317687535422484514342 |
| $\mathcal M$ | 1879777237632067350641 |

Use intervals $(x,y]$ in $E_f$, taking the previous upper endpoint
as $x$ and the first interval unbounded below. In the first interval
use order $m$ everywhere, cutoff $L=mA$ and rank debit $T_*=0$.
For subsequent nonempty intervals take the minimum-norm $p$ in
the convex hull of the marked indicators. With $l=18799$ use
$$
 m_a=\left\lfloor m+l\sqrt{V_0/V}(p_a-\alpha)\right\rfloor,
 \qquad L=(m-1)A+\lfloor nlV_0\rfloor .
$$
First variation gives $\sum_{a\in I_f}(p_a-\alpha)\ge nV$, so
the hit orders sum to at least $L$. All orders are nonnegative
since $l\alpha<m$. The real displacements sum to zero, have sum
of squares $nl^2V_0$ and sum of absolute values at most $nl/12$
since $144V_0<1$. The [spacing estimate](weighted-curvature.md#a-bound-on-slope-changes)
therefore bounds the rank increase by
$T_*=nP_+(9l^2V_0/14+3l/12)$.

In the [signed quotient](tilted-sixteenth.md#signed-quotient)
at step $j$ use orders $(m_a-jg_a)_+$ and cutoff
$L-j(\Delta(H)+y)$. The ranks telescope through the first empty
support and the multiples cancel the terms involving $\Delta(H)$.
As in the [range calculation](seventeen-ranges.md#interpolation-in-each-range)
a proper section follows if
$$
 S_0+(L-mA)Z-T_*-y\mathcal M>0 .
$$
The last column divides this expression by $mZ$ and rounds down.

| $y$ | $10^7 V_0$ | Floor |
|---:|---:|---:|
| 84000000 | 0 | 1275 |
| 88100000 | 2644 | 534 |
| 93700000 | 5030 | 966 |
| 101400000 | 8290 | 687 |
| 112000000 | 12772 | 60 |
| 126500000 | 18942 | 840 |
| 146400000 | 27382 | 743 |
| 173700000 | 38966 | 841 |
| 185129093 | 54856 | 465152 |

Charge $s$ proper sections on the regular chart by
$$
 J_s(d)=\left\lceil4s(k+80)^3\Phi(d,8;d,7;32134,18005)\right\rceil
$$
using the [mixed degree](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
and the [dimension-three cylinder](differential-cuts.md#a-three-dimensional-component).
Here $6A\ge n$, $10(A-k)\ge n$, the starting levels are below
$k-2600$ and even the full charge is below the characteristic.
This branch costs at most
$J_9(52)+50=398871302299600688824029861386125362$.

## When the separant omits the third slot

Assume $S_{Y_3}=0$, which implies independence of $Y_3$ since its
degree is below the characteristic. First count isolated trajectories.
Work over $F(X)$ in coordinates $Y_0,\ldots,Y_3$ with $Y_4=P/S$.
Define
$$
 L_0=\partial_X+\sum_{i=0}^2(i+1)Y_{i+1}\partial_{Y_i},\quad
 R_0=L_0 S,\quad T=P_{Y_3},\quad
 \mathcal V=S L_0+4P\partial_{Y_3}.
$$
Then $\mathcal V S=SR_0$. The Taylor recurrence gives
$$
 c_{4+j}=N_j/S^{j+1},\quad N_0=P,\quad
 (j+5)N_{j+1}=(\mathcal V-(j+1)R_0)N_j.
$$
Take level-one caps $e=(d-1,4)$ on total degree and derivative
weight. Fix presentations with the following formal generators.

| Generator | Caps $(a_i,b_i)$ | Local weight |
|---|---|---:|
| $S$ | $(d-1,3)$ | 3 |
| $P$ | $(d,7)$ | 2 |
| $R_0$ | $(d-1,4)$ | 1 |
| $T$ | $(d-1,4)$ | 1 |

Charge every generator occurrence its full caps. Use
$\mathcal V P=S L_0P+4PT$ and
$\mathcal V U=S L_0U+4P U_{Y_3}$ for $U=R_0,T$.
Each replacement raises local weight by at least one, including
$S\mapsto SR_0$. Differentiating coefficients introduces $S$ or $P$.
The caps rise by at most $e$ because $L_0$ adds at most $(0,1)$ and
a surviving last derivative saves $(1,3)$. Thus $N_j$ has a fixed
presentation of weight at least $j+2$ within $(d,7)+je$.
The four numerators $Q_i$ for $j=k-4,\ldots,k-1$ fit level $k+1$
and have local weight at least $k-2$. At the targets they vanish
with independent differentials since clearing by a unit preserves
the Jacobian rank there. The coordinates distinguish trajectories
by the recurrence through degree $k-1$.

### An explicit endpoint for the deformation

Over an algebraic closure substitute $Y_i=\xi_i+Z_i^6$ with shifts
avoiding every target coordinate. Each target has $6^4$ simple
lifts. Scale the caps by six. At the other endpoint use generators
$$
 G_i^*=p_i(Z_0)\prod_{t\in J_i}(Z_1^6+tZ_2^3+t^2Z_3^2-t^3)
$$
where $J_i$ partition $1,\ldots,18$ into sizes $b_i=3,7,4,4$.
Choose $p_i$ of degree $6(a_i-b_i)$ with simple disjoint nonzero
roots. The caps fit since each plane factor costs at most $(6,6)$.
Choose one root of $p_i$ and one plane from each other group.
For distinct plane labels $a,b,c$ the intersection in the three
powers is
$$
 (Z_1^6,Z_2^3,Z_3^2)=(abc,-ab-ac-bc,a+b+c).
$$
All coordinates and the Vandermonde determinant are nonzero. A
fourth label cannot vanish since the plane residual up to sign is
$(t-a)(t-b)(t-c)$. The verifier checks all 816 triples. The power
maps give 36 simple lifts per choice. We thus have $6^4 M_d$
distinct simple common zeros, where
$$
 M_d=\frac16\sum_i(a_i-b_i)\prod_{j\ne i}b_j=(164d-812)/3 .
$$

Interpolate the four lifted generators linearly to these endpoints
in the fixed presentations, keeping coefficient polynomials fixed.
No derivative identities are used after deformation. As in
[finite-cover deformation](graded-volume.md#lifting-and-deforming),
the invertible Jacobians lift the simple zeros over the completed
parameter rings at the two endpoints. The lifts are algebraic over
the generic parameter field since they are smooth isolated points
of their systems. In a common algebraic closure the target lifts
and the common generator zeros remain disjoint by the moving $S$.

### Subtracting the base conditions

For total cap $a\ge b$ and weight cap $b$, the four-variable volume is
$$
 V(a,b)=\frac{b^3}{36}\left(a-\frac{11b}{24}\right).
$$
Indeed the positive coordinates form the simplex with weights $1,2,3$.
Integrate the available ordinate length $a-x_1-x_2-x_3$ there.
Write $V_d=24V(d-1,4)$.

Use [simultaneous jet interpolation](graded-bases.md#filtered-degree-and-the-subtraction)
at level $(k+1)r$ on the cover with bounded extra caps for fixed
separators. At each common generator zero the generators are local
parameters of weights $(3,2,1,1)$. Their monomials below weight
$(k-2)r$ fit the caps since each generator fits its weight times
level one. This gives $(k-2)^4r^4/(24\cdot6)+O(r^3)$ conditions
per base point. At each target take
$Q^\beta S^{(k-2)(r-|\beta|)}$ for $|\beta|<r$.
These fit the caps since $S$ fits level one, vanish to the required
weight at all base points, and give $r^4/24+O(r^3)$ ordinary jet
conditions per target. For each group use fixed separators equal
to one at the chosen point and zero at the others. They preserve
each chosen leading term and raise the order at all other points
of that group, giving triangular interpolation. Target sections
already vanish in the entire base quotient.

The ambient dimension has leading term $6^4 V_d(k+1)^4 r^4/24$.
Comparing and cancelling $6^4$ gives the isolated ceiling
$$
 I_d=\left\lceil V_d(k+1)^4-M_d(k-2)^4/6\right\rceil .
$$
This dominates $J_9(d)+d-2$ throughout the range. To count all
regular solutions on this branch, charge $E_f\le4$ by the uniform
first interval alone, which used no hypothesis on $B$. At $E_f>4$
the [saturated-contact theorem](saturated-contact.md) supplies the
four independent Taylor differentials. Its characteristic condition
holds since [primitivity](top-jet-contact.md#two-applications-and-the-formal-boundary)
gives $g_a\le d+7$ and hence $\Delta(H)+4<59A<p$ on this branch.
This proves the all-regular ceiling $I_d+J_1(d)$.

## Split products and replay

For the remaining product of [residual deletions](residual-deletions.md)
each word solves exactly one factor regularly with independent tail
differentials. The following counts use only the degree upper bounds
at each total weight and the weight cap 15. They also apply to a
smaller subproduct with the same upper bounds and hypotheses.

For weights $4\le w<7$ every factor is linear and the separant omits
$Y_3$. Use the same four-coordinate recurrence with level caps
$(a,b)=(\max(w+1,d)-1,w-3)$. The four numerators fit level $k+4$
since their caps are bounded by $(d,w)+(k-1)(a,b)$. Ordinary
interpolation just at the simple targets costs
$\lceil24V(a,b)(k+4)^4\rceil$. For weight seven below degree 13
use the [isolated graph bound](isolated-low.md#surviving-factors).
For higher degrees use $I_d$.

Enumerate nondecreasing weights from four to seven and all degrees
at least $\lceil w/4\rceil$ within the total cap. For one specified
weight-seven factor of degree at least 24 with a companion product,
enumerate companion weights $4\le w\le8$, degrees at least
$\lceil w/4\rceil$ and last degrees $1\le q\le\lfloor w/4\rfloor$
within the same total degree bounds. Charge the companion by the
maximum sum of isolated graph bounds over its degree partitions.

| Product family | Cases | Maximum isolated charge |
|---|---:|---:|
| One factor of weight at most seven | 217 | 138664327889409948728050986442255727520 |
| Two such factors | 8420 | 131888959512367203608083043535400292352 |
| Three such factors | 36237 | 69364471553646852978069202694777135040 |
| Weight seven of degree at least 24 with companions | 453 | 117679372320256219570075845123646975680 |

All charges are below $1750k^4$, which is below the residual
population requirement. Consequently an over-budget residual product
must have a constituent of weight at least eight and every weight-seven
constituent has degree at most 23.

The [verifier](../../../scripts/probes/fourth_order_lists/seven_linear.py)
returns the maximum isolated charge for $13\le d\le52$.
Run from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/seven_linear.py
