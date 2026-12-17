# Eighth rate with a decreasing cap on positive derivative factors

Let $n=2^{30}$, $k=2^{27}$. On every injective grid over a prime field
$p\ge P_{\rm BLS}$, at every positive interleaving width, the list at
**310,710,852 agreements** with any centre has size at most
$\lfloor p/2^{128}\rfloor$. This gives **763,030,972 safe errors** and
a first failure of at least **763,030,973**, improving the
[finite Taylor graph bound](finite-taylor-graph.md) by 20,570 errors.
This is a computer-assisted written proof. The exact crossing remains open.

## Three stages of deletion

Use scalar packing and the [primary cylinder](primary-cylinder.md)
with $A=310710852$, $D=k-1$, $\gamma=A-D+4$ and multiplicity $\ell=26$.
The support columns give local order, derivative weight, total jet
degree, last degree and degree in the four positive-order slots together.

| Support | $m$ | $W$ | $v$ | $c$ | $x$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2400 | 2880 | 5522 | 456 | unrestricted |
| Early | 1200 | 1440 | 2784 | 228 | unrestricted |
| Middle | 120000 | 144360 | 278400 | 22200 | unrestricted |
| Final | 57800000 | 69671831 | 134096000 | 10887613 | 60298405 |

Write $Z,P,U,\rho$ for the monomial count, degree and weight moments
and local rank bound. For the primary these are
$$
 (510209070484123,\ 1707161448033727637,\
 1157658714956332212,\ 138820708860911807).
$$
The cutoff $L=\lfloor(DP+n\rho-U)/(Z-1)\rfloor+1=741243053171$
exceeds $Dv$, and $mA-L-25\gamma=50663404$. Thus the initial squarefree
product of common last-slot factors of multiplicity at least 26 has
caps $(212,110,17)$ in total degree $d$, weight $w$ and last degree $q$.

Use the [auxiliary comparison](eighth-cuts.md#interpolation) with the
[negative width correction](joint-quarter.md#a-correction-for-negative-coefficient-widths).
For each successful test remove one missed factor whenever the current
product dominates the tested triple coordinatewise, then restart.
A nonempty product has $4q\le w\le4d$.

* Early tests $(85,4,1),(7,25,1)$ leave $d\le84,w\le24$.
  The smaller margin is $205996720507136748238$.
* Middle tests $(6,22,1),(5,20,5)$ and the table below leave only
  $(28,18,3),(29,18,3)$ dominating $(28,18,3)$. Each row gives
  tested degrees at consecutive weights from the indicated start.
  The weakest of 27 margins is $15078976235223027278138118919746$
  at $(34,17,3)$.
* In those two remaining cases let $x(G)$ denote the positive-slot
  degree of the product. At $x(G)\le6$ stop and count the regular
  solutions directly as below. At $x(G)\ge7$ apply Final at $(28,18,3)$.
  Removing a factor drops $d,w,q$ by at least $1,4,1$, respectively.
  Hence Final occurs at most once and leaves $d\le28,w\le14,q\le2$.

| $q$ | First $w$ | Tested $d$ |
|---|---:|---|
| 1 | 16 | 73,57,46,38,32,28 |
| 2 | 15 | 65,50,39,32,27,23,13 |
| 3 | 14 | 75,55,42,34,30,24,21 |
| 4 | 16 | 41,33,27,23,13 |

## Small positive-slot degree

For a constituent $H$ of total degree $a\ge1$ and last degree $b\le3$,
use separate degrees in $Y_0$ and $(Y_1,\ldots,Y_4)$. The caps are
$(a,6)$ by additivity on products. Use the notation of the
[separant ladder](separant-ladder.md), with level direction $(a,6)$
and $P_i=(a,6-i)$ for $C_i=\partial_z^i H$, $z=Y_4$.
The operator $\mathcal P$ raises caps by at most $(0,1)$.
Thus $S=C_1$ fits $(a,5)$, $R=\mathcal PH$ fits $(a,7)$, and
$\mathcal A=S\mathcal P-R\partial_z$ raises levels by at most one.

Give $t_j=C_{j+1}R^j/S$ cost $j$ levels for $1\le j<b$ and set $t_b=0$.
In the ladder formula for $\mathcal A t_j$ both
$(\mathcal P C_{j+1})R^j$ and $C_{j+1}R^{j-1}\mathcal PR$ fit
$(j+1)(a,6)$, and $R_z,\mathcal PS$ fit one level.
The coefficient reductions still preserve caps since
$$
 P_{j+1}+(j-i+1)(a,7)+(i-1)(a,6)=P_i+j(a,6)
 \qquad(1\le i\le j).
$$
The numerators $S^j c_{4+j}$ start with $z$ and fit $j+1$ levels by
the same recurrence. To retain a prefix through $c_{r-1}$ multiply
all its terms and the constant by $S^{\max(0,r-5)}$. This costs
at most $r$ levels, and $c_k$ has a numerator at level at most $k$.

The coefficient dimension at caps $(u,v)$ is
$(u+1)\binom{v+4}{4}$ with normalized leading form $5uv^4$.
For the ladder rank comparison deform $C_0,\ldots,C_b$ independently
at caps $P_i$ after clearing denominators. The constant-rank multiple
space argument applies with generic ordinary degree $a+6$ for $C_0$.
Bihomogenize on $\mathbf P^1\times\mathbf P^4$. Each system is
generated everywhere, so generic successive forms cut properly or
give the empty set by incidence. The Koszul complex is exact in positive
homological degrees locally there. Twisting by both residual caps
sufficiently large kills higher cohomology of its terms and of the
quotient, giving the successive differences of the coefficient
dimension. Equivalently the positive homology of the polynomial complex
is supported on the irrelevant locus and vanishes at large cap pairs.
One can enlarge all levels by a fixed constant so even the smallest
residuals in the ladder sum meet these bounds.

Consequently the term of index $j$ in the normalized degree bound is
$$
 \frac{a}{j!}\sum_{\nu=1}^5\prod_{i\ne\nu} b_i,
 \qquad (b_1,\ldots,b_5)=(6,5,\ldots,6-j,6,\ldots,6),
$$
by polarization of $5uv^4$ with the first $j+1$ directions $P_i$
and all remaining directions $(a,6)$. The factorial is the ladder
sum over fraction monomials of largest index $j$. Summing from
$j=0$ through $b-1$ costs at most $14148a$, including $b=1$.
The [differential cuts](differential-cuts.md) therefore cost at most
$14148d(k+260)^4$ over all constituents. The numerical check rounds
the level up to $k+1000$.

## Decreasing the cap

The exact [clipped quotient](clipped-rank.md#quotients) loses
$j x(G)$ in the cap on positive-slot degree after $j$ divisions.
Indeed the top homogeneous parts for this grading multiply in a
domain. At each step both widths in the telescoping comparison use
the same quotient support. Their difference is nonnegative at every
monomial. Thus when $x(G)\ge7$ we may enlarge that support to
$x_j=x-7j$ for the loss calculation. Using $d=28$ also enlarges
the support and can only increase the width difference, which is
a nondecreasing function of the translated cutoff. The original
rank and the initial surplus still use $x$. The weight and last
degree alone give only $x(G)\ge\lceil(w-q)/3\rceil=5$ here.

Compute Final by [clipped rank](clipped-rank.md) with cut $(0,1,x)$.
In the [Gaussian sums](eighth-cuts.md#summing-the-large-support)
use length $\min(t,x)$ at degree $t$. Above the break the length
is constant, leaving only constant or unit-step progressions.
Apply the cut in both Brion polytopes. The resulting counts are
$$
\begin{aligned}
 Z&=4203380711370852697664712199436491397,\\
 P&=341272320306957327238760479812628654339593117,\\
 U&=230698225003198604795195209543430168998437834,\\
 \rho&=27184596746592944131033759552108624671529001.
\end{aligned}
$$

At $1\le j\le\lfloor c/3\rfloor$ put
$$
 h=W+1-18j,\quad r=c+1-3j,\quad L_j=mA+W-j(28D+\gamma).
$$
Endpoint checks give $h>4r>0$, $2x_j\ge h-1$ and
$D(h-1)\le L_j\le L_j+\gamma\le D(v-28j)$.
Begin with the uncut positive-slot count and number-of-parts moment
$F(h)-F(h-4r)$ and $X_0(h)-X_0(h-4r)-rF(h-4r)$ of the Gaussian sums.
For an omitted monomial write its length as $x_j+1+l$, and its
multiplicities in slots two through four as $u,v',s$. Then
$$
 l+u+2v'+3s<h-x_j-1,\qquad s<r.
$$
The slot-one multiplicity is automatically nonnegative since
$u+v'+s\le h-x_j-2\le x_j$. Let $T(H)$ count nonnegative tuples
satisfying the first inequality at threshold $H$ without the bound
on $s$, and $T_1(H)=\sum_{i=1}^{H-1}T(i)$, the moment of $l$.
Use zero for nonpositive arguments. At $H=h-x_j-1$ subtract
$$
 \Delta T,\qquad (x_j+1)\Delta T+\Delta T_1,\qquad
 \Delta T=T(H)-T(H-3r)
$$
respectively, defining $\Delta T_1$ likewise. Denote the results
by $Z_j,X_j$. At $j=0$ the same $Z_0$ counts the monomials per
degree for the negative-width correction, since
$i=\lfloor(mA+W)/D\rfloor+1>W$.

As in eighth cuts, integrate the prefix $(t+1)Z_j-X_j$ at
$t=\lfloor(L_j+u)/D\rfloor$ for $0\le u\le\gamma$.
The loss lies between $U_j-\gamma Z_j$ and $U_j$ where
$$
 U_j=\gamma\left[(1+(L_j+\gamma/2)/D)Z_j-X_j\right].
$$
The new partition weights $(1,1,2,3)$ give period dividing six
and degrees at most four for $T$ and five for $T_1$ by their
generating functions. Split where $H$ or $H-3r$ changes sign.
On each residue modulo twelve the two bounds have degree at most
five and sum by Newton differences. Subtracting the upper loss
from $mAZ-DP+U-n\rho+Z_0\sum_{t=i}^v(Dt-mA-W)$ gives
$$
 \frac{25573323315097892237635587186038317241670589465362426}{134217727}>0.
$$
At $A-1$ the upper margin is
$-789050178512725971724691969821828457601133074489555/19173961$.
Keeping $x_j=x$ also fails at $A$. Both failures concern this
specific test only.

## Population and characteristic

Use $K_2,P_1,J$ from [eighth cuts](eighth-cuts.md#total-population)
at the new $A$. For each terminal triple the total is bounded by
$$
\begin{aligned}
 &V_4(5522,2880)K_2+P_1(424-2d,221-2w)+P_1(212,110)\\
 &+J_{\rm Early}(212-d,110-w)+J_{\rm Middle}(84-d,24-w)\\
 &+\mathbf1_{\{d\le28,\ w\le14,\ q\le2\}}J_{\rm Final}(29-d,18-w)
 +T(d,w,q).
\end{aligned}
$$
Each deletion stage pays for at most its starting caps less the
terminal degrees. The first line covers the outside and initial
singular populations. The verifier checks 159,548 cofactor inequalities
through $d=84,w=21$. For ordinary terminals $T$ maximizes the sum over
all feasible partitions using the [finite Taylor graph choices](finite-taylor-graph.md#eighth-rate-certificate)
on each constituent, including the linear and ordinary degree alternatives.
The empty product costs zero. In the two small positive-slot cases
use the separate bound above.

Here $6A\ge n$, $7(A-k)\ge n$, $k>10^4$ and the largest starting cap
including twice the primary caps is $134096000<k-2600$.
The characteristic exceeds $k+1300$, $L+4$, all $mA+W$ and
$10kv$ on these supports. All selected graph degree and starting
cycle charges with their cut multipliers are below $10^{44}<p$,
before applying target counts. Thus the derivative and generic
length hypotheses hold.

| Maximizer by last degree | Rounded ceiling |
|---|---:|
| $(0,0,0)$ | 23594018630366803530678313263391054682 |
| $(72,16,1)$ | 150830177847327874594291796389863357151 |
| $(49,16,2)$ | 152068056074244234973990744986365610877 |
| $(23,19,3)$ | 152486489526409081045222835030309918675 |
| $(32,17,4)$ | 150957150848771056176660210812682792526 |

The separate cases at $d=28,29$ have ceilings
$129709630187839595811602104895391131892$ and
$134294267559387703780872258477044930743$. The overall maximum
leaves $1608698095549575383599319496591605810$ below the minimum
sponsor budget. Run the [verifier](../../../scripts/probes/fourth_order_lists/decreasing_cap.py)
with assertions enabled for 18 direct controls, 2,557 ordinary
terminals and the two separate cases.

~~~sh
python3 -B scripts/probes/fourth_order_lists/decreasing_cap.py
~~~
