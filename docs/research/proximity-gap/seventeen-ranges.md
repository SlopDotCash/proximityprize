# Eight contact ranges for a degree-seventeen factor at half rate

At $A=722000000$ agreements, one primitive fourth-order equation $H$
irreducible over $F(X)$ with total jet degree 17, derivative weight 8
and degree one in $Y_4$ carries at most
**10673717648212172873668208086846590** distinct regular trajectories.
Use the [packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
with any positive finite width, one centre, any injective grid over
a prime field of size at least the BLS scalar prime, and
$$
 n=2^{30},\quad k=2^{29},\quad D=k-1,\quad
 \gamma=A-D+4=185129093,\quad \alpha=A/n.
$$
Trajectories have degree at most $D$. Regularity means the last partial
evaluates nontrivially. There is no Taylor independence hypothesis or
upper bound on the discounted degree $\Delta$ of $H$.

This excludes the whole product triple $(17,8,1)$ in
[residual deletions](residual-deletions.md), since every constituent
uses the last slot and the required population exceeds this bound.
It also bounds one such factor inside a larger product. The other
factors and the singular population require separate accounting.
This is a written proof with exact arithmetic checks.

## Deficit and variance

Choose any $A$ hits $I_f$ per trajectory. Write $g_a$ for the free
forward order at site $a$ and put
$$
 u_f=\Delta+\gamma-\sum_{a\in I_f}g_a.
$$
As in [the linear case](seventeen-linear.md), the last partial
has evaluated degree at most $\Delta-D+4$ and order at least $g_a-1$
at each hit, so $u_f\ge0$. Choose a shortest positive-slot monomial
of weight eight with nonzero coefficient $B(X,Y_0)$. Its length $r$
lies in $3,\ldots,8$ since at most one letter has weight four.
Exclude the at most $17-r\le14$ polynomial roots of $B$ once.

Take any distribution on the remaining trajectories. Let $p_a$ be
the probability of marking site $a$ and $V=\sum_a(p_a-\alpha)^2/n$.
Use the [Newton polygon argument](newton-half.md#primitive-groups)
with the [additional prices](newton-prices-half.md). Factor $B$
over the algebraic closure of the constants as content times
$\prod_i F_i^{\lambda_i}$, grouping primitive factors by multiplicity.
Set $d_i=\deg_{Y_0} F_i$, $E_i=\deg_{(1,D)} F_i-d_iD$.
Retain groups of degree at least two and write
$$
 m_0=\sum_{\rm retained}\lambda_i d_i,\qquad
 E=(17-r-\deg_{Y_0}B)D+\Delta+8-17D-\sum_{d_i=1}\lambda_i E_i .
$$
Remove the local charges of degree-one groups as there, obtaining
$g'_a$. Evaluation of each removed group costs at most $D+E_i$ per
trajectory before multiplication by its multiplicity. Hence
$$
 \sum_a p_a g'_a\ge (r+m_0-1)D+A-4+E-\mathbb E[u_f].
$$
The content degree plus the retained $\sum_i\lambda_i E_i$ is at
most $E$ by the weighted degree bound $\deg_{(1,D)}B\le\Delta-rD+8$.

For a row $(c,s,q,(z_{ij}),(b_i))$ of denominator $M=10^8$ let
$$
 C_\pi=cn+D\left(\sum_{i\le j} z_{ij}d_i(d_j-\mathbf1_{i=j})
                         +\sum_i b_i d_i\right)
$$
on the retained indices. The [local inequalities](newton-half.md#charges-and-dual-check)
use only the length, weight and last degree. The verifier retests them
for every retained partition of size at most $17-r$, using valuation
denominator $\operatorname{lcm}(1,\ldots,14)$, including the empty
partition. There are 303 rows and 218877 states. Summing the inequalities
with their height prices gives
$$
 M\sum_a p_a g'_a\le C_\pi+sA+qn(\alpha^2+V)+ME.
$$
Thus even with arbitrary excess the height cancels. Define
$$
 b_\pi=\left\lfloor (r+m_0-1)D+A-4-
       (C_\pi+sA+qn\alpha^2)/M\right\rfloor,\qquad
 G(v)=\min_\pi (b_\pi-qnv/M).
$$
Here the minimum includes every length and its own row prices.
We have $\mathbb E[u_f]\ge G(V)$. Since $q\ge0$, a range with
$u_f<U<G(V_0)$ forces $V>V_0$ for **every** distribution on it.

## Interpolation in each range

Use [triangular orders](triangular-contact.md#formula) with
reference order, weight, total degree, last exponent and grade caps
$$
 (m,W,v,c,C)=(24615,18023,33160,3342,116130).
$$
The grade is $3t+2x$ for total degree $t$ and positive-slot degree $x$.
Write $Z$ for the jet count, $P$ for the number of positive tuples
under the weight and last caps alone, and $R(m)$ for the local rank
bound. Let $Z_j$ count the support after subtracting $j$ times the
actual four degrees of $H$ from the caps. The grade drops by at
least 51 per step, so using 51 bounds $\sum_{j\ge1} Z_j$ by
$\mathcal L$ below. With $w$ the derivative weight, the counts are

| Quantity | Value |
|---|---:|
| $Z$ | 4602248056207014504 |
| $P$ | 182590749698843 |
| $R(m)$ | 29955857993521460565177 |
| $S=mAZ-\sum(Dt-w)-nR(m)$ | 167207076884133830689815577323 |
| $\mathcal L$ | 1672949465883929801013 |

For a nonempty range with $V_0>0$ take the minimum-norm $p$ in
the convex hull of its hit indicators. First variation gives
$\sum_{a\in I_f}(p_a-\alpha)\ge nV$. Set
$$
 l=\operatorname{round}(7Z/(9P))=19604,\qquad
 z_a=l\sqrt{V_0/V}(p_a-\alpha),\qquad m_a=\lfloor m+z_a\rfloor .
$$
These orders are nonnegative since $l\alpha<m$. Each chosen hit set
receives total order at least $B_*=(m-1)A+\lfloor nl V_0\rfloor$.
We have $\sum z_a=0$, $\sum z_a^2=nl^2V_0$ and
$\sum |z_a|\le nl/12$ since $144V_0\le1$. Thus the
[spaced order estimate](weighted-curvature.md#a-bound-on-slope-changes)
and monotonicity under rounding down give total rank at most
$nR(m)+T$, with $T=Pn(9l^2 V_0/14+3l/12)$. For the first range
use uniform order $m$, $B_*=mA$, $T=0$.

For lower endpoint $L$ put $\eta=\gamma-L>0$. At step $j$ the
orders $(m_a-jg_a)_+$ sum on each hit set to at least
$B_*-j(\Delta+\eta)$. Apply the
[signed quotient](tilted-sixteenth.md#signed-quotient) through the
first empty support. If no step gives a proper equation, sum the
reverse weak inequalities. The exact local ranks telescope, as do
the sums of $Dt-w$. The step cutoffs contribute
$B_*Z-(\Delta+\eta)\sum_{j\ge1} Z_j$ and the multiples restore
$\Delta\sum_{j\ge1} Z_j$. A proper cut therefore follows from
$$
 J=S+(B_*-mA)Z-T-\eta\mathcal L>0.
$$

Use half-open ranges $[L,U)$ with $U$ the preceding lower endpoint
and no upper bound on the first row. The two margins are rounded down.

| $L$ | $10^6 V_0$ | $G(V_0)-U$ | $J/(mZ)$ |
|---:|---:|---:|---:|
| 85190000 | 0 | — | 123 |
| 82740000 | 173 | 17204 | 100 |
| 78660000 | 314 | 6365 | 137 |
| 71880000 | 548 | 2421 | 65 |
| 60650000 | 936 | 10752 | 125 |
| 44690000 | 1487 | 20564 | 28 |
| 23990000 | 2202 | 10993 | 56 |
| 0 | 3129 | 6389 | 42145 |

## Population on the regular open set

Use the [dimension-three differential cut theorem](differential-cuts.md#the-count)
directly in the five jet coordinates with filtration pair $(16,5)$.
Write $z=Y_4$, $S_0=H_z$ and
$\mathcal P=\partial_X+\sum_{i<4}(i+1)Y_{i+1}\partial_{Y_i}$.
On $S_0\ne0$ set
$$
 \mathcal V=S_0\mathcal P-(\mathcal P H)\partial_z,\qquad
 \mathcal D=\mathcal V/S_0 .
$$
The chain rule gives the trajectory identity. The caps of $S_0$
and $\mathcal P H$ are $(16,4)$ and $(17,9)$, so $\mathcal V$
adds at most $(16,5)$. Since $S_0$ omits $z$,
$\mathcal D S_0=\mathcal P S_0$ also fits $(16,5)$.
In the recurrence $c_{i+1}=\mathcal D c_i/(i+1)$ from $c_i=Y_i$
through slot four, $S_0^j c_{4+j}$ fits $(1,4)+j(16,5)$ by induction.
Indeed the next numerator uses $\mathcal V$ of the previous one
minus $j$ times that numerator times $\mathcal D S_0$, divided by
$5+j$. For a prefix of length $a$ clear by $S_0^{\max(0,a-5)}$,
including the constant, to fit level $a$. The same bounds put a
numerator of $c_k$ in level $k$. This verifies the chart conditions
without adjoining a fifth derivative.

Each proper intersection on the open set has pure dimension three
if nonempty. Its cycle degree, including generic lengths, is at most
the [mixed degree](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
$$
 \Phi(16,5;17,8;v,W)=620795275/72 .
$$
Indeed the [two finite differences](filtered-incidence.md#initial-equations-and-the-exact-leading-term)
use the actual equation degrees at the interior filtration pair
$16>5>0$, and the coefficients in the auxiliary pair are positive.
Both equations fit levels below $k-2600$, $6A\ge n$,
$10(A-k)\ge n$ and $p>k+1300$. The degree bound times $(k+80)^3$
is below $p$. Taking its floor gives at most
$1334214706026521609208526010855822$ trajectories per range.
Eight such charges plus 14 recover the stated ceiling, below
$0.129k^4$.

Run the [verifier](../../../scripts/probes/fourth_order_lists/seventeen_ranges.py)
from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/seventeen_ranges.py
