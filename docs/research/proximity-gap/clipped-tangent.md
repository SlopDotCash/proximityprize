# Clipped tangent interpolation at quarter rate

Let $n=2^{30}$ and $k=2^{28}$. On every injective length-$n$ grid over
a prime field of order $p\ge P_{\rm BLS}$ as in
[coupled incidence](coupled-incidence.md), at every positive interleaving
width, each received word has at most $\lfloor p/2^{128}\rfloor$ codewords
with at least **475,514,980** joint agreements. This covers **598,226,844**
errors and puts the first failing error count at **598,226,845 or higher**.
The gain over [graded tilt](graded-tilt.md) is 11,113 errors. This is a
computer-assisted written proof. The exact first failure remains open.

The proof forces order three on factors deleted early. This leaves room
for a linear factor of degree sixteen and weight eight at the end. A
large auxiliary handles the hardest quadratic case. That auxiliary can
only cost us when the surviving weight is small.

## Supports and initial product

Pack the interleaving rows over $F=\mathbb F_p(z)$ using powers of the
indeterminate $z$. Joint agreement is scalar agreement and distinct
messages stay distinct. Write
$$
 A=475514980,\quad D=k-1,\quad B=kn/A,\quad
 \delta=A-D,\quad \gamma=\delta+4,\quad \theta=2\gamma-1.
$$
Use the jet variables $Y_0,\ldots,Y_4$ for the first five Hasse
coefficients. A monomial has total jet degree $t$, derivative weight
$a$ with weights $0,1,2,3,4$, last exponent $r_4$, and degree $x$
in $Y_1,\ldots,Y_4$. The supports have caps
$(t,a,r_4,t+4x)\le(v,W,c,C)$ and local order $m$.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2310 | 2264 | 4058 | 416 | 11180 |
| Early | 12500 | 12000 | 22142 | 1688 | 60500 |
| Late linear | 60000 | 58200 | 106285 | 10140 | 290400 |
| Late higher | 29000 | 27811 | 51371 | 3552 | 140438 |
| Isolated quadratic | 320000 | 306880 | 566858 | 39200 | 1549664 |

Write $Z,P,U$ for the jet count and sums of $t,a$, and $R$ for the
all-powers rank per site from [clipped rank](clipped-rank.md).
For the primary row use subscript 4, multiplicity $\ell=44$ and power
parameter $b=46$. The primary cutoff and rank margin are
$$
\begin{aligned}
 L_4&=m_4 A-(\ell-1)\delta=1089535184225,\\
 L_4-Dv_4&=224107835,\\
 L_4(Z_4-1)-DP_4-nR_4&=370980280900913323098.
\end{aligned}
$$
This verifies [the primary conditions (3)](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
The characteristic exceeds the support indices, $\ell(10v_4+bW_4)$,
$3(k+1)(\lfloor v_4/\ell\rfloor+1)$ and the tangent order.

Form the squarefree product of all primitive irreducibles involving
$Y_4$ whose minimum multiplicity in the nonzero primary kernel members
is at least $\ell$. Factor over $F(X)$ and clear contents over $F[X]$.
Let $G$ be this product or any product remaining after deletions.
By Gauss's lemma $G^\ell$ divides every primary kernel member in the
polynomial ring. Write $d,w,q,\mu$ for the maxima on $G$ of the four
monomial degrees above and $\Delta=\Delta_*(G)$ for the maximum of
$\deg_X+Dt-a$. These five degrees are additive on products since their
leading forms multiply. Thus
$$
 (d,w,q,\mu,\Delta)\le(d_0,w_0,q_0,u_0,M)
 =\left(\left\lfloor\frac{v_4}\ell\right\rfloor,
 \left\lfloor\frac{W_4}\ell\right\rfloor,
 \left\lfloor\frac{c_4}\ell\right\rfloor,
 \left\lfloor\frac{C_4}\ell\right\rfloor,
 \left\lfloor\frac{L_4-1}\ell\right\rfloor\right)
 =(92,51,9,254,24762163277).
$$
Here the primary cutoff with degree $\deg_X+Dt$ also bounds
$\Delta_*$. Set aside trajectories outside the initial product or
singular on it as counted below. Each other trajectory solves exactly
one factor and is regular there. We delete one factor at a time by
finding an equation vanishing on the retained trajectories and missing
that factor as a divisor. We charge its trajectories at deletion.

## Quotient losses and the tangent refund

For each auxiliary $v=\lfloor mA/D\rfloor$. Start with the surplus
$\Sigma=mAZ-DP+U-nR$. Let $g_s$ be the local order of $G$ at site
$s$ under the [forward substitution](tangent-caps.md#1-setup-and-ordered-tangents).
Use an allowance $\eta$ such that on every retained trajectory the
sum over any $A$ hits is at most $\Delta+\eta$. The ordinary choice
is $\gamma$, by the separant bound. Suppose
$\Delta+w\ge Dd+e$ and $\mu\ge\mu_0$. Ordinarily $e=0,\ \mu_0=d$.
By the [graded quotient comparison](graded-tilt.md#the-quotient-test),
the ordinary loss $\mathcal L$ sums
$$
 (u+\eta)_+-u_+,\qquad u=mA+W-i(Dd+e+\eta)-Dt
$$
over $i\ge1$ and jets with
$(t,a,r_4,t+4x)\le(v-id,W-iw,c-iq,C-i\mu_0)$.
A positive $\Sigma-\mathcal L$ suffices for ordinary deletion.
At fixed allowance this loss cannot increase when the caps shrink and
$Dd+e$ increases.

In the early phase use $\eta=\gamma$ and $h=2$. Apply the
[ordered tangent argument](tangent-caps.md#1-setup-and-ordered-tangents)
with strict cutoffs
$$
 L_i=mA-h(\Delta+\theta)-(i-h)_+(\Delta+\gamma)
$$
and local thresholds $(m-ig_s)_+$. The operators
$G_{Y_4}\partial_{Y_j}-G_{Y_j}\partial_{Y_4}$ for $0\le j\le3$
preserve multiples of $G$. The local order bound for a composition
of length $l\le h$ is $m+(l-i)g_s-2l$ after descending over index
sums. The degree increment per operator is at most $\Delta-2D+7$.
These cutoffs therefore force vanishing of every ordered composition
through length two, including length zero. On the regular chart the
operators are the four implicit derivatives times a unit. The
restriction of the equation to the omitted factor has order at least
three. The [intersection cycle with multiplicities](tangent-caps.md#3-keeping-the-multiplicity-during-incidence)
then permits division of its deletion charge by three.

For the dimension comparison use the **actual** four reduced degrees
at each step. Multiplication by $G$ injects the next local image into
the present one by additivity of orders. The intermediate local ranks
cancel as in [the signed comparison (4)](tangent-caps.md#2-the-cost-of-forcing-the-derivatives).
The initial cutoff costs at most $h(\Delta+\theta)Z$. For $1\le j\le h$
the multiplier cutoff is $L_0-\Delta$ and the next source cutoff is
$L_0$. Their width difference on a reduced jet is
$-\min(\Delta,(L_0-Dt+a)_+)$. For a guaranteed subset put
$$
 b_*=\left\lfloor\frac{mA-h(M+\theta)-M}{D}\right\rfloor=21863.
$$
Count $Z_j^-$ using caps
$$
 \big(\min(v-jd_0,b_*,C-ju_0),\ W-jw_0,\ c-jq_0,\ C-ju_0\big).
$$
Every such jet lies in the actual reduced support and has width at
least $M$, so it refunds all of $\Delta$. For $j>h$ the width
differences are nonnegative and bounded by the ordinary loss since
$L_j\le mA-j(\Delta+\gamma)$. We may include its first $h$ terms too.
Collecting the coefficient of $\Delta$ gives the sufficient test
$$
 \Sigma>\mathcal L+h\theta Z+M\sum_{j=1}^h(Z-Z_j^-).
$$
Indeed the coefficient $\sum_j(Z-Z_j^-)$ is nonnegative, so only
here do we replace $\Delta$ by $M$. The two counts are
$574819950596657605$ and $565646702381984633$. The penalty beyond
$\mathcal L$ is $1655386023941615788474895322$.

## Which products to delete

Use one support for each whole quotient chain, chosen from the current
product. For $q=1$ stay early if $d\ge32$ or $w\ge12$. For $q\ge2$
stay early if $d\ge19$ or $w\ge11$. Since $4q\le w\le3d+q\le4d$,
four ordinary degree tests with the penalty cover the early region,
$$
 (32,4,1),\quad(4,12,1),\quad(19,8,2),\quad(3,11,2).
$$
Late products have $q=1$ or $2$. A late quadratic product has
$d\le18,w\le10$, so deleting one factor keeps the product late even
if $q$ drops to one.

For $q=1$ the allowed final degrees at weights four through ten are
$28,25,23,20,16,10,4$. Use the late linear support with ordinary tests
one degree higher at each weight and at $(4,11,1)$. Weight eleven
forces $d\ge4$ since $w\le3d+1$.

For $q=2$ only weights eight through ten occur. Use the following rules.

* At weight eight, if $d\le11$ or $\mu\le19$, the nonzero coefficient
  $[Y_4^2]G$ lies in $F[X,Y_0]$ with $Y_0$ degree at most nine.
  Indeed $Y_0^jY_4^2$ has degrees $j+2$ and $j+10$ in the total and
  graded bounds. By [the frequency argument](graded-tilt.md#quarter-rate),
  the late higher test at $(2,8,2)$ uses allowance
  $2\delta-n/2+\lfloor\sqrt{n^2-4n\delta+4}/2\rfloor+8=133959977$
  after setting aside at most $n^2$ words.
* At weight eight with $d\ge12$ and $\mu\ge20$ use the isolated
  support at $(12,8,2)$ with $\mu_0=20$. Apply the thresholds
  $200,1600,12000,40000,180000,650000,2300000,7500000,16000000$.
* At weight nine allow final degree three or four. For $d\ge5$
  use the late higher support at $(5,9,2)$ with threshold $15000000$.
* At weight ten use the ordinary late higher test at $(3,10,2)$.

For the threshold rules first reserve trajectories annihilating
$G_{Y_4Y_4}$. This nonzero polynomial has at most $d-2$ polynomial
roots in weight eight. In weight nine it is linear or constant in
$Y_1$ over $F[X,Y_0]$. The [first-order exceptional count](shared-contact.md#exceptional-trajectories-of-c)
bounds the cost by $d+2dkn/A<n^2$. Thus one may charge these words
separately and keep the original auxiliary degree caps.

By [shared contact](shared-contact.md#multiple-thresholds-for-one-product),
if any retained trajectory exceeds $\Delta+\gamma-u$ on some $A$
hits then the common degree satisfies
$$
 \Delta\ge T(u)=D-4+4(A-u)+5(D-4-u)_+.
$$
At the first failed threshold $u$ use allowance $\gamma-u_{\rm prev}$
with previous threshold initially zero and $e=\max(0,T(u)+w-Dd)$.
If none fails use the last reduced allowance and $e=0$. These branches
use the same reserved set. At fixed weight the quantity
$Dd+e=\max(Dd,T(u)+w)$ is nondecreasing in $d$. This justifies using
the boundary degree even in a branch with positive excess.

| Support | Tests | Smallest surplus after losses and penalties |
|---|---:|---:|
| Early | 4 | 512074886817610122549898731 |
| Late linear | 8 | 1299876262213325105278884606455 |
| Late higher | 4 | 45662449885697095278307978344 |
| Isolated quadratic | 10 | 992238802332649025838997238694 |

## Joint incidence charge

Let $r$ be the weight of the initial squarefree product and $(d,w,q)$
the final degrees, all zero for the empty product. Use the
[conditional outside count](conditional-eighth.md#weight-left-for-words-outside-the-exceptional-product).
Divide every primary kernel member by the common exceptional factors
raised to their full minimum multiplicities. The divisor is a unit at
jets off the product, so the quotient family retains local multiplicity
there. Division preserves independence over $F(X)$ and no factor
involving $Y_4$ retains common multiplicity $\ell$. The remaining
weight cap may be taken to be $W'=\max(4\ell,W_4-\ell r)$. As
$\ell^3\le54(\ell-3)^2$, the [single-copy estimate](terminal-caps.md#paying-for-each-possible-final-product)
bounds these words by $C_{\rm off}(W')/2$ using (2) of coupled
incidence. The verifier checks the pinned estimate at each $W'$.

For the [initial singular points](conditional-eighth.md#singular-points-on-the-exceptional-product)
the product and its separant are coprime since all factors involve
$Y_4$ and have degrees below the characteristic. This also covers
points on multiple factors. With $E=d_0-1$ and $F_*=w_0-4$ we have
$1\le F_*\le E$ and $36E\ge25F_*$. Use the charge
$$
 C_{\rm sing}=\Phi_4(E,F_*;(d_0,w_0),(E,F_*))
                  \sum_{j=0}^3(2B)^j.
$$
The empty product contributes no singular points. Reserve
$2(w_0+1)n^2$ for frequency and derivative exceptions since each
deletion consumes at least four weight units.

Use $J(s,t;v,W)$ from [coupled incidence (27)](coupled-incidence.md#6-couple-deletion-to-the-product-that-remains)
for factors deleted with aggregate degree and weight bounded by
$(s,t)$ and individual auxiliary caps $(v,W)$. In every application
$s\ge t$ so the mixed coefficients are nonnegative. For $t<4$
there is no deletion. Use the three bounds
$$
\begin{aligned}
 J_e&=J(\max(d_0-d,r-w),r-w;22142,12000)/3,\\
 J_h&=J(\max(0,18-d,10-w),(10-w)_+;566858,306880),\\
 J_l&=\mathbf1_{q=0}J(31,11;106285,58200).
\end{aligned}
$$
Indeed early deletions fit the difference between the initial and
final degrees, and carry the order-three discount. Starting from the
first late quadratic product we can spend at most $(18-d,10-w)$.
The isolated support dominates both higher auxiliary degree pairs.
In particular $J_h=0$ for $w\ge7$. A last-degree-one product contains
a single factor, so its deletion is possible only with empty final
product.

Use the [terminal multipliers (23) and (25)](coupled-incidence.md)
for the remaining regular solutions. Write $M_A=0$ in the empty
case and use (23) for a linear product. For a quadratic product take
the maximum of (25) and the sum of (23) over each possible split into
two linear factors with $w_i\ge4$ and $w_i\le4d_i$. We include every
integer degree through each terminal cap subject to $4d\ge w$.
For each triple enumerate $w\le r\le51$, skipping $0<r-w<4$.
The ceiling of the maximum of
$$
 C_{\rm off}(W')/2+C_{\rm sing}+2(w_0+1)n^2
 +B^3(J_e+J_h+J_l)+B^4 M_A
$$
over 121 terminal triples and 5,202 joint cases occurs at
$(d,w,q,r)=(16,8,1,51)$ and is
$$
 153698834098391451799802590706391422960
 <154095187621958656428822154526901524485
 =\lfloor P_{\rm BLS}/2^{128}\rfloor .
$$
Removing the tangent discount at that cell raises the ceiling to
$165070436800000237327580859505136367807$, above budget.

## Reproduction

Run the [verifier](../../../scripts/probes/fourth_order_lists/clipped_tangent.py)
from the repository root with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/clipped_tangent.py
~~~

The JSON includes recomputed moments, ranks, refund counts, all 26
loss tests and the maximum charge. At $A-1$ the first isolated
threshold on the same support gives margin
$-979043192567913251378428851900$. This is a failure of the sufficient
test only. The verifier checks arithmetic and relies on the written
rank and incidence arguments above.
