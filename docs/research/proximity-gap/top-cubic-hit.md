# A content bound for the weight-thirteen cubics

Use the packed scalar setting of [tilted quarter](tilted-quarter.md),
$n=2^{30}$, $k=2^{28}$, $D=k-1$, and any integer
$A_0=474220000\le A\le474400000=A_1$. Let $G$ be a primitive
irreducible fourth-order equation of total jet degree $d=9$ or $10$,
derivative weight $13$, and last degree three. Its **regular**
degree-at-most-$D$ polynomial solutions with at least $A$ hits have
population below $8\cdot10^{33}$. This is a local replacement for two
terminal comparisons. It requires no constraint on the excess degree
or the multiplicities of the factors of a top coefficient.

## A bound valid at other weights and rates

Write $w$ for the derivative weight, $q$ for the last degree and
$\Delta$ for the degree with weights one on $X$ and $D-i$ on $Y_i$.
Put
$$
 h=\max(\lceil w/4\rceil,\lceil(w-q)/3\rceil),\qquad
 e=\Delta+w-dD\ge0.
$$
Take any nonzero coefficient $B(X,Y_0)$ of a positive-slot monomial
of weight $w$ and length $r$. Put $\deg_{Y_0}B=d-r-\delta$ and let
$b_a$ be the order at $X=a$ of its content in $X$. The coefficient
of its highest ordinate power has degree at most
$\delta D+e$, so $\sum_a b_a\le\delta D+e$.

After translation to the received point $(a,y_a)$ there is a nonzero
term $T^{b_a}V^j$ with $j\le d-r-\delta$ in $B(a+T,y_a+V)$.
The [top-weight bound](top-jet-contact.md) gives forward order
$g_a\le r-h+2b_a+j$. Also $g_a\le r+b_a+j$. Indeed in that
homogeneous group the unchanged positive-slot output of weight $w$
cannot receive a contribution by lowering any slot, since that
would require input weight above $w$. Consequently
$$
 g_a\le d-h-\delta+b_a+\min(b_a,h).
$$
Choose $A>D$ hits per word and let $p_a$ be the hit probabilities
under any distribution on these words. If $\sum p_a^2\le Qn$ then
$$
 \sum_a p_ag_a\le
 (d-h)A+e-\delta(A-D)+
 \frac h2\left(A-\frac n2+\sqrt{n(Qn-A+n/4)}\right).             \tag{1}
$$
In fact $(p-1)b+p\min(b,h)\le h(2p-1)_+$ for $0\le p\le1$
by splitting at $b=h$. Sum this inequality and apply
Cauchy–Schwarz to $\sum|p_a-1/2|$.

## Two sublists

Take $Q=1961/10000$, $U=20000000$ and $\gamma=A-D+4$.
In the first sublist place all words admitting a choice of $A$ hits
with $\sum_{I_f}g_a\ge\Delta+\gamma-U$, and fix such a choice.
Here $h=4$ and
$\Delta+\gamma-U=(d-1)D+A-9+e-U$. For a distribution of moment
at most $Qn$, (1) contradicts this lower bound because
$$
 9D-5A_1-9-U >
 2\left(A_1-n/2+\sqrt{n(Qn-A_0+n/4)}\right).
$$
The worst degree is ten since increasing $d$ by one reduces the
gap by $A-D$. Thus every distribution on this sublist has moment
above $Qn$. Each word in the complement has a strict upper bound
$\Delta+\gamma-U$ on every choice of $A$ hits.

Use the [common order construction and quotient argument](graded-hit-orders.md)
on each nonempty sublist separately. Both use
$(m,W,v,c,C)=(10000,9748,17667,1390,48220)$ for order, weight,
total degree, last degree and $t+4x$ cap. In the first comparison
use the minimum-norm construction with scale $13417$ and
$V_0=Q-(A_1/n)^2$. The rank slope jump bound is $15182652780457$.
The allowance is $A_1-D+4$ by the regular separant inequality.
In the complement use uniform orders and subtract $U$ from that
allowance.

For the quotient loss replace the last-slot condition there by
$r_4+3j\le c$ at step $j$. The reduction in $t+4x$ is at least
20 since a weight-thirteen monomial has at least four positive
slots. Count positive widths with $d=9$ for both degrees, since
increasing the total degree only shrinks the region. The slopes
are lower bounds for the respective allowances divided by $D$.

| Sublists | Cutoff | Slope | Surplus minus loss rounded down |
|---|---:|---:|---:|
| High contact | 4754628028478 | $3/4$ | 913069860337534588330977006 |
| Complement | 4742200000000 | $2/3$ | 239655889084366532024628124 |

Both comparisons therefore give equations vanishing on their
respective sublists and coprime to $G$ over the function field.
Charge two [proper cuts](differential-cuts.md) in filtration
$(14,14)$ using the mixed degree of $(d,13)$ and $(17667,9748)$.
At degree ten their summed ceiling is
$7843230459186454709547612168781824$.

If a squarefree product of factors of positive last degree has
the indicated triple and splits, use the separate
[graph partition bound](tilted-quarter.md). There is a last-linear
factor of weight four or five and a remaining product of last
degree two. Maximizing over the additive splits gives a regular
population below $16\cdot10^{36}$ in either degree. In a schedule
the singular, outside and prior deletion charges remain separate.

The [exact verifier](../../../scripts/probes/fourth_order_lists/top_cubic_hit.py)
checks the interval, both quotient margins and the two alternatives.
Run `python3 -B scripts/probes/fourth_order_lists/top_cubic_hit.py`.
