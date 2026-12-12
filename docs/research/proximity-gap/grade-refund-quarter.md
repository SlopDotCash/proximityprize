# A width refund for the quarter-rate stopped comparison

Let $n=2^{30}$, $k=2^{28}$ and $D=k-1$. For any injective grid
over a prime field $p\ge P_{\rm BLS}$, any positive interleaving
width and any fixed centre, at most $\lfloor p/2^{128}\rfloor$
messages agree on at least **474,080,854 sites**. Thus **599,660,970
errors** are safe and first failure is at least **599,660,971**.
This gains 15,646 errors over the [priced comparison](priced-quarter.md).
The proof is computer-assisted and written. The exact crossing
and end-to-end Lean verification remain open.

Use $A=474080854$, $\gamma=A-D+4=205645403$ and the
[multiplicity-29 framework](twenty-nine-quarter.md), including
scalar packing, the primary cylinder and the Taylor graph charges.
For a jet monomial write $t$ for total degree, $x$ for positive-slot
degree, $p'$ for derivative weight and $r$ for last-slot degree.
The support parameters $(m,W,v,c,C)$ specify contact order and caps
on $p',t,r,t+4x$ in that order. An ungraded support omits $C$.

## Keep the actual grade of the quadratic

For a retained irreducible equation $G$ with degrees $(d,w,q)$ in
$t,p',r$ and discounted degree $\Delta$, put
$$
 X=\Delta+\gamma+w=dD+\gamma+e,\qquad e\ge0.
$$
At a site $a$ write $g_a$ for the forward order. By the
[separant estimate](refined-eighth.md#signed-comparison-with-a-variable-initial-order)
$\sum_{a\in I}g_a\le X-w$ on any $A$ marked hits of a regular
trajectory. As in [stopping the quotient](stopped-quotient.md),
primitivity gives $0\le g_a\le d+w$ even away from those hits.

For $(24,12,2)$ and $0\le e\le E=55000000$ use
$$
 (m,W,v,c,C)=(12000000,12060000,21193791,2050000,57864000),
 \qquad J=100000.
$$
The actual grade $\mu=\max_G(t+4x)$ lies between 24 and 72 since
$x\le p'$. It is additive by multiplying highest graded parts over
a domain. At step $j$ use the exact caps
$(W-12j,v-24j,c-2j,C-\mu j)$, orders and cutoffs
$$
 M_{ja}=(13854000-(132000+j)g_a)_+,\qquad
 L_j=13854000A-(132000+j)(X-12).
$$
Thus $\sum_I M_{ja}\ge L_j$ and $M_{j+1,a}=(M_{ja}-g_a)_+$.
These are the inputs for the [signed inequality](stopped-quotient.md#the-signed-inequality).
In particular multiplication by $G$ maps the next enlarged local
image injectively into the current one. Keeping the same actual
$\mu$ throughout ensures that the intermediate ranks cancel.

## Subtracting excluded ordinate powers

The width loss at step $j=1,\ldots,J$ compares the step-$j$ widths
at cutoffs $L_j+\gamma$ and $L_j$. A monomial costs at most $\gamma$
and only contributes if
$$
 Dt\le L_j+\gamma-1+p'\le F_j(e)=L_0+W+\gamma-1-jX .
$$
Fix a positive tuple $(i,k',a,r)$ with $x=i+k'+a+r$,
$p'=i+2k'+3a+4r\le W-12j$ and $r\le c-2j$. The old affine estimate
drops the total and grade caps and charges
$\gamma(1+F_j(e)/D-x)$. Indeed $t$ ranges from $x$ to at most
$\lfloor F_j(e)/D\rfloor$, and $F_j(e)\ge D(W-12j)$ by checking
both step endpoints at the two excess endpoints.

Since $\gamma+E<D$, a common integral lower bound on $F_j(e)/D$ is
$$
 f_j=\left\lfloor\frac{L_0(E)+W+\gamma-1}{D}\right\rfloor-25j .
$$
All integer degrees $x\le t\le f_j$ are included in the relaxed
charge. Those with $t+4x>C-j\mu$ cannot contribute to the actual
loss. Their number is
$$
 \rho_j(x,\mu)=\max(0,\min(f_j-C+j\mu+4x,\ f_j+1-x)).
$$
The second term covers a tuple for which no ordinate power survives.
Each such exclusion saves $\gamma$ in the estimate. This subtraction
is taken only once, even if the same term also violates the total cap.
With $\mathcal L_J$ the original affine sum, the resulting upper
bound on the loss is $\mathcal L_J-\mathcal R_\mu$, where
$$
 \mathcal R_\mu=\gamma\sum_{j=1}^J\sum_{i,k',a,r}\rho_j(x,\mu).
$$
The verifier counts integer $(j,i,k',a,r,y)$ subject to the preceding
tuple constraints and $1\le y\le f_j-C+j\mu+4x$, $y\le f_j+1-x$.
It additionally imposes $y\le v$, which can only reduce the refund.

## Terminal ranks and controls

Write $Z,P,U$ for the source monomial count and sums of total
degree and weight. Use the enlarged terminal dimension
$$
 \mathcal T_\mu(e)=\sum(L_0+W-JX-Dt)_+
$$
with the terminal weight, last and grade caps. Dropping the total
cap and replacing the weight by $W-Jw$ give an upper bound.
The signed source dimension is a lower bound. Thus it suffices to check
$$
\begin{aligned}
0<{}&\min_{e\in\{0,E\}}\big[
 L_0Z-DP+U-\mathcal L_J+\mathcal R_\mu-\mathcal T_\mu(e)\big]\\
 &+n\min_{0\le g\le36}\big[
 R_{J,\mu}(13854000-232000g)-R_0(13854000-132000g)\big].
\end{aligned}
$$
The endpoint minimum suffices since the terminal positive-part sum
is convex, the refund is constant, and the other global terms are
affine in $e$. The local ranks are [triangular counts](triangular-contact.md)
with the total cap retained. For speed one may first lower bound the
terminal rank by using the smaller support of grade $C-72J$, returning
to the actual cap if needed. We use exact graded source ranks throughout.

All 49 grades and 37 integer orders pass. The least certified floor
after division by $mZ$ is 608 at $\mu=65,g=14$. Recounting both ranks
via [Taylor bands](compressed-contact.md) gives
1181330595326580124318633421997909948179 at the source and
599430570925323120866337119365552206276 at the terminal step.
The refund is 19279465964607119786794180746323621974991822.
Fifteen additional small examples compare the lattice count with
direct enumeration of the excluded powers.

| Excess at this grade and order | Floor without refund | Floor with refund |
|---:|---:|---:|
| 0 | −2,134 | 608 |
| 55,000,000 | 8,801 | 11,543 |

The failure without the correction concerns only this comparison.

## Deletions and the ungraded schedule

Keep primary multiplicity 29. The strict cutoff $2365A-28\gamma$
is 1115443148426 with projection margin 517617764507930301221.
The same support at one fewer agreement gives margin
$517241815302176253935$. This positive primary margin alone does
not certify the remaining comparisons at that agreement count.

| Stage | Support | Entry caps $(d,w,q)$ |
|---|---|---|
| Primary | $(2365,2325,4146,401,11306)$ | |
| Early | $(600,585,1060,98,2893)$ | $(142,80,13)$ |
| Middle | $(5150,5020,9096,844,24833)$ | $(67,23,5)$ |
| Late aggregate | $(1000000,980500,1766149,181000,4822000)$ | $(47,16,4)$ |

The [previous Early and Middle tests](priced-quarter.md#deletions-and-final-charges)
have minimum margins 8843228686076100215 and 33474881937757145195364.
Keep the previous Late supports by weight and last degree, with
slope $3/4$ and grade reduction $\max(d,5\lceil w/4\rceil)$.
Raise the three tested degrees at $(w,q)=(13,2),(14,2),(13,3)$
to 22, 16 and 20 respectively. The minimum normalized Late floor
is 1044 at $(24,12,3)$. The three newly surviving triples are
included in the following groups.

Use the [ungraded comparison on degree intervals](priced-quarter.md#whole-degree-intervals)
with $m=12000000,v=21193791$, the quadratic upper bound on initial
rank and the lower integer secants on terminal rank. The verifier's
29 rows give consecutive closed intervals in $X$, the
price, cubic increment and intercept minus $m$. At $(12,2)$ start
at $24D+\gamma+E$ because the preceding graded test covers smaller
$X$ and $D>E$. All other groups start at $d_{\min}D+\gamma$.
Above each last endpoint use the complete uniform chain with the
maximum of the width bound and the positive-tuple length bound as
before. The weight-twelve cubics retain the [third derivative credit](priced-quarter.md#give-credit-at-large-contact)
and the $d-3$ reserve for exceptional roots.

| $w,q$ | Degrees | $W$ | $c$ | $J$ | Full floor | Stopped floor |
|---|---:|---:|---:|---:|---:|---:|
| 11,2 | 28–29 | 11600000 | 1950000 | 275000 | 3521 | 115293 |
| 12,1 | 25–26 | 11700000 | 2160000 | 300000 | 6489 | 14400 |
| 12,2 | 24–25 | 12000000 | 2050000 | 150000 | 1107 | 2017 |
| 12,3 | 18–23 | 11500000 | 1550000 | 225000 | 5006 | 4189 |
| 13,1 | 20–21 | 11550000 | 2050000 | 180000 | 1986 | 11 |
| 13,2 | 12–21 | 11550000 | 1950000 | 225000 | 4336 | 79 |
| 13,3 | 9–19 | 11500000 | 1550000 | 225000 | 791 | 18704 |
| 14,1 | 14–15 | 11700000 | 2160000 | 300000 | 2287 | 208535 |
| 14,2 | 10–15 | 11600000 | 1950000 | 275000 | 436 | 174094 |
| 14,3 | 8–13 | 11500000 | 1550000 | 225000 | 1120 | 98788 |

## Exact contact-twelve ranks at weight thirteen

For $w=13$, $q\in\{1,2\}$ and any interval whose right endpoint is
strictly below $21D+\gamma$, the inequality $X\ge dD+\gamma$ forces
$d\le20$. At contact $g=12$ replace the local estimate in these
intervals by
$$
 R(M_0-12J,W-13J,v-20J,c-qJ)-R(M_0,W,v,c),
 \qquad M_0=m+I-12b,
$$
where $I$ is the intercept minus $m$, $b$ is the price and
$R(y,W,v,c)$ is the exact ungraded rank at order $y$. The terminal
support used here is contained in the actual one since $v-20J\le
v-dJ$. Restricting the support can only decrease the terminal image
dimension. The global bound still drops the terminal total cap, so
the endpoint argument is unchanged. The verifier adds back the
reference rank $R(m,W,v,c)$ already subtracted in the global term.
All other contacts keep the preceding estimates.

At $(13,1)$ the first two intervals split at $X=5649851973$.
Both use price 92931 with intercepts 13100100 and 13114900.
The first gives the smallest stopped floor, at $g=12$. Its source
and terminal orders are 11984928 and 9824928, with respective ranks
1019431859386840662761141787183596068888 and
283517252354685347702649566967511877888. The replacement raises
the floor from $-332$ to 11. For $(13,2)$ on
$[5607908910,5691794989]$ it raises the contact-twelve floor
from $-5$ to 79.

## Trace alternatives and final count

Use the [base-point subtraction](base-point-quarter.md) for the six
quadratics below as in [the preceding proof](priced-quarter.md#deletions-and-final-charges).
All have $d>w$. For $j=2,3,4$, $h=\min(j,3)U$, $r=2h$ and
$\Lambda=r(r-1+j+32)$ the verifier checks the level and derivative
guards, including $\Lambda-jr\ge999\Lambda/1000$ and
$\Lambda\le(r-h)(12U+70)$. Keep the high-contact maximum of the
corrected Hankel charge and the trace alternative.

| $d,w$ | Saving $U$ | Low-contact comparison | Floor |
|---|---:|---|---:|
| 17,12 | 20100000 | stopped | 38090 |
| 18,12 | 18900000 | uniform $2/3$ | 222 |
| 19,12 | 17500000 | uniform $7/10$ | 12077 |
| 20,12 | 16000000 | uniform $7/10$ | 22005 |
| 23,11 | 19000000 | uniform $2/3$ | 5170 |
| 24,11 | 16600000 | uniform $7/10$ | 9019 |

For $(17,12,2)$ low contact gives $\sum_I g_a\le\Delta+\gamma-U$.
Use the ungraded comparison above with $\gamma-U$ in place of
$\gamma$ throughout, including the width loss. This is valid because
at every step the new global multiples have cutoff $L_j+\gamma-U$.
Take $(m,W,v,c,J)=(1000000,975000,1766149,165000,20000)$,
intercept 1072946 and price 7131 on $[4748948138,4950274727]$ in
$X=\Delta+\gamma-U+w$. The full chain thereafter has floor 1904.
For the other five rows the uniform supports are unchanged at each
weight. Keep the [remaining six trace tests](twenty-nine-quarter.md#fifteen-trace-quadratics),
the six special linear cases using the new Early support, and
the four smaller leading cubics.

The verifier checks 88,008 primary cofactor inequalities, 364 shifted
determinant checks and 182 additional moments. It enumerates 670
terminal triples including 71 special cases. As in the previous
schedule charge the outside and earlier deletion terms for every
case. For special products with last degree at least two take the
larger of the proper split and the single-factor cost. For $(24,12,2)$
use $W=12060000$ to cover either auxiliary, since only one excess
regime applies to a fixed irreducible equation. The largest rounded
total comes from $(22,12,2)$ and is
$$
 154014021916025103658385825335619508633
 <154095187621958656428822154526901524485
 \le\lfloor p/2^{128}\rfloor .
$$

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/grade_refund_quarter.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/grade_refund_quarter.py
