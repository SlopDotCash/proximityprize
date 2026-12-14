# An affine tail bound for the half-rate degree-ten comparison

This written certificate handles $(d,w,q)=(10,9,1)$ when the
degree-ten homogeneous part has maximum weight $W_*\in\{8,9\}$.
It supplies a proper cut at **723,210,000** and **723,206,598**
agreements under the [half-rate hypotheses](stopped-half.md).
When $W_*\le7$, the [graded isolated bound](graded-cells.md)
applies separately since every term has $2t+b\le27$. The other
cells and the overall list bound require their own checks.

Take $n=2^{30}$, $D=2^{29}-1$, agreement count $A$ and
$\gamma=A-D+4$. Use the [signed comparison](height-half.md#interpolation-and-quotient-counts)
with the following support and number of early steps,
$$
 (m,W,v,c,C)=(5120000,3732795,6897106,697711,24188730),\qquad
 \ell=1009.
$$
For a jet monomial write $t,x,b,r$ for total degree, positive-slot
length, derivative weight and last exponent. The caps on $b,t,r,3t+2x$
are $W,v,c,C$ respectively. Both $v,W$ are below the corresponding
[Linear caps](stronger-linear-half.md#parameters-and-common-comparison)
so the same aggregate population charge applies. There is a single
factor since the current product has last degree one and each factor
depends on the last variable. The alternatives below use the same
comparison for all its regular solutions in each case.

Write $Z,P,U$ for the number of jets and sums of $t,b$, and $F(j)$
for the enlarged [triangular rank](triangular-contact.md#formula) at
order $j$. Set
$$
 S=mAZ-DP+U-nF(m),\qquad e=\Delta+9-10D,\qquad E=3D-\gamma ,
$$
where $\Delta$ is the discounted degree of the equation $G$.
Then $e\ge0$. The grade $\mu=\max(3t+2x)$ lies in $[36,48]$ since
a weight-eight or weight-nine term in degree ten needs at least
three positive factors under the last-degree cap, and $x\le9$.

## Pricing marks with two rank secants

Fix a monomial of weight $W_*$ in degree ten with nonzero scalar
coefficient $B(X)$. Its degree is at most $e+W_*-9\le e$. At a site
$a$ put $j_a=\operatorname{ord}_a B$ and denote the forward contact
by $g_a$. The [homogeneous contact bound](top-jet-contact.md#two-applications-and-the-formal-boundary)
gives $g_a\le7+2j_a$, and primitivity gives $g_a\le19$.
Thus the fixed marks $w_a=(g_a-7)_+$ satisfy
$w_a\le12$ and $\sum_a w_a\le2e$.

For grade 36 we can strengthen the price of large marks. In the
degree-ten group of weight minus coefficient exponent $W_*-j_a$,
use the [two bases](top-jet-contact.md#why-two-units-of-contact-cost-one-power-of-the-site-parameter)
$H_i=T^iY_i$ in translated variables and
$V_i=\sum_{j=0}^i(-1)^jH_j$. This group is nonzero and has
$H$-weights at least $W_*-j_a$. Its $V$-weights are at least
$g_a+W_*-j_a-10$ and at most $W_*$. Hence $g_a\le10+j_a$.

If $g_a=13$ and $j_a=3$, the group has pure $V$-weight $W_*$.
Both bases allow at most three positive slots by grade 36 and at
most one last slot, since conversion from $H_i$ uses only $V_j$
with $j\le i$. Omitting $V_0^7$, the columns for weight eight are
$V_1V_3V_4,V_2^2V_4,V_2V_3^2$, and those for weight nine are
$V_2V_3V_4,V_3^3$. Their rows on $H_0^{10},H_0^9H_2,H_0^9H_3$
up to row signs are respectively
$$
 \begin{pmatrix}1&1&1\\2&3&3\\2&1&2\end{pmatrix},\qquad
 \begin{pmatrix}1&1\\3&3\\2&3\end{pmatrix}.
$$
All these rows must vanish as their weights are below $W_*-3$.
Both matrices have a unit maximal minor, a contradiction.

Consequently when $w_a>4$ we have $w_a\le7j_a/4$. For marks five
and six the required orders are at least three and four respectively.
For marks at least seven use $j_a\ge w_a-3$. Set
$$
 \rho_b=\frac{F(m+b\ell)-F(m)}{b\ell}.
$$
The verifier checks $7\rho_{12}\le8\rho_4$. By convexity the extra
rank at order $m+\ell w_a$ costs at most $2\ell\rho_4j_a$ in grade
36, using the shorter secant up to four and the longer one above
four. In grades 37 through 48 use $2\ell\rho_{12}j_a$ throughout.
In either case the total debit is at most $2\ell\rho e$ for the
chosen $\rho$.

## A uniform tail estimate

At step $i$ with grade parameter $\nu$ count jets satisfying
$$
 b+9i\le W,\quad t+10i\le v,\quad r+i\le c,\quad
 3t+2x+\nu i\le C .
$$
When $e\ge E$ use ordinary orders $m$ and $\nu=36$. The full loss
is bounded by $\gamma$ times the count over $i\ge1$ with
$D(t+13i)\le mA+W+\gamma-1$ since $\Delta+9+\gamma\ge13D$.

For $0\le e\le E$ choose the grade interval $[\mu_-,\mu_+]$ equal
to $[36,36]$ or $[37,48]$. Raise the initial local orders by
$\ell w_a$. For every choice of $A$ hits the contact sum is at
most both $\Delta+\gamma$ and $7A+\sum_{a\in I}w_a$. Put
$$
 R(e)=10D-9+\gamma-7A+e>\gamma,\qquad
 L_i=mA-i(\Delta+\gamma)+\min(i,\ell)R(e).
$$
These strict cutoffs are covered by the hit orders after subtracting
$i g_a$ locally and taking positive parts.

For $1\le i\le\ell$ the smaller of the two cutoffs in the signed
width saving is
$$
 L_{i-1}-\Delta=mA-(i-1)7A-(10D-9+e)\ge mA-10Di-E .
$$
Count $T_-$ with $\nu=\mu_+$ and $D(t+10i)\le mA-E$. Equality
at zero width is allowed since the full difference of positive
parts still equals $R(e)-\gamma$. Each counted jet saves this amount.

For $i>\ell$ use $\nu=\mu_-$. Any contributing jet satisfies
$$
 Dt\le mA+\ell R(e)+W+\gamma-1-i(10D+\gamma+e).
$$
Write $DN_0+r_0=mA+\ell R(E)+W+\gamma-1$, $0\le r_0<D$.
The upper bound becomes
$$
 t\le N_0-13i+\frac{r_0+(i-\ell)(E-e)}D.
$$
Count $T_E$ for the tail using $t\le N_0-13i$. For each step and
positive-slot tuple the remaining ordinate exponents are consecutive
integers at most the displayed fractional increment in number.
Any extra exponent requires
$$
 b+9i\le W,\quad r+i\le c,\quad x+10i\le v,\quad
 2x+3(N_0-13i+1)+\mu_-i\le C.
$$
Let $P_0$ count such tuples at steps
$\ell<i\le\min(\lfloor v/10\rfloor,\lfloor W/9\rfloor,c,\lfloor C/\mu_-\rfloor)$
and $P_1$ sum $i-\ell$ over them. Enlarging to all those tuples gives
the following sufficient signed margin,
$$
 S+(R(e)-\gamma)T_- -2\ell\rho e
 -\gamma\left(T_E+\frac{r_0P_0+(E-e)P_1}{D}\right)>0 .
$$
It is affine in $e$, so the two endpoint checks cover the whole
interval. This uses the same excess for the early saving, local
rank and tail.

## Numerical checks

These entries are floors after division by $mZ$.

| $A$ | Ordinary | Grade 36 at zero | Grade 36 at $E$ | Higher grades at zero | Higher grades at $E$ |
|---:|---:|---:|---:|---:|---:|
| 723210000 | 5827 | 3356 | 3335 | 5007 | 3828 |
| 723206598 | 2490 | 23 | 0 | 1674 | 493 |

The zero entry has strictly positive signed margin
$2560489639540980223170517866183797209053257396/536870911$.
At $723206597$ the same test gives
$-2190904441805958278331396851901544830159916191/536870911$.
This limits the fixed certificate only.

The [verifier](../../../scripts/probes/fourth_order_lists/affine_ten_half.py)
provides `degree_ten(t)` for a specified agreement count. It recomputes
the ranks and moments and checks both projected counts at two cone
specializations. A sixth coordinate from one through $i-\ell$ gives
the weighted count. The standalone run also compares six small
projections and 108 tail estimates with direct enumeration.

    python3 -B scripts/probes/fourth_order_lists/affine_ten_half.py
