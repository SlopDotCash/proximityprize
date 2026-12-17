# Charging part of a discriminant bound only on agreements

Let $n=2^{30}$, $k=2^{28}$ and $D=k-1$. At every positive
interleaving width on every injective grid over a prime field
$p\ge P_{\rm BLS}$, at most $\lfloor p/2^{128}\rfloor$ words agree
with a given centre at **474,345,141 sites** or more. Thus
**599,396,683 errors** are safe. The first failure is at least
**599,396,684**, up 24,280 from the [weighted quarter-rate bound](weighted-quarter.md).
This is a written proof with exact computational checks. It leaves
the first failing radius undetermined.

## Why split a local multiplicity?

The obstruction in [the earlier calculation](weighted-quarter.md)
is an equation of derivative weight twelve that is quadratic in
the fourth derivative. A coefficient $B(X,Y)$ reveals where the
equation can have high contact with the received word. Increasing
the interpolation order at every such site works, but the price
is a convex function of the increase. A candidate word only needs
to pay for contact at its own agreements. This suggests paying a
small fixed amount at those agreements and increasing interpolation
orders only for the excess. The set of sites with increased orders
must still be chosen independently of the candidate.

The discriminant bound has a useful feature here. Its supporting
line has positive intercept, so part of a multiplicity can be removed
**before** summing its positive part. This reduces the largest
increase in order and therefore the rank cost. We must keep the
change to the subsequent quotient cutoffs as well. We use the
linearity of their upper bound to calculate the net cost exactly.

This split and the integral gain below refine the earlier local
argument. No claim of priority is needed. The comparison must work
for all multiplicities of all factors of $B$. Taking its discriminant
without removing repetitions could give the zero polynomial.

## Deletion before the quadratic

Use the packing, primary interpolation and first two deletion stages of
[the tilted calculation](tilted-quarter.md#interpolation-and-the-four-deletion-stages).
Take $A=474345141$ and $\gamma=A-D+4$. The primary margin is
$3906883356848782072694$. The minimum Early and Middle margins
are $4503855533671825463$ and $175380722206801984683090$.

The Late tests are the same except that $(18,12,2)$ is postponed.
Apply the cubic tests first. Choose the following support for the
applicable comparison and keep it fixed throughout that quotient
chain. The caps on weight, total degree, last degree and $t+4x$
are $W,v,c,C$, where $t$ is total jet degree and $x$ counts factors
of positive derivative order. Set
$$
 (m,W,v,C)=(24000000,23395200,42410400,115728000).
$$

| Test $(d,w,q)$ | $c$ | $\mu_0$ | $a/b$ |
|---|---:|---:|---:|
| $q=3$ | 3336000 | $d$ | $3/4$ |
| $(23,11,2)$ | 3890000 | 23 | $23/30$ |
| $(12,13,2)$ | 4000000 | 20 | $23/30$ |
| Other Late tests | 3946800 | $d$ | $3/4$ |

Here $\mu_0$ bounds the actual maximum $\mu$ of $t+4x$ from
below. When the test $(12,13,2)$ is used the actual last degree
is two, since the cubic test $(9,13,3)$ has already been applied.
Weight at least thirteen then forces $3x+2\ge13$ in some monomial,
hence $\mu\ge20$.

Write $Z,P,U,R(m)$ for the count, total-degree moment, weight
moment and local [rank bound](triangular-count.md) for this support.
Use the signed surplus $S=mAZ-DP+U-nR(m)$. For each positive
quotient index $j$ count nonnegative jet exponents of weight $w'$
and last degree $q'$ satisfying
$$
 t+dj\le v,\quad w'+wj\le W,\quad q'+qj\le c,\quad
 t+4x+\mu_0j\le C,\quad
 bt+(bd+a)j\le\left\lfloor\frac{b(mA+W+\gamma-1)}D\right\rfloor .
$$
Indeed a positive loss requires
$Dt\le mA+W+\gamma-1-j(dD+\gamma)$ by the strict discounted cutoff.
Use $aD\le b\gamma$. Each jet costs at most $\gamma$.
This is one [six-dimensional count](brion-bands.md) including $j$.
The minimum of $S$ minus this loss bound occurs at $(23,11,2)$
and equals $91378805657808995507184839974390916775039$.
At one fewer agreement that comparison has margin
$-301729847411637175651854749676333539070633$. This is a failure
of the specified test only.

There are 605 remaining triples. Exactly five dominate $(17,12,2)$,
namely $(i,12,2)$ for $17\le i\le21$. In particular $(22,12,1)$
has already removed every larger total degree at this weight.
Changing the last cap between tests does not change the aggregate
degree charge, which uses only the common $v,W$.

## The local estimate

Let $G$ be the current primitive squarefree product at one of the
five triples. Use weights $1,D,D-1,\ldots,D-4$ to define $\Delta$
as its discounted degree. For total degree 17 set $d=17$, otherwise
set $d=18$. Write
$$
 e=\Delta+12-dD\ge0 .
$$
Use the following parameters for Final.
$$
 (m,W,v,c,C)=(151800000,148398740,268280960,24988510,733030460).
$$

| $d$ | Early steps $L$ | Excess cutoff $E$ |
|---|---:|---:|
| 17 | 84000 | 370000000 |
| 18 | 50400 | 110000000 |

For $e\ge E$ the ordinary comparison below applies. Otherwise the
actual total degree equals $d$, since $E<D$ in the second row.
Choose a nonzero coefficient $B(X,Y)$ of a positive-slot monomial
of minimum length $r$ at weight twelve, with $Y=Y_0$. Put $b=d-r$.
Then $4\le r\le12$, $5r\le\mu\le d+48$, $\deg_Y B\le b$ and
$H(B)\le bD+e$ for weights $1,D$. Write $g_a$ for the forward
order at the received site $(a,y_a)$. Primitivity gives $g_a\le d+12$
by [top-weight contact](top-jet-contact.md).

### One integral unit

For an ordinate factor $P$ that is primitive and irreducible of
degree $u\ge2$ and height $H$ use
$$
 M=\nu_2(P)=\min\{2i+j:[T^iU^j]P(a+T,y_a+U)\ne0\},
 \qquad U_0=\operatorname{ord}_{U=0}P(a,y_a+U).
$$
The special fibre is nonzero by primitivity. In the notation of the
[valued-root calculation](weighted-quarter.md#discriminant-budget)
write $w_i=\min(1,2\max(0,v_i))$ for the weights of the roots.
We have $M=\sum_i w_i$ and $U_0$ is the number of positive weights.
For the latter assertion normalize each linear factor to have
minimum coefficient valuation zero. Its reduction is constant for
a negative root valuation, has nonzero constant term for valuation
zero, and is a nonzero multiple of $U$ for positive valuation.
The remaining scalar is a unit by primitivity.

Let $c_a$ be the order of the discriminant in $Y$. The correction
for negative valuations in the same calculation gives
$$
 2c_a\ge\sum_{i\ne j}\min(w_i,w_j)
 \ge M^2-\sum_i w_i^2\ge M(M-1).
$$
If $U_0>M$ a weight is strictly between zero and one, making the
last inequality strict. Since $M,c_a$ are integers, with
$\epsilon_a=\mathbf1_{U_0>M}$ this gives
$$
 c_a\ge\binom M2+\epsilon_a,\qquad
 \sum_a c_a\le(u-1)(2H-uD).                                  \tag{1}
$$
The global estimate uses separability in the given characteristic.

### Removing a fixed amount from each mark

The following table specifies the local quantity $z_a$ for a
nonlinear factor. Define its residual contribution by
$x_{Pa}=(z_a-\delta u)_+$. In the last row put $j_0=4$ at
$r=5$, $j_0=5$ for $7\le r\le9$ and $j_0=6$ for $10\le r\le12$.
The multiplier $\lambda$ prices vertical zeros.

| $r$ | $z_a$ | $\delta$ | $\lambda$ | $\phi$ | $B_0$ | $\alpha$ |
|---|---|---:|---:|---:|---:|---:|
| 4 | $\nu_2(P)$ | $1/2$ | 2 | 0 | $D$ | 2 |
| 6 | $\nu_3(P)$ | $1/2$ | 3 | 0 | $3D/2$ | 3 |
| Other | $M+3\epsilon_a/8$ | $1/4$ | $19/8$ | $r-j_0-3/8$ | $n/2$ | 3 |

For every row,
$$
 0\le x_{Pa}\le(1-\delta)u,\qquad
 \sum_a x_{Pa}\le B_0 u+\alpha(H-uD).                        \tag{2}
$$
In the first two rows $z_a\le u$ and
$(u-1)(2z_a-u)\le z_a(z_a-1)\le\lambda c_a$.
The first inequality holds on the integers and the last follows
from the weighted pair estimate. The right side is nonnegative,
so the positive part is allowed. Sum and apply (1).

For the last row $z_a\le U_0\le u$. Put $t_0=\lfloor2u/3\rfloor$.
The integer inequality
$$
 t_0(8M+3\epsilon_a)+2u(u-1)\le6t_0u+8c_a
$$
follows from (1) and $(M-t_0)(M-t_0-1)\ge0$.
Indeed the remaining slack without the flag is
$2(u-1-t_0)(2t_0-u)$ for this tangent, and with the flag one
adds $8-3t_0$. For $u-1=3l,3l+1,3l+2$ the latter slack is
$2(l-2)^2,(l-1)^2+(l-2)^2,2(l-1)^2$, respectively.
Subtract $2t_0u$ from both sides. Since $2t_0\ge u-1$ the
bound on $8t_0x_{Pa}$ remains valid after taking the positive
part. Sum using (1), $4D\le n$ and $2(u-1)\le3t_0$ to get (2).

## From factors to a fixed interpolation order

Factor $B$ over the packed coefficient field. Count all occurrences,
including repetitions. Let $U$ now denote the sum of the nonlinear
ordinate degrees, $T$ the sum of their excesses $H-uD$, $h$ the
sum of the primitive linear heights and $V$ the total vertical
degree. Then
$$
 0\le U\le b,\qquad DU+T+h+V\le Db+e .
$$
With $v_a$ the vertical order, put
$$
 x_a=\sum_P x_{Pa},\quad
 w_a=\min(d+12,x_a+\lambda v_a),\quad
 f_0=\lceil\phi A\rceil,\quad c_0=\lceil\delta A\rceil,\quad
 K=f_0+c_0U+h .
$$
Here and below the sum over $P$ runs over nonlinear occurrences.
By (2) we have
$$
 x_a\le(1-\delta)b,\qquad \sum_a x_a\le B_0U+\alpha T .
$$
Outside at most fourteen words, every set $I$ of $A$ hits satisfies
$$
              \sum_{a\in I}g_a\le K+\sum_{a\in I}w_a.           \tag{3}
$$

For $r=4,6$, use $g_a\le\nu_\lambda(B)$ from the
[binomial tests](weighted-quarter.md#keeping-only-the-necessary-columns).
For the other lengths the same tests give
$g_a\le r-j_0+\nu_2(B)$. We explain the deduction of the extra
$3/8$ in (3). If $v_a>0$, changing its multiplier from 2 to $19/8$
pays for it. Otherwise $B(a,Y)$ is nonzero and the exponent-zero
test there also gives
$g_a\le\operatorname{ord}_{Y=y_a} B(a,Y)$.
When the latter order equals $\nu_2(B)$, this suffices since
$\phi\ge0$. In the other case additivity forces some factor
with $U_0>M$. A primitive linear factor always has $U_0=M$,
so a nonlinear factor supplies the $3/8$ in $z_a$.

The truncation at $d+12$ is harmless by the bound on $g_a$.
For each primitive linear factor $P_1$, a positive contribution on
a hit forces $P_1(X,f(X))$ to vanish there, and the contribution
is at most one. The polynomial has degree at most $H(P_1)$.
Exclude its polynomial roots over the rational function field,
at most one per factor. There are at most $18-4=14$ of these.
For the remaining words, summing the linear contributions costs
at most $h$. Finally $z_a\le x_{Pa}+\delta u$ for each nonlinear
occurrence. This proves (3) with a single set of marks for all
remaining words.

## The net price of the shift

Use the [signed quotient comparison](adaptive-order.md#changing-the-starting-orders)
with the support Final above. Use $S$ as before, with the new
counts and moments. Let $\mathcal L(\mu_0,e,O)$ be the
[upper loss sum](tilted-quarter.md#summing-the-final-loss) with
$$
 W_j=W-12j,\quad c_j=c-2j,\quad C_j=C-\mu_0 j,\quad
 u_j=(mA+W+\gamma+O-j(dD+\gamma+e))/D,\quad
 \tau_j=\lfloor(C_j-v+(d+1)j)/4\rfloor .
$$
The indices are $1\le j\le\min(\lfloor v/d\rfloor,\lfloor W/12\rfloor,
\lfloor c/2\rfloor)$. As in the [weighted calculation](weighted-quarter.md#comparing-the-local-and-global-costs),
using $\tau_j$ in place of the exact positive-part threshold gives
an upper bound even when $Dv>mA$. The endpoint checks ensure
$u_j\ge W_j$, $2C_j\ge5W_j$ and $2(C_j-v+(d+1)j)\ge4W_j$.
The first is weakest for $e=E,O=0$. For fixed $\mu_0$ the formula
is affine in $e,O$, since the split points do not use them.

For $e\ge E$ use $S-\mathcal L(20,E,0)>0$. Increasing the actual
excess can only decrease the underlying positive losses. The bounds
$d,\mu_0=20$ remain valid for total degrees nineteen through
twenty-one. The two minimum ordinary comparisons at $d=17,18$
are respectively
$$
 \frac{12201524159051648225388650045012101103171319251964908714326}{53687091},
 \qquad
 \frac{4558768903135843434684354662989379093818735797822057287512}{17895697}.
$$

For $0\le e\le E$ at actual degree $d$, start at orders $m+Lw_a$,
integers because $8\mid L$. At step $i$ use orders
$(m+Lw_a-ig_a)_+$ and strict cutoff
$$
 L_i=mA-i(\Delta+\gamma)+\min(i,L)(\Delta+\gamma-K).
$$
Use (3) for $\min(i,L)$ steps and the ordinary separant inequality
$\sum_{a\in I}g_a\le\Delta+\gamma$ for the rest. Thus the sum of
orders on $I$ covers this cutoff. Write $\mu_0=\min(5r,25)$ and
$O=L(\Delta+\gamma-K)$. Both $K\le dD$ and $K\le\Delta$ follow
from $c_0\le D$ and $f_0+E\le rD-12$.

Set $v_0=\min(v,\lfloor(mA-E)/D\rfloor)$. Let $\bar Z$ be the
average jet count over $1\le j\le L$ with caps
$$
       W-12j,\quad v_0-dj,\quad c-2j,\quad C-(d+48)j .
$$
The caps fit the genuine quotients. Their jets have discounted
degree at most $mA-E-dDj\le mA-(j-1)K-\Delta$ since
$\Delta\le dD+E$. This is the smaller cutoff in each early
comparison, so the full signed saving $\Delta-K$ is available
on every such jet. The upper loss sum covers the positive tail.
It also pays at least $\gamma$ for each of these early jets,
since $u_j\ge(mA-jK)/D$ there. Removing that debit, the margin
before charging the extra local ranks is at least
$$
              S-\mathcal L(\mu_0,e,O)+O\bar Z .               \tag{4}
$$

Write $a_*=(1-\delta)b$. Use the secants of the convex local rank
bound at orders $m,m+La_*,m+L(d+12)$, with slopes $\rho,\sigma$.
As in [the two-slope estimate](weighted-quarter.md#the-smaller-excesses),
$0<\rho\le\sigma$ and the normalized extra rank at site $a$ is at
most $\rho x_a+\sigma\lambda v_a$. Define
$$
 \eta=\bar Z-\frac{\mathcal L(\mu_0,0,D)-\mathcal L(\mu_0,0,0)}D,\qquad
 P_*=\max(\rho\alpha,\sigma\lambda,\eta),\qquad
 J=\max(\rho B_0,DP_*-c_0\eta).
$$
The checks give $0<\eta\le\bar Z$. In (4), increasing $K$ by one
costs exactly $L\eta$. By (2) and the height budget,
$$
\begin{aligned}
 \eta(h+c_0U)+\rho\sum_a x_a+\sigma\lambda\sum_a v_a
 &\le(\eta c_0+\rho B_0)U+P_*(h+T+V)\\
 &\le(\eta c_0+J)b+P_*e .
\end{aligned}                                                \tag{5}
$$
In particular a missing unit of nonlinear degree can release $D$
units of height for any of the other terms. The second entry in
the maximum defining $J$ covers that possibility.

Consequently, with $Q=\Delta+\gamma-f_0-c_0b$, it suffices to have
$$
   S-\mathcal L(\mu_0,e,LQ)+L(Q\bar Z-Jb-P_*e)>0 .             \tag{6}
$$
All terms in (6) are affine in $e$. The verifier checks both endpoints
for every $4\le r\le12$ and both values of $d$. At $d=17$ the
minimum is at $(r,e)=(5,370000000)$ and at $d=18$ it is at $(6,0)$.
The two margins are
$$
 \frac{5162982635865223533667996421521498507619349186197813151926}{53687091},
 \qquad
 \frac{3419607140138518991218890704659180220713795032479016250877}{17895697}.
$$

## Accounting and verification

A Final deletion lowers the last degree from two and hence can
occur only once. Use the [previous population charges](tilted-quarter.md)
with entry caps $(130,73,13),(64,23,5),(47,15,3),(21,12,2)$ and
the current supports. Charge all fourteen exceptions once.
The largest raw starting cap is $268280960<k-2600$. The rate and
characteristic checks and all 84,660 cofactor tests pass.
Of the 600 ordinary terminal triples, the following maximize
the total population for each last degree.

| Triple | Rounded population |
|---|---:|
| $(0,0,0)$ | 135761779188262930163385403004228063272 |
| $(47,10,1)$ | 150821136318522660991489601414642067073 |
| $(16,12,2)$ | 152950487661162309175623303056131232903 |
| $(14,12,3)$ | 148182371506249606020918684766377514369 |

The maximum leaves $1144699960796347253198851470770291582$
below the minimum budget. Run the
[exact verifier](../../../scripts/probes/fourth_order_lists/shifted_quarter.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/shifted_quarter.py
~~~

[DiscriminantBonus.lean](../../../ArkLib/Research/ProximityGap/Frontier/DiscriminantBonus.lean)
checks the rounding in (1) from the root-weight and valuation
inputs and the two shifted sums in (2) from the discriminant
inputs for every degree at least two.
[ShiftedRankPrice.lean](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedRankPrice.lean)
checks (5) and its use in (6) given the local prices, global
budgets and affine loss identities. The geometric reductions,
polynomial identities, rank and lattice evaluations and the list
bound itself are written arguments.
