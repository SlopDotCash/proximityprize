# Using the third derivative on the same hits at quarter rate

Let $n=2^{30}$, $k=2^{28}$, $D=k-1$ and $A=474096500$.
For any injective grid over a prime field with $p\ge P_{\rm BLS}$,
any positive interleaving width and any received word, at most
$\lfloor p/2^{128}\rfloor$ messages have at least $A$ agreements.
This makes **599,645,324 errors** safe, a gain of 47,700 over the
[base-point calculation](base-point-quarter.md). The first failure
is at least **599,645,325**. This is a written proof with an
[exact verifier](../../../scripts/probes/fourth_order_lists/priced_quarter.py).
The upper endpoint from [the cubic construction](new-quotient.md)
is unchanged.

## Give credit at large contact

Keep the [multiplicity-29 proof](twenty-nine-quarter.md), including
its scalar reduction, notation for the degree triple $(d,w,q)$,
and regular and exceptional populations. Here
$\gamma=A-D+4=205661049$. For a retained irreducible factor $G$
with discounted degree $\Delta$ let $H=\Delta+\gamma$ and let
$g_a$ be the forward order at site $a$. On any selected $A$ hits
$I$ of a regular trajectory the separant gives $\sum_I g_a\le H$.

In the cubic case $(w,q)=(12,3)$ the coefficient $B_3=[Y_4^3]G$
belongs to $F[X,Y_0]$ and has ordinate degree at most $d-3$.
Set aside its at most $d-3$ polynomial roots. For every other
regular trajectory $f$, the [coefficient lemma](cubic-variation.md#a-general-coefficient-lemma)
with $j=3$ applies, since the only positive tuple of length at most
three and weight twelve is the cube of the last slot. It gives
$$
 \operatorname{ord}_a B_3(X,f)\ge g_a-2-u_a,\qquad
 u_a=\mathbf1_{\{g_a\ge15\}} .
$$
The degree is at most $\Delta-3D+12$. Consequently
$$
         \sum_I g_a+P\le H+\sum_I u_a,\qquad
         P=2D-A-8=62774402.
$$
This is useful even if $P$ is small relative to the previous contact
bound. At an integer price $b\ge r\ge0$ and intercept $C$ set
$$
 m_{ja}=(C-(b+j)g_a+r u_a)_+,\qquad
 L_j=CA-(b+j)H+rP .
$$
Use $r=0$ outside this cubic case. Combining $b+j-r$ copies of
the first bound with $r$ copies of the second gives
$\sum_I m_{ja}\ge L_j$ on the same hits. Also
$m_{j+1,a}=(m_{ja}-g_a)_+$. These are exactly the inputs needed
for [stopping the quotient comparison](stopped-quotient.md).
One auxiliary now covers the entire remaining regular population
of each such cubic. No split by variance is required.

For example take $18\le d\le23$ and put $X=H+w$. The two
closed intervals use the following prices.

| Range of $X$ | $C$ | $b$ | $r$ | Minimizing contact | Floor |
|---|---:|---:|---:|---:|---:|
| 5037499239–5909914464 | 12856346 | 74445 | 23880 | 11 | 1369 |
| 5909914464–6782329690 | 12922681 | 69019 | 8960 | 15 | 3957 |

At the first left endpoint with $g=11$, the exact local ranks give
normalized floor $-89693$ when $r$ is set to zero. Restoring the
credit gives $2660$ there. The smaller floor in the table uses a
bound valid over the whole interval.

## Bounds for both local ranks

On an ungraded support $(W,v,c)$ with caps on derivative weight,
total degree and last degree, [triangular equality](triangular-contact.md#formula)
gives $R(t)=\sum_e(t-\lambda_e)_+$. Write $M_+$ for the number of
positive tuples, allowing zero exponents. For fixed positive tuple,
increasing the ordinate exponent increases the triangular order
strictly, since its promotion allowance is nondecreasing. Therefore
each $\lambda$ occurs at most $M_+$ times. Summing the second
differences, which lie between zero and $M_+$, gives for every
integer displacement $z$, positive or negative,
$$
 R(m+z)\le Q_0(z)=R(m)+z(R(m+1)-R(m))+M_+z(z-1)/2.
$$
For the terminal support instead use
$R_J(t)\ge R_J(x)+(t-x)(R_J(x+1)-R_J(x))$ by discrete convexity.
Take the maximum of zero and these lines at the sample indices
in the verifier. Call it $\underline R_J(t)$. No coverage assumption
on the sample is needed since every line is a global lower bound.

## Whole degree intervals

Take $m=12000000$, $v=21193791$. For degrees in $[d_-,d_+]$ write
$X=\Delta+\gamma+w\ge d_-D+\gamma$. Let $Z,T,U$ count source
monomials and sum their total degrees and weights, respectively.
Omit the total cap in the terminal global upper bound
$$
 F(X)=\sum (L_0+W-JX-Dt)_+
$$
where the sum ranges over all ordinate powers and positive tuples
with caps $W-Jw,c-Jq$, and $t$ is total degree. For the terminal
local lower bound use the smaller total cap $v-Jd_+$. The
[width sum](twenty-nine-quarter.md) at step $j$ has numerator
$F_j=L_0+W+\gamma-1-jX$. For a positive tuple of length $x$ use
the loss bound $\gamma(1+F_j/D-x)$ when $F_j\ge D(W-jw)$.
Check this affine guard at $j=1,J$ and the interval endpoints.
The sum $\mathcal L_J$ is affine in $X$ by dropping the total cap
throughout. The unrestricted tuple count and length moment use
weights $1,2,3,4$, subtracting tuples with last exponent greater
than $c-jq$. The [residue formula](tilted-quarter.md) sums their
polynomials on the twelve residue classes.

For $z(g)=C-m-bg+r\mathbf1_{g\ge15}$ the sufficient strict test is
$$
\begin{split}
0<&\min_{X\in\{X_0,X_1\}}
  \big[L_0 Z-DT+U-\mathcal L_J-F(X)\big]\\
 &+n\min_{0\le g\le d_++w}
 \big[\underline R_J(m+z(g)-Jg)-Q_0(z(g))\big].
\end{split}
$$
Indeed the first expression is concave by convexity of $F$ and the
second is a lower bound on the sum of terminal minus initial ranks.
Primitivity bounds $g$ even at a miss. The exact quotient uses the
actual caps. The relaxations here only decrease the tested surplus.
Above the final endpoint use the full uniform chain, replacing $F_j$
by $\max(mA+W+\gamma-1-jX,D(W-jw))$. This only increases the loss
bound. Split the sum where the two affine functions cross. It is
nonincreasing in $X$, so the last endpoint suffices.

The [verifier](../../../scripts/probes/fourth_order_lists/priced_quarter.py)
gives all 23 contiguous intervals as `orders`, storing $C-m$ in the
last column of each tuple. The following floors divide by $mZ$.

| $w,q$ | Degrees | $W$ | $c$ | $J$ | Full floor | Stopped floor |
|---|---:|---:|---:|---:|---:|---:|
| 11,2 | 28–29 | 11600000 | 1950000 | 275000 | 10769 | 131736 |
| 12,1 | 25–26 | 11700000 | 2160000 | 300000 | 13673 | 29439 |
| 12,2 | 24–25 | 12000000 | 2050000 | 150000 | 8032 | 291 |
| 12,3 | 18–23 | 11500000 | 1550000 | 225000 | 2036 | 1369 |
| 13,1 | 20–21 | 11700000 | 2160000 | 300000 | 8133 | 346 |
| 13,2 | 12–20 | 11600000 | 1950000 | 275000 | 12734 | 2771 |
| 13,3 | 9–18 | 11500000 | 1550000 | 225000 | 5053 | 11024 |
| 14,1 | 14–15 | 11700000 | 2160000 | 300000 | 5333 | 234517 |
| 14,2 | 10–14 | 11600000 | 1950000 | 275000 | 9736 | 203533 |
| 14,3 | 8–13 | 11500000 | 1550000 | 225000 | 1383 | 159606 |

## Deletions and final charges

Use multiplicity 29. In order $(m,W,v,c,C_{\rm grade})$ take
the primary support $(2360,2310,4143,410,11422)$, Early
$(600,585,1060,98,2893)$ and Middle $(5000,4874,8831,820,24110)$.
The primary cutoff $1113109230628$ has projection margin
$1641369613170817325001$. The first two deletion stages have the
same thresholds as in [the multiplicity-29 schedule](twenty-nine-quarter.md)
and minimum margins $10410220360231963181$ and
$458904847461728757543491$.

For Late use $(1000000,W,1766149,c,4822000)$ with extra slope
$3/4$ and grade reduction $\max(d,5\lceil w/4\rceil)$.
At weight eleven take $W=980000$ throughout. The other choices
and the tested lower bounds are below.

| $q$ | $W$ otherwise | $c$ | $(d,w)$ |
|---:|---:|---:|---|
| 1 | 977000 | 180000 | (4,16), (31,11), (27,12), (22,13), (16,14), (12,15) |
| 2 | 977000 | 164000 | (34,10), (30,11), (26,12), (21,13), (15,14), (9,15) |
| 3 | 964000 | 137000 | (24,12), (19,13), (14,14), (8,15) |

The minimum normalized floor is 7952. For population charges use
the larger caps $W=980500,c=181000$. The three entry caps on
$(d,w,q)$ are $(142,79,14),(67,23,5),(47,16,4)$. All 87388
cofactor checks pass. Of 667 terminal triples, the table above for
whole degree intervals handles 46. Use the previous partition
bound on ordinary cases and the split alternative on reducible
products. Retain the leading cubics, six special linear cases and
the remaining twelve trace quadratics with the following adjustment.

In five trace cases apply the [base-point subtraction](base-point-quarter.md)
with ladder direction $(d-1,w-3)$. In each case $d>w$, so the same
raising and differentiation bounds on the added symbols hold.
Use the five directions
$$
 (d,w),\ (d-1,w-4),\ (d,w+1),\ (d-1,w-3),\ (2d-2,2w-6).
$$
The base degree on directions $(x_i,y_i)$ is
$J_*=(\prod_i y_i)(\sum_i x_i/y_i-25/12)/24$.
The local weights $3,1,1,2$ and clearing recurrence depend on
the last degree two and are unchanged. With
$h=\min(j,3)U,r=2h,\Lambda=r(r-1+j+32)$ for $j=2,3,4$,
the checks give $\Lambda-jr\ge(999/1000)\Lambda$,
$2r+32+j<k$ and $\Lambda\le(r-h)(12U+70)$.
The required half-integer moment factors at the three drops have
doubles of absolute value below $32U+200<p$. Thus the high-contact
Hankel price is at most
$$
 \left(T(d,w,2)-J_*(999/1000)^4/6\right)(12U+70)(k+4)^3
$$
with $T(d,w,2)$ the original ladder degree. Use the same trace
alternative when all three determinants vanish. The low-contact
test has allowance $\gamma-U$ and the following extra slopes.

| $(d,w)$ | $U$ | $J_*$ | Slope | Floor |
|---|---:|---:|---:|---:|
| (17,12) | 20300000 | 52200 | $2/3$ | 5131 |
| (18,12) | 18800000 | 56475 | $2/3$ | 14112 |
| (19,12) | 17500000 | 60750 | $7/10$ | 27375 |
| (20,12) | 16000000 | 65025 | $7/10$ | 37304 |
| (23,11) | 18500000 | $156224/3$ | $2/3$ | 13425 |

Including the previous charges, the maximum is at $(22,12,2)$.
It is $153969661902752966120934444331154110805$, leaving
$125525719205690307887710195747413680$ below the minimum budget.
Run the complete check with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/priced_quarter.py
