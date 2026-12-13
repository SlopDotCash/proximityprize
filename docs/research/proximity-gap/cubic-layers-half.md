# The leading cubic coefficient at 722,000,000 agreements

Use the [active-product setting](active-products.md) with $n=2^{30}$,
$k=2^{29}$, $D=k-1$, $A=722000000$, any injective grid, any positive
interleaving width and a prime field of size at least the BLS scalar
prime. Work over the packed coefficient field $F$ and $K=F(X)$.
Consider one active irreducible factor $H$ of last degree three and
derivative weight twelve, in primitive polynomial form. Then
$C=[Y_4^3]H$ involves only $X,Y_0$. Put $M=\deg_{Y_0}C$.

**If more than $145\cdot10^{36}$ remaining trajectories lie on this
factor, then $M\ge18$ and its total jet degree is at least 21.**
In fact the bounds below apply to the regular trajectories left after
the maximizing cofactor and last-partial cuts. They allow arbitrary
multiplicities in $C$ and arbitrary coefficient heights.

| $M$ | Moment threshold $Q$ | Population at most |
|---|---:|---:|
| 0–16 | $23/50$ | 6037857170339841045896002765455360 |
| 17 | $4591/10000$ | 11104848805207532841610639435969878 |

A cubic uses the whole active last-degree allowance. Thus if it occurs
in the overflow branch of the cited calculation it alone must carry
at least $147694353600717059128559669994002043836$ remaining words.
The smaller population requirement above also allows additional cuts.
This is a written exclusion through degree 17. At degree 18 the moment
inequalities admit a numerical example described below.

## The leading coefficient at a mark

Write $\Delta=\Delta(H)$ for discounted degree with weights $1,D-i$
on $X,Y_i$ respectively. On each remaining trajectory $f$ we have
$C(X,f)\ne0$ by the third last-slot partial. Choose any set $I_f$
of exactly $A$ hits. The free orders $g_a=g_a(H)$ satisfy
$$
 \sum_{a\in I_f}g_a\ge\Delta+e .
$$
Use $e=139525071$ from [the leading partial test](active-products.md#mixed-partials-and-the-active-product)
through degree 16. For $M=17$ use $e=145613431$ since $Y_0^{17}Y_4^3$
forces total jet degree at least 20. Indeed the Q row with shifts
$(20,12,3)$ gives the latter ceiling by the same degree filtration.

At $(a,y_a)$ let $\nu_j(P)$ minimize $ju+t$ over nonzero terms
$T^u V^t$ of $P(a+T,y_a+V)$. These orders add on products. Then
$$
 g_a\le\nu_2(C),\qquad
 g_a\le\nu_1(C)+\min(3,\lfloor\nu_1(C)/4\rfloor).            \tag{1}
$$
The first follows from [top-weight contact](top-jet-contact.md#statement)
at $s=4,W=12,q=3$ with monomial $Y_4^3$ and $r=h=3$.
For the second, use the backward chart
$Y_0=y_a+TY_1-T^2Y_2+T^3Y_3-T^4Y_4+T^5 Z$.
The coefficient of $T^b$ has $Z$-degree at most $\lfloor b/5\rfloor$,
and $b\ge g_a$ by the integral triangular chart change. Return to the
forward chart $Y_i=U_{i-1}+TU_i$ for $1\le i\le4$, $Z=U_4$.
To reach $U_4^3$ costs at least $3-\min(3,\lfloor b/5\rfloor)$ further
powers of $T$. The resulting coefficient is exactly
$T^3 C(a+T,y_a+TU_0)$. Hence
$\nu_1(C)\ge g_a-\min(3,\lfloor g_a/5\rfloor)$ by monotonicity.
This implies the second bound since $\nu_1(C)\ge4g_a/5$.

## Evaluation and discriminant inequalities

Factor over an algebraic closure of the constant field and write
$$
 C=c(X)\prod_i F_i^{\lambda_i},\qquad
 d_i=\deg_{Y_0}F_i,\qquad E_i=\deg_{(1,D)}F_i-d_iD\ge0 .
$$
Use primitive squarefree groups of positive ordinate degree.
Group the irreducibles of equal multiplicity together to get mutually
coprime groups. Alternatively, write the multiplicities in binary
and for each bit take the product of all irreducibles using that bit,
with $\lambda_i$ the bit value. These groups can overlap, so in this
representation use only diagonal discriminants.

At a site suppress its index and put
$$
 h=\operatorname{ord}_a c,\quad a_i=\nu_1(F_i),\quad
 b_i=\nu_2(F_i)-a_i,\quad x=\sum_i\lambda_i a_i,\quad y=\sum_i\lambda_i b_i .
$$
Primitivity gives a nonzero term at $T=0$, so $\nu_2(F_i)\le d_i$.
Also $\nu_1\le\nu_2\le2\nu_1$. Thus $0\le a_i\le d_i$,
$0\le b_i\le\min(a_i,d_i-a_i)$. By (1),
$$
 g_a\le G=x+h+\min(y+h,\lfloor(x+h)/4\rfloor,3).             \tag{2}
$$

For **any** distribution on the remaining words let $p_a=\Pr(a\in I_f)$.
Since $F_i(X,f)$ is nonzero, evaluation and root counting give
$$
 \sum_a p_a a_i\le d_iD+E_i .                               \tag{3}
$$
For a group paired with itself or two coprime groups put
$\delta=\mathbf1_{i=j}$. We also have
$$
 \sum_a(a_i a_j+b_i b_j-\delta a_i)
 \le Dd_i(d_j-\delta)+(d_j-\delta)E_i+(d_i-\delta)E_j.       \tag{4}
$$

Indeed homogenize the ordinate after translating the mark to zero.
A common substitution $V\mapsto V/(1+cV)$ with the homogeneous
denominator cleared has determinant one, fixes zero and makes both
leading coefficients units at the site for generic constant $c$.
Primitivity ensures such a choice. This preserves both minima by
the invertible local substitution and preserves the binary resultant
and discriminant. In a valued splitting field let $N_i(t)$ count
roots of valuation at least $t$, normalizing $\operatorname{ord}T=1$.
All roots are integral. By multiplicativity, each root of valuation
$v$ contributes $\min(jv,1)$ to $\nu_j$, so
$$
 \int_0^{1/2}N_i=(a_i+b_i)/2,\qquad
 \int_{1/2}^1N_i=(a_i-b_i)/2.
$$
The root differences have valuation at least the minimum of the
individual valuations. Integrating $N_i N_j$ on each half interval
gives at least the product of their integrals divided by the interval
length, since both functions decrease. Summing and removing diagonal
root pairs when $i=j$ gives the left summand in (4) as a lower bound
on the local order of the resultant or discriminant.

These polynomials are nonzero by coprimality or squarefreeness and
the characteristic bound. Globally the resultant has coefficient
degrees $d_j,d_i$ and index weight $d_i d_j$ under scaling the
ordinate. For the discriminant these are total coefficient degree
$2(d_i-1)$ and index weight $d_i(d_i-1)$. Since coefficient $t$
of $F_i$ has degree at most $(d_i-t)D+E_i$, these give the right
side of (4). We can omit the trivial diagonal at $d_i=1$.

## Checking the moment for all distributions

The weight of $Y_4^3$ gives
$\deg_{(1,D)}C\le\Delta-3(D-4)$. Thus
$$
 \sum_a (p_a G-h)-\sum_i\lambda_i(d_iD+E_i)\ge3(D-4)+e .    \tag{5}
$$
For each allowed pair $i\le j$ choose a nonnegative multiplier
$P_{ij}$ for (4). Choose $R_i\ge0$. Define $u_i$ by starting at
$R_i$ and, for every pair, adding $(d_j-\delta)P_{ij}$ to $u_i$
and $(d_i-\delta)P_{ij}$ to $u_j$, including both additions on the
diagonal. Require $u_i\le\lambda_i$. Put
$$
 L=G-x+\sum_i u_i a_i,\qquad
 J=h+\frac Dn\sum_i R_i d_i+
 \sum_{i\le j}P_{ij}
 \left(a_i a_j+b_i b_j-\delta a_i+\frac Dn d_i(d_j-\delta)\right).
$$
Then $\sum_a(p_aL-J)\ge3(D-4)+e$. Indeed the cost subtracted from
$\sum_a(p_aG-h)$ is bounded using (3) with coefficients
$\lambda_i-u_i$ and (4) with coefficients $P_{ij}$. This costs
at most $\sum_i(\lambda_i(d_iD+E_i)-R_iE_i)$, as needed by (5).

Suppose $\sum p_a^2\le nQ$. For real $z$ and $q>0$ define
$\Psi_q(t)=\max_{0\le p\le1}(tp-qp^2)$, equal to $0,t^2/(4q),t-q$
on the ranges separated by $0,2q$. Since $\sum p_a=A$,
$$
 3(D-4)+e\le zA+qnQ+n\max_{\rm states}(\Psi_q(L-z)-J).
$$
It suffices to test $h=0,\ldots,12$. Beyond that point the bonus
in (2) is three and increasing $h$ changes $pL-J$ by $p-1\le0$.

The [certificate](../../../scripts/probes/fourth_order_lists/cubic_layers_half.json)
uses keys listing multiplicity times degree in increasing multiplicity
order. The empty key represents pure content. Each row contains a
positive denominator followed by scaled $z,q$, the scaled $P_{ij}$
in lexicographic order omitting trivial diagonals, and the scaled $R_i$.
The verifier enumerates every partition of $M$ (repeat each irreducible
multiplicity once per unit of ordinate degree), accepting either its
ordinary grouping or a binary grouping with zero off-diagonal charges.
It checks all 528 rows with integers and exact fractions. The minimum
contradiction margins rounded down are 717887 through degree 16 and
3121146 over all 297 partitions at degree 17. This proves the strict
moment bound for every distribution.

## One third-order equation and its population charge

Use [the minimum-norm interpolation](third-moment-orders.md#from-the-minimum-norm-to-a-common-equation)
at the present $A,D$, with the following caps on weight and total
degree in slots zero through three.

| $M$ | $m$ | $W$ | $v$ | $\ell$ | Surplus floor |
|---|---:|---:|---:|---:|---:|
| 0–16 | 1800 | 1040 | 2420 | 1944 | 15063905733171019216 |
| 17 | 3300 | 1914 | 4438 | 3562 | 64269073072086045980 |

Minimize the squared norm of the marginals, put $s=A/n$ and
$V=\sum_a(p_a-s)^2/n>Q-s^2$. First variation toward each hit
indicator gives $\sum_{I_f}(p_a-s)\ge nV$. The orders
$\lfloor m+\ell(p_a-s)\rfloor$ are nonnegative and sum to at least
$(m-1)A+\ell nV$ on every chosen set.

Here $v<m+W-1$. Use the **larger** [triangular rank](third-moment-orders.md#local-column-orders)
allowing every nonnegative exponent of $Y_0$ for each positive-slot
triple. At order $m$ this equals the rank bound $R(m)$ with cap
$m+W-1$, since exponents at least $m$ contribute zero. For the
varying orders use the unbounded sum, locally finite and with slope
jumps bounded by the number $N$ of positive-slot triples. For the
global monomial count $Z$ and total-degree sum $P$ use the actual
cap $v$. Removing each total degree $t>v$ from the enlarged support
loses exactly $N$ columns of degree $t$, since $v\ge W$.

Thus the same slope estimate, with $2Z>N\ell$, gives surplus at least
$$
 (m-1)AZ-DP-nR(m)+
 n\left[(Q-s^2)(Z\ell-N\ell^2/2)-N(\ell+1)/2\right]>0 .
$$
This yields a nonzero equation on the first four slots vanishing on
all the trajectories, by the strict discounted cutoff
$(m-1)A+\ell nV$ and root counting on each chosen set.

The equation is coprime to $H$ over $K$ since it omits $Y_4$.
At weight twelve the [active degree table](active-products.md#one-definition-and-three-tests)
gives total degree at most 40. On the regular open the
[proper section bound](eliminant-population.md#the-proper-section-by-the-eliminant)
therefore costs at most
$$
 \left\lceil\phi(40,12;v,W)\,\frac83(k+80)^3\right\rceil .
$$
The Taylor graph uses $H$. The second equation fits below level
$k-2600$ and the computed ceiling is below the minimum budget, hence
below the characteristic. This gives the two opening ceilings. For
a population already retained after the active cuts this is a bound
on that population itself, without charging the earlier cuts again.

## A feasible moment relaxation at degree eighteen

Consider a formal pattern $C=cF_1^3$ with $d_1=6,E_1=0$.
Take the following site and marked-hit totals and use uniform
marginals within each row.

| Sites $s_i$ | Hits $t_i$ | $a_1$ | $b_1$ | $h$ | $g$ |
|---:|---:|---:|---:|---:|---:|
| 869730878 | 561905096 | 4 | 1 | 0 | 15 |
| 150323855 | 111239652 | 5 | 1 | 0 | 18 |
| 53687091 | 48855252 | 6 | 0 | 3 | 24 |

The totals are $n,A$, and (2) is tight on every row.
The evaluation sum is at most $6D$ and the discriminant sum with
row costs $13,21,30$ is at most $30D$. With
$\Delta=21D-12+3\cdot53687091=11435350392$ the excess is
$168065832$, between the Q-row degree-21 lower bound $147123905$
and $\gamma=185129093$. Yet $\sum_i t_i^2/(ns_i)$ is between
$0.45616$ and $0.45617$, below both required moments.
This obstructs extending these numerical inequalities unchanged.
It supplies neither an actual factor nor a list of trajectories.

Run the [verifier](../../../scripts/probes/fourth_order_lists/cubic_layers_half.py)
with assertions enabled. It uses the adjacent JSON certificate,
the active degree-layer counter and the order-three progression sums.

    python3 -B scripts/probes/fourth_order_lists/cubic_layers_half.py
