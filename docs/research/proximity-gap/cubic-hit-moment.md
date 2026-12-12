# A cubic coefficient and concentrated hits at quarter rate

The [order-three interpolation argument](third-moment-orders.md)
applies to **every multiplicity partition** when the weight-eleven
coefficient of length three is present. A single signed height
variable accounts for both missing ordinate degree and all groups
of degree one. This leaves 333 cases, including the empty partition.

## Statement

Use the packed scalar setting on any injective grid in characteristic
$p\ge2^{254}$, with $n=2^{30}$, $k=2^{28}$, $D=k-1$ and
$474300000\le A\le474345000$. Let $G(X,Y_0,\ldots,Y_4)$ have total
jet degree 23, derivative weight 11 and last degree two. Require
$$
 B(X,Y_0)=[Y_3Y_4^2]G\ne0,\qquad
 0\le e=\Delta+11-23D\le33000000,
$$
where $\Delta$ is the degree with weights $1,D,D-1,\ldots,D-4$.
At site $a$ with mark $y_a$ let $g_a$ be the order in $T$ after
$X=a+T$, $Y_0=y_a+TZ_0$ and $Y_i=Z_{i-1}+TZ_i$ for $i>0$.

Count distinct polynomials $f$ of degree at most $D$ solving $G$
on their Hasse jets and admitting some set $I_f$ of exactly $A$
hits with
$$
 \sum_{a\in I_f}g_a\ge\Delta+A-D+4-U.                         \tag{1}
$$
The regular column requires $G_{Y_4}(X,j_4f)\ne0$ over the function
field. The combined column only requires that substituting the
first four slots leave a nonzero polynomial in $Y_4$.

| $U$ | $Q$ | Regular population at most | Combined population at most |
|---:|---:|---:|---:|
| 14000000 | 0.202 | 472656452077039135582933776728084 | 472656461101033484923375698024599 |
| 30000000 | 0.200461 | 9841461275540158211468872694366228 | 9841461463434114909751661823791455 |

Either row may be used for a fixed $G$. After charging that row,
all remaining words in its scope satisfy strict inequality in the
opposite direction to (1) on every choice of $A$ hits. The proof
does not require any further grading restriction on $G$.

## Two local orders

Write $\nu_1,\nu_2$ for the minima of $u+t,2u+t$ respectively on
the translated support $T^u(Y-y_a)^t$ of a bivariate polynomial.
These minima add under multiplication. Since $Y_3Y_4^2$ is the only
positive-slot monomial of weight eleven and length at most three,
the [variation lemma](cubic-variation.md#a-general-coefficient-lemma)
has $K_3=B$ and gives
$$
 \nu_1(B)\ge g_a-2-\mathbf1_{g_a\ge14}.
$$
In the last case $\nu_1(B)\ge11$. The
[top-weight estimate](top-jet-contact.md#statement) has length
and minimum length both three. Consequently
$$
 g_a\le\min\big(\nu_2(B),\
           \nu_1(B)+2+\mathbf1_{\nu_1(B)\ge11}\big).           \tag{2}
$$

## Factor groups and missing degree

Write $m=\deg_Y B\le20$. Exclude at most $m$ polynomial roots of
$B(X,f)$ over the function field. Fix one qualifying hit set per
remaining word, take any probability distribution on these words,
and put $p_a=\Pr(a\in I_f)$. Then
$$
 \sum p_a=A,\qquad \sum p_a g_a\ge22D+A-7-U+e.               \tag{3}
$$

Over the algebraic closure of the constants write
$B=c(X)\prod_i F_i^{\lambda_i}$, grouping the distinct primitive
factors of each multiplicity. Put $d_i=\deg_Y F_i$,
$E_i=\deg_{(1,D)}F_i-d_iD\ge0$, $h_a=\operatorname{ord}_a c$.
Then $\sum\lambda_i d_i=m$ and
$$
 \sum h_a+\sum\lambda_i E_i\le (20-m)D+e
$$
by $\deg_{(1,D)}B\le\Delta+11-3D$. At each site write
$a_i=\nu_1(F_i)$, $b_i=\nu_2(F_i)-a_i$.
Thus $0\le b_i\le\min(a_i,d_i-a_i)$ by primitivity. The
[simultaneous pair estimates](tight-quadratics.md#discriminants-on-all-fibres)
give, with $\delta=\mathbf1_{i=j}$ and sums over all sites,
$$
\begin{aligned}
 \sum p_a a_i&\le d_iD+E_i,\\
 \sum(a_i a_j+b_i b_j-\delta a_i)
 &\le d_i(d_j-\delta)D+(d_j-\delta)E_i+(d_i-\delta)E_j.      \tag{4}
\end{aligned}
$$
The required evaluations are nonzero by the exclusion. The factors
are pairwise coprime over the function field and separable since
their degrees are below characteristic.

Keep only the ordinary groups $J=\{i:d_i\ge2\}$. For the others
$b_i=0$. Write $s=\sum_{i\notin J}\lambda_i$ and set
$$
\begin{aligned}
 d_*&=20-\sum_{i\in J}\lambda_i d_i=s+20-m,\qquad \lambda_*=1,\\
 a_*&=\sum_{i\notin J}\lambda_i a_i,\qquad b_*=0,\\
 E_*&=\sum_{i\notin J}\lambda_i E_i-(20-m)D .
\end{aligned}
$$
Omit the extra group if $d_*=0$. We have $0\le a_*\le d_*$ and
$$
                  \sum h_a+\sum_{i\in J}\lambda_i E_i+E_*\le e.       \tag{5}
$$
Crucially $E_*$ can be negative, even when the omitted groups
are empty. It enters the evaluation bound exactly since
$d_*D+E_*=sD+\sum_{i\notin J}\lambda_i E_i$.
For each ordinary $i$, summing the corresponding cross-resultants
in (4) gives
$$
 \sum a_i a_*
 \le d_i(d_*D+E_*)+sE_i
 \le d_i d_*D+d_i E_*+d_* E_i .
$$
Thus (4) continues to hold for all evaluations and all pairs
except $(*,*)$. No polynomial with negative excess is asserted.

In this new indexing put $x=\sum\lambda_i a_i$, $y=\sum\lambda_i b_i$,
including the aggregate. Neither sum has changed, so (2) reads
$$
 g_a\le x+h_a+\min(y+h_a,\,2+\mathbf1_{x+h_a\ge11}).           \tag{6}
$$

## Exact moment check

We claim $\sum p_a^2>Qn$ for each row. Suppose instead that the
opposite weak inequality holds. For every partition of an integer
from zero through twenty in which each part occurs at least twice,
the [verifier](../../../scripts/probes/fourth_order_lists/cubic_hit_moment.py)
checks an integer certificate. Such a partition lists the ordinary
multiplicities $\lambda_i$ with repetitions $d_i$. It determines
$d_*$ as well.

Set $S=1000$. The local test at a site, writing $p'=p_a$, is
$$
 c+l p'+q(p')^2+H h_a+
 \sum_{i\le j}P_{ij}(a_i a_j+b_i b_j-\delta a_i)
 +p'\sum_i V_i a_i-Sp'g_a\ge0.                               \tag{7}
$$
Omit the aggregate diagonal. Only $l$ may be signed.
Use the table's pair and ordinary evaluation multipliers to compute
the coefficients $C_i$ of $E_i$ on the right sides of (4), initially
taking $V_*=0$. Choose $H$ as the maximum of $S$ plus the tabulated
bonus and all $\lceil C_i/\lambda_i\rceil$. Then set
$V_*=H-C_*\ge0$ if present. This makes the final coefficient of
the signed $E_*$ **exactly** $H$. The ordinary coefficients need
only be at most $H\lambda_i$.

For all possible local minima in the stated ranges take $g_a$ equal
to the upper bound in (6). For $h_a\ge3$ its bonus over $x+h_a$
changes only when $x+h_a$ reaches eleven. Elsewhere an extra content
order increases (7) by $H-Sp'\ge0$. Thus it suffices to test
$0,1,2,3,\max(0,11-x)$. Choose the least nonnegative integral $c$
sufficient for all cases by checking the endpoints of $[0,1]$ and
any interior quadratic minimum.

Sum (7) using (3)–(5) and cancel $Se$. The resulting contradiction
requires
$$
 S(22D+A-7-U)>
 cn+lA+qQn+(H-S)33000000+
 D\left[\sum P_{ij}d_i(d_j-\delta)+\sum V_i d_i\right].
$$
This is affine in $A$. The minimum differences over all 333 rows
and both endpoints, divided by $S$ and rounded down, are **251986**
and **697553** respectively. This proves the claim without using
the equation or regularity of the trajectories.

## Interpolation and population

Use [minimum-norm interpolation](third-moment-orders.md#from-the-minimum-norm-to-a-common-equation)
on the retained words, taking orders $\lfloor M+L(p_a-A/n)\rfloor$
from the least-norm point of the convex hull of the chosen hit
vectors. The preceding argument gives the required bound for this
distribution. The auxiliary of total degree cap $v$ and weight cap
$W$ omits $Y_4$. The exact lower bounds for interpolation dimension
minus rank are as follows.

| $Q$ | $(M,W,v,L)$ | Surplus at least |
|---:|---|---:|
| 0.202 | $(1200,964,2163,1722)$ | 3111834739757140089 |
| 0.200461 | $(25000,20067,45066,35870)$ | 12011084111682808743848 |

Use the [proper intersection with the prior equation](third-moment-orders.md#proper-intersection-and-population)
in filtration $(23,12)$. In particular the recurrence uses the
fourth-order equation. Write $\Phi=6[12(23W+11v)+44\cdot11W]$.
The regular charge is $20+4\Phi(k+80)^3$. The combined charge adds
$\lceil\Phi(1+2B_0+4B_0^2)\rceil$ with $B_0=kn/474300000$.
This includes the twenty possible exclusions once in each population
bound. The verifier reuses the exact rank counts and checks the
differential chart hypotheses numerically.

~~~sh
python3 -B scripts/probes/fourth_order_lists/cubic_hit_moment.py
~~~

The algebraic proof remains written. This calculation covers the
length-three branch only.
