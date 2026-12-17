# Hit moments for the half-rate linear factor

There are two bounds here. The moment argument applies to selected
words with nearly maximal contact at small degree excess. At the
specific agreement count of [reduced half](reduced-half.md), two
quotient supports cover the remaining regular words as well.

## Scope

Use the packed scalar setting of [half cuts](half-cuts.md) with
sponsor characteristic $p$, any injective grid, $n=2^{30}$,
$k=2^{29}$, $D=k-1$ and $723000000\le A\le723500000$.
Fix $G(X,Y_0,\ldots,Y_4)$ of total jet degree 16, maximum derivative
weight 8 and last degree 1. Let $\Delta$ denote its degree with
weights $1,D,D-1,\ldots,D-4$ and set
$$
 e=\Delta+8-16D\ge0,\quad U=5000000,\quad \gamma=A-D+4.
$$
Write $g_a$ for the forward order at received point $(a,y_a)$ under
$X=a+T$, $Y_0=y_a+TZ_0$, $Y_i=Z_{i-1}+TZ_i$ for $i>0$.
Count distinct polynomials of degree at most $D$. A regular solution
has $G(X,j_4f)=0$ and $G_{Y_4}(X,j_4f)\ne0$ over the function
field, using Hasse jets.

* **Tight words.** Suppose $e\le\lfloor n/5\rfloor$. For each word
  require some choice $I_f$ of $A$ hits with
  $\sum_{a\in I_f}g_a\ge\Delta+\gamma-U$. After discarding at most
  13 words, every distribution on the remaining words has normalized
  hit second moment **greater than 0.458** for any fixed qualifying
  choices. These words satisfy one common equation of order at most
  three. The number of regular solutions meeting this condition,
  including exclusions, is at most **996483743099279924361619691878711**.
* **Full regular population.** At $A=723288418$, assume further that
  $G$ is irreducible over the function field in the jet variables and
  $\Delta+4<p$. For any $e$, at most
  **9322629441193913223119654327816901** regular solutions have at
  least $A$ hits. This bound uses a separate argument for the other
  words. It applies to one terminal factor.

## A local estimate sensitive to length

Choose any weight-eight positive-slot monomial in $G$ of shortest
length $r$ and call its nonzero bivariate coefficient $B(X,Y_0)$.
Here $3\le r\le8$ since only one fourth slot is available.
For every translated term $T^u(Y_0-y_a)^j$ of $B$,
$$
                  g_a\le j+r+u-L_r(u).                       \tag{1}
$$
Use the following entries from index zero and then zeros.
Write $c_r=\min_{u\ge0}(u+L_r(u))$.

| $r$ | $L_r$ | $c_r$ |
|---:|---|---:|
| 3 | 3, 2, 1 | 3 |
| 4 | 4, 2, 1, 1 | 3 |
| 5 | 5, 3, 2, 1, 1 | 4 |
| 6 | 6, 3, 2, 1, 1, 1 | 4 |
| 7 | 7, 4, 2, 2, 1, 1, 1 | 4 |
| 8 | 8, 4, 2, 2, 1, 1, 1, 1 | 4 |

Use the [top-weight grouping](top-jet-contact.md) after translating
the ordinate to zero. Take the block of total jet degree $t=j+r$
and derivative weight minus coefficient exponent $8-u$. These
indices separate outputs too, since the second index decreases by
$t$ on forward substitution. In translated variables put
$H_i=(-1)^iT^iY_i$ and $V_i=\sum_{l=0}^i H_l$. The block is
$T^{u-8}$ times a homogeneous polynomial in $H$. Its $H$-weights
lie in $[8-u,8]$, and $V_i$ substitutes to $(-1)^i T^{i+1} Z_i$.
Therefore its $V$-weights are at least $g_a+8-u-t$ and at most
eight. Both bases allow at most one last slot. This proves (1)
when $L_r(u)=0$.

For a positive entry $L=L_r(u)$, a violation would require
$V$-weights at least $9-L$. Set $H_0=V_0=1$, which retains all
coefficients at fixed degree, then enlarge to arbitrary degrees.
Use as columns all $V$-monomials of weights $9-L$ through eight
with at most one $V_4$. Expand by $V_i=1+H_1+\cdots+H_i$.
The rows of $H$-weight below $8-u$ must vanish on the coefficient
vector, as must the weight-eight rows of length below $r$ by
minimality. The [verifier](../../../scripts/probes/fourth_order_lists/linear_hit_moment.py)
checks that these rows span every weight-eight row of length $r$,
contradicting the chosen term. It uses rational elimination with
each pivot numerator and denominator nonzero of magnitude below
$2^{200}$, hence invertible in sponsor characteristic.

## Removing degree-one groups

Discard the polynomial roots of $B(X,f)$, at most
$m_0=\deg_Y B\le16-r\le13$. Over the algebraic closure of the
constant field write $B=c(X)\prod_i F_i^{\lambda_i}$, grouping
primitive factors of equal multiplicity. Set
$$
 d_i=\deg_Y F_i,\qquad E_i=\deg_{(1,D)}F_i-d_iD,\qquad
 h_a=\operatorname{ord}_a c.
$$
Then $\sum_i\lambda_i d_i=m_0$ and
$\sum_a h_a+\sum_i\lambda_i E_i\le(16-r-m_0)D+e$ by weighted degree
additivity. The $F_i$ have disjoint simple roots over the algebraic
closure of the function field since their degrees are below $p$.

At a site suppress its index and set
$a_i=\min(u+j)$, $a_i+b_i=\min(2u+j)$ on the translated support
of $F_i$. Thus $0\le b_i\le a_i$ and $a_i+b_i\le d_i$ by primitivity.
Let $s_i$ be the multiplicity of the received ordinate on the
specialized fibre of $F_i$. Then $a_i+b_i\le s_i\le d_i$.
When $d_i=1$ we have $b_i=0$ and $s_i=a_i$, since the first
minimum is positive exactly at a marked root.

Fix a probability distribution on the retained words and write
$p_a=\Pr(a\in I_f)$. Then $\sum p_a=A$ and
$\sum p_a a_i\le d_iD+E_i$ by the nonzero evaluations at hits.
For $J=\{i:d_i>1\}$ define
$$
\begin{aligned}
 m&=\sum_{i\in J}\lambda_i d_i,\quad
 x=\sum_{i\in J}\lambda_i a_i,\quad y=\sum_{i\in J}\lambda_i b_i,\\
 g'&=\left(g-\sum_{i\notin J}\lambda_i a_i\right)_+,\qquad
 E=(16-r-m_0)D+e-\sum_{i\notin J}\lambda_i E_i .
\end{aligned}
$$
Subtracting the degree-one evaluations from the tight contact
requirement gives
$$
\begin{aligned}
 \sum p_a g'_a&\ge(r+m-1)D+A-4-U+E,\\
 \sum h_a+\sum_{i\in J}\lambda_i E_i&\le E\le(16-r-m)D+\lfloor n/5\rfloor.
                                                               \tag{2}
\end{aligned}
$$
By (1) and additivity of both minima on products,
$$
 g'\le\min(x+h+r,\ x+y+2h+r-c_r,\ m+r+h-L_r(h)).             \tag{3}
$$
For the third term take the coefficient of $T^h$ of least
ordinate exponent in $B$. Its exponent is $\sum\lambda_i s_i$.
After subtraction the contribution from degree-one groups cancels
exactly. In particular at $h=0$ we have
$g'\le\sum_{i\in J}\lambda_i s_i$. The three ceilings are
nonnegative, so truncating from below at zero is harmless.

## A strict discriminant inequality

For $i,j\in J$, $i\le j$, put $\epsilon=\mathbf1_{i=j}$. Use
$$
\begin{aligned}
 C_{ij}&=a_i a_j+b_i b_j-\epsilon a_i+
 \epsilon\mathbf1_{\{h=0,\ g'>m-\lambda_i(d_i-a_i-b_i)\}},\\
 \sum_a C_{ij}&\le d_i(d_j-\epsilon)D+
             (d_j-\epsilon)E_i+(d_i-\epsilon)E_j.             \tag{4}
\end{aligned}
$$
Without the indicator this is the [two-interval resultant and
discriminant bound](tight-quadratics.md#discriminants-on-all-fibres).
On the indicated diagonal sites the preceding bound on $g'$ forces
$s_i>a_i+b_i$, even allowing every other group its full degree.
After the common projective ordinate change making leading
coefficients units at the site, the marked multiplicity is unchanged.
The number of local roots of valuation at least $t$ is $s_i$ for
sufficiently small positive $t$, while its mean on $(0,1/2)$ is
$a_i+b_i$. The function is therefore nonconstant on this half up
to null sets. The integral of its square strictly exceeds the bound
from the square of its mean. Subtracting the same self-pair term
$a_i$ gives strict inequality for the discriminant order, hence a
gain of at least one by integrality.

## The moment certificate

Suppose $\sum p_a^2\le0.458n$. For each $r$ and partition of
$m\le16-r$ with every part occurring at least twice, the script
supplies multipliers $c,s,q,w,u_{ij},v_i$, nonnegative except
possibly $s$. This includes $m=0$. With $M=10^8$ it verifies
pointwise for $0\le p_a\le1$ that
$$
 c+sp_a+qp_a^2+\sum u_{ij}C_{ij}
   +p_a\sum v_i a_i+(M+w)h-Mp_a g'\ge0.                      \tag{5}
$$
Enumerate the pairs of minima in their stated integer ranges.
Check the largest $g'$ allowed by (3) and each indicator threshold
at or below it,
since between jumps (5) decreases with $g'$. For $h\ge r$ the
ceiling is $x+h+r$ and an extra content order adds at least
$M(1-p_a)+w$ to the left side. Thus $0\le h\le r$ suffices.
Each quadratic is checked at both endpoints and any interior minimum.

Sum (5), applying (4), the evaluation bounds and the assumed moment
cap. The coefficient of each $E_i$ is checked to be at most
$(M+w)\lambda_i$. By (2) the resulting upper bound on
$M\sum p_a g'_a$ is
$$
 cn+sA+0.458qn+\sum u_{ij}d_i(d_j-\epsilon)D+
 \sum v_i d_iD+(M+w)E.
$$
Subtract this from $M$ times the lower bound in (2), using the upper
limit for $E$ in the remaining $-wE$ term. The difference is affine
in $A$ and positive at both endpoints. Over 233 cases its minimum
divided by $M$ rounds down to 5,522,581. This proves the moment
claim for every distribution without using regularity.

## Common equation for tight words

Apply the [order-three interpolation calculation](third-moment-orders.md#from-the-minimum-norm-to-a-common-equation)
with the present $D$ and $Q=0.458$. Concretely, a minimum-norm
point $p$ of the convex hull of the selected hit vectors satisfies
$\sum_{a\in I_f}(p_a-A/n)\ge nV$ for every retained word, where
$V=\sum(p_a-A/n)^2/n>Q-(A/n)^2$. Use orders
$\lfloor m_*+L(p_a-A/n)\rfloor$ with
$$
             (m_*,L,v,W)=(10000,10744,13470,5950).
$$
These are nonnegative. The order-three support has total degree cap
$v$ and weight cap $W$. Because $v<m_*+W-1$, use the
[triangular count](triangular-count.md) with fourth-slot cap zero
and the actual total degree limit for the rank. The number $N$ of
positive triples, number $Z$ of jet columns, sum $P_1$ of their
degrees and local rank bound $R$ at $m_*$ are
$$
 (5861577712,\ 62975692107264,\ 507309354616255016,\ 171787888402806734).
$$
The interpolation surplus is bounded below by
$$
 (m_*-1)AZ-DP_1-nR+
 n\left[(Q-(A/n)^2)(ZL-NL^2/2)-N(L+1)/2\right].
$$
The variance coefficient is positive. This concave expression at
the two endpoints rounds down to 92133685792921125966046 and
179109191790876025245610. The resulting common nonzero equation
omits $Y_4$, so cuts properly on the regular graph of $G$.

## Population from a proper high-contact cut

Suppose each regular target admits $A$ hits of total contact
strictly above $\Delta+4$, and $\Delta+4<p$. The latter holds
automatically in the tight range, and $\gamma-U>4$. Over the
function field at a transcendental Taylor centre the
[saturated-contact theorem](saturated-contact.md) makes the
differentials of the four Taylor tails $c_k,\ldots,c_{k+3}$
independent at the targets on the regular graph.

Use slot weights $1,9,17,25,33$, so $G$ has weighted degree at
most 80 and $S=G_{Y_4}$ at most 47. Put
$$
 \mathcal L=\partial_X+\sum_{i<4}(i+1)Y_{i+1}\partial_{Y_i},
 \quad B_0=\mathcal LG,\qquad
 \mathcal V=S\mathcal L-B_0\partial_{Y_4}.
$$
Then $\mathcal V$ raises weighted degree by at most 55.
Since $S$ omits $Y_4$, $\mathcal VS=S\mathcal LS$. Differentiating
$c_{4+j}=N_j/S^j$ along the graph by $\mathcal V/S$ gives
$$
 N_1=-B_0/5,\qquad
 (5+j)N_{j+1}=(\mathcal V-j\mathcal LS)N_j .
$$
Thus the numerator degrees are at most $33+55j$ and the four
tails clear in degree $T=33+55(k-1)$.

Let an auxiliary of caps $(v,W)$ vanish at the targets and cut
the regular graph properly. The intersection has dimension at most
three. On it the four tail numerators have zero-dimensional common
locus locally at every target by the independent differentials.
Take three generic linear combinations successively, avoiding
identical vanishing on each positive-dimensional component through
a target. Such choices exist over the infinite function field
or its algebraic closure. This isolates all targets, including
when the auxiliary itself is singular there.

Over the algebraic closure shift the coordinates and take the finite
cover $Y_i=\xi_i+Z_i^{1+8i}$, avoiding target coordinates with the
shifts. Each target has $9\cdot17\cdot25\cdot33$ distinct isolated
lifts. The weighted caps bound the ordinary degrees upstairs.
Affine Bézout on isolated points gives the population ceiling
$$
 \mathcal B(v,W)=
 \left\lceil\frac{80(v+8W)T^3}{9\cdot17\cdot25\cdot33}\right\rceil .
$$
For tight words use $13+\mathcal B(13470,5950)$, adding the possible
coefficient roots once.

## Completing the fixed terminal cell

Now take $A=723288418$, $\gamma=186417511$ and the irreducibility
and characteristic hypotheses of the full result. Strip any scalar
content in $F[X]$ first, recalculating $\Delta,e,g_a$ for the
primitive equation. This preserves the regular solutions and jet
degrees and can only decrease $\Delta$. The full result allows
every excess. For every choice
of $A$ hits on a regular solution the contact sum is at most
$\Delta+\gamma$ by the separant degree bound. Use the
[graded quotient comparison](graded-tilt.md#the-quotient-test)
with the [stronger half supports](stronger-half.md). In the grading
$3t+2x$ the factor has degree at least $48$ by its degree-sixteen
term. Each successful test supplies one proper auxiliary for the
indicated population since there is only one irreducible factor.

| Support $(m,W,v,c,C)$ | Allowance over $\Delta$ | Excess lower bound | Surplus minus loss |
|---|---:|---:|---:|
| $(64000,46476,86272,8678,302201)$ | $\gamma$ | $\lfloor n/5\rfloor$ | 71786065992024993844139543639 |
| Same | $\gamma-U$ | 0 | 1955366527244053439516351738139 |
| $(1100,796,1483,110,5193)$ | 4 | 0 | 1929994226258771576103 |

For $e\ge\lfloor n/5\rfloor$ the first test covers all words.
Otherwise charge the tight words above, and use the second test on
the rest. In either case charge only the words with some chosen
contact above $\Delta+4$ to the corresponding quotient auxiliary
via $\mathcal B(86272,46476)$. These alternatives use this charge
once for fixed $G$.

The last test covers all remaining words with contact at most
$\Delta+4$. Use the [three-dimensional regular chart](differential-cuts.md#a-three-dimensional-component)
as in [the order-three proper intersection](third-moment-orders.md#proper-intersection-and-population)
with filtration caps $(16,9)$. The auxiliary may now involve $Y_4$,
but the quotient comparison gives coprimality with $G$. The charge
is $4(k+80)^3\Phi(16,9;16,8;1483,796)$ using
[the cylinder degree](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product).
Here $n/A<6$, $n/(A-k)<10$, both initial levels are below $k-2600$,
and this charge is below $2^{254}$.

| Contribution | Ceiling |
|---|---:|
| Tight population with exclusions | 996483743099279924361619691878711 |
| Other high-contact population | 7474525512345147335051101170063758 |
| Light | 851620185749485963706933465874432 |
| Total | 9322629441193913223119654327816901 |

Run the exact arithmetic check from the repository root.

~~~sh
python3 -B scripts/probes/fourth_order_lists/linear_hit_moment.py
~~~

The reductions and population argument are written. No global
change of decoding threshold follows here.
