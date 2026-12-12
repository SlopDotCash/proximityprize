# Two multiplicities at half rate

On every injective evaluation grid of length $n=2^{30}$ over a prime
field $p\ge P_{\rm BLS}$, with $k=2^{29}$ and any positive interleaving
width, at most $\lfloor p/2^{128}\rfloor$ words have **723,273,738
agreements** or more with any fixed centre. Thus **350,468,086 errors**
are safe and the first failure is at least **350,468,087**. The gain
over [the preceding argument](reduced-half.md) is 14,680 errors.
This is a computer-assisted written proof. The crossing is open.

## Why combine two multiplicities?

At a received point, ordinary multiplicity measures the contact a
coefficient guarantees on hits. A second multiplicity, giving the
horizontal variable weight two, can see additional contact. At
half rate the latter alone can use up the whole discriminant budget.
For instance choose $2D$ sites $S$ with received values zero, where
$D=k-1$, and use
$$
              P=Y^2-\prod_{a\in S}(X-a).
$$
It is irreducible over the rational function field since the product
has simple zeros. Its height with weights $1,D$ is $2D$. At every
chosen site its two multiplicities are one and two. Thus the
[shifted bound](shifted-quarter.md#removing-a-fixed-amount-from-each-mark)
at scale two is attained, with residual sum $2D$. This example only
tests the coefficient inequality.

The point of combining the multiplicities is that a branch cannot
supply their difference free of charge. The two parts of the
valuation integral can be bounded separately, as in the
[simultaneous pair argument](cubic-discriminant.md#simultaneous-pair-bounds).
We use that information before selecting which sites deserve larger
interpolation orders. This also works if the top coefficient is
a power. The common set of sites is computed from the equation and
the received word alone.

## Schedule

Use the [packed scalar setup](half-cuts.md) with $A=723273738$ and
$\gamma=A-D+4=186402831$. Denote the total jet degree, number of
positive-slot factors and derivative weight of a monomial by $t,x,b$.
Use caps $W,v,c,C$ on $b,t$, last degree and $3t+2x$ respectively.

| Stage | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2340 | 1721 | 3113 | 430 | 11032 |
| Light | 1100 | 796 | 1483 | 116 | 5193 |
| Middle | 48000 | 34560 | 64704 | 4560 | 226560 |
| Linear | 160000 | 116192 | 215680 | 21696 | 755504 |
| Adaptive | 96000 | 68947 | 129408 | 8928 | 452832 |
| Mixed | 192000 | 137894 | 258816 | 17856 | 905664 |

Keep primary multiplicity 33. The strict cutoff $mA-32(A-D)$ is
$1686495656456>Dv$, with margin $28102443746463360$ for the two
independent equations. At $A-1$ this particular comparison has
margin $-56104620496905984$. The caps on the initial squarefree
last-slot product become $(94,52)$ and the outside charge uses
$(188,104)$. The [previous Light and Middle tests](reduced-half.md#interpolation-and-the-quadratic-comparison)
have respective minimum margins $32822560657016133831$ and
$5835931574796000755080683947$.

Write $(d,w,q,\mu)$ for the current product's total, weight, last
and graded degrees. Write $\Delta$ for its degree with weights one
on $X$ and $D-i$ on $Y_i$. Write $g_a$ for the forward contact
at site $a$. On any $A$ chosen hits $I$ of a regular solution off
the other factors, $s_I=\sum_{a\in I}g_a\le\Delta+\gamma$.

### A common comparison

The calculations below use the [signed quotient proof](adaptive-order.md#changing-the-starting-orders).
For fixed nonnegative marks $w_a$ suppose
$$
                    s_I\le\Delta+\gamma-R+\sum_{a\in I}w_a .
$$
Start at orders $m+l w_a$. Subtract $i g_a$ and take positive
parts at step $i$. The strict global cutoffs
$$
          L_i=mA-i(\Delta+\gamma)+\min(i,l)R
$$
are covered by the hit orders, using the marked inequality
$\min(i,l)$ times and the ordinary one for the rest. In all
applications $R$ and $lw_a$ are integers. The signed width
difference before taking positive parts is $\gamma-R$ in the
first $l$ steps and $\gamma$ afterwards.

Let $S$ be the ordinary initial surplus at $m$ with the
[positive-width correction](joint-quarter.md#a-correction-for-negative-coefficient-widths).
Let $Z$ be the initial jet count. For marks at most $b_*$ use
the secant slope $\rho$ between orders $m$ and $m+l b_*$ in the
convex triangular rank bound on the same support. The additional
local rank cost is at most $l\rho\sum_a w_a$.

Write $Z(v',W',c',C')$ for the jet count with the indicated caps,
zero for a negative cap. If the actual $(d,w,q,\mu)$ has fixed
$w,q$ and $d_-\le d\le d_+$, $\mu_-\le\mu\le\mu_+$,
$\Delta_-\le\Delta\le\Delta_+$, $R_0\le R\le R_+$, use
$$
\begin{aligned}
 T_-&=\sum_{i=1}^l Z\left(
 \min(v-id_+,\lfloor (mA-i\Delta_+)/D\rfloor),
 W-iw,c-iq,C-i\mu_+\right),\\
 T_+&=\gamma\sum_{i>l} Z\left(
 \min(v-id_-,\lfloor(mA+lR_++W-i(\Delta_-+w+\gamma)+\gamma-1)/D\rfloor),
 W-iw,c-iq,C-i\mu_-\right).
\end{aligned}
$$
For the tail, a jet of weight at most $W-iw$ must be strictly
below $L_{i-1}-\Delta$ to contribute. This gives $T_+$.
When $R\ge\gamma$ every jet counted in $T_-$ earns the full
saving $R-\gamma$, since the lower cutoff at step $i$ is at
least $mA-i\Delta_+$. When $R<\gamma$ the loss is at most
$(\gamma-R)lZ$ on the early steps. Thus it suffices that
$$
 S-T_++(R-\gamma)T_- - l\rho\sum_a w_a
             -(\gamma-R_0)_+(lZ-T_-)>0 .                       \tag{1}
$$

### The degree-ten linear case

Keep the [linear degree caps](stronger-half.md#controlling-degree-ten-at-weight-nine)
$(28,26,23,20,16,10,3)$ at weights four through ten.
At $(10,9,1)$ only the case where the top homogeneous part has
weight at least eight requires another deletion. Set
$e=\Delta+9-10D$. For $e\ge600000000$ use the ordinary Linear
comparison. Including this test, the minimum ordinary Linear margin
is $18493042461302778892634408691059$.

Otherwise that same top homogeneous estimate gives
$g_a\le7+2\operatorname{ord}_a B$ for a nonzero scalar coefficient
of degree at most $e$. Use $w_a=(g_a-7)_+\le12$ by primitivity.
Then $\sum w_a\le2e$ and $R=10D-9+\gamma-7A+e$. Use (1) on
Linear with $l=32,b_*=12$, $d_-=d_+=10$, $\mu_-=30,\mu_+=48$
and the endpoints $0,600000000$ for $e$ in $\Delta$ and $R$.
We have $R_0\ge\gamma$ and $T_-<2l\rho$, so substituting the
upper endpoint into $R$ and $2e$ is conservative. The margin is
$146765765628100654582243965198760$.

## Quadratic schedule

For $(w,q)=(8,2)$ let $B(X,Y)=[Y_4^2]G$, where $Y=Y_0$.
Set $M=\deg_Y B$, $e=\Delta+8-12D$. If $M\le9$ use the Middle
frequency test. Otherwise $d\ge M+2$, $\mu\ge3M+10$ and
$e\ge(d-12)D$. At $e\ge1500000000$ use the ordinary Adaptive
comparison with $(d_-,\mu_-)=(12,40)$, of margin
$4051592243747467010509605747830$.

For $M=10$ through $e=1020000000$ and $M=11$ through
$e=880000000$, use [the fixed-set branches](stronger-half.md#raising-orders-also-outside-the-chosen-set)
on Adaptive. The upper endpoints in millions, starting from zero,
and the respective numbers of early steps are
$$
 (640,160),(700,140),(760,120),(800,100),(820,90),(850,80),
 (870,80),(880,80),(920,80),(1020,80).
$$
Use $J=3$ up to fixed-set size $\min(e_{\rm upper},800000000)$
and $J=2$ from size $800000000$ when applicable. Use $J=4$ up
to the eighth band, from size $3A-4D+8$ through $e_{\rm upper}-D$.
Smaller sizes in this case use Middle. The minimum margin is
$36645123312092688247392776644$ on the eighth band at $J=4$.
These comparisons have $e<2D$, so all their original caps hold.

## The two-scale estimate

Let $P$ be a primitive irreducible ordinate factor of $B$, degree
$u\ge2$ and height $H$ for weights $1,D$. Set
$$
 b_a=\nu_1(P),\quad y'_a=\nu_2(P)-\nu_1(P),\qquad
 \nu_\lambda(P)=\min\{\lambda i+j:[T^iU^j]P(a+T,y_a+U)\ne0\}.
$$
Then $0\le y'_a\le\min(b_a,u-b_a)$. The discriminant order satisfies
$$
        c_a\ge b_a(b_a-1)+(y'_a)^2.                            \tag{2}
$$
Indeed in the [root-valuation formula](weighted-quarter.md#discriminant-budget)
put $w_i=\min(1,\max(0,v_i))$. Then $\sum_iw_i=b_a$.
Split $2w_i$ into $l_i=\min(1,2w_i)$ and $h_i=2w_i-l_i$.
These have sums $b_a+y'_a$ and $b_a-y'_a$. We have
$2\min(w_i,w_j)\ge l_il_j+h_ih_j$ because both parts lie in
$[0,1]$. Summing over ordered distinct pairs and bounding the
two diagonal sums of squares by $2b_a$ proves (2), since
$c_a\ge\sum_{i\ne j}\min(w_i,w_j)$. Separability holds at the
stated characteristic.

For $u=2,3,5,6$ take $s_u=1,1,4/3,5/4$ respectively and otherwise
take $s_u=3/2$. The verifier checks all 249 allowed pairs
$(b_a,y'_a)$ through $u=12$ for
$$
 (b_a+y'_a/4-3u/8)_+
 +\frac{s_u}{2(u-1)}
 \left(\frac{u(u-1)}2-b_a(b_a-1)-(y'_a)^2\right)
 \le\frac{3u}8 .
$$
For completeness this also holds for every $u\ge9$. In the active
case multiply out and minimize the quadratic
$6b^2-(8u-2)b+6y^2-2(u-1)y+3u(u-1)$ over real $b,y$.
The minimum is $(u^2-8u-2)/6\ge0$. In the inactive case use
$s_u\le3/2$. By (2), $\sum c_a\le(u-1)(2H-uD)$ and $2D\le n$,
$$
      \sum_a (b_a+y'_a/4-3u/8)_+
                 \le 3nu/8+3(H-uD)/2 .                       \tag{3}
$$

[TwoScaleDiscriminant.lean](../../../ArkLib/Research/ProximityGap/Frontier/TwoScaleDiscriminant.lean)
proves the pair estimate, the local implications from the valuation
identities and the summed shift (3) at every degree $u\ge2$. It
takes the Gauss identities, the discriminant formula and the global
degree budget as hypotheses. The application to interpolation below
remains a written proof.

### Marking the remaining quadratic cases

Here $e\le1500000000<3D$, hence $10\le M\le12$, $d\le14$,
$\mu\le58$ and $g_a\le22$. The [top coefficient](top-jet-contact.md)
gives $g_a\le\nu_2(B)$. The coefficient of the square of the last
free variable in the forward substitution is
$T^2 B(a+T,y_a+TU_0)$, so $g_a\le2+\nu_1(B)$. A quarter of the
first inequality and three quarters of the second yield
$$
                g_a\le3/2+\nu_1(B)+(\nu_2(B)-\nu_1(B))/4 .     \tag{4}
$$

Factor $B$, counting repetitions. Write $U$ for the sum of the
nonlinear ordinate degrees, $h$ for the total height of primitive
linear factors and $\lambda_a$ for their ordinary multiplicity.
They have equal multiplicities at both scales. Except for at most
$M$ polynomial roots over the rational function field, a word has
$\sum_{a\in I}\lambda_a\le h$ by specializing these factors along
the word. Put
$$
 \epsilon=e-(M-10)D-(h-(M-U)D).
$$
As $H(B)\le10D+e$ and $h\ge(M-U)D$, the total of the nonlinear
height excesses and vertical degree is at most $\epsilon$, and
$0\le\epsilon\le e-(M-10)D$. Use
$$
 w_a=(g_a-\lambda_a-3/2-3U/8)_+,\qquad
                 \sum_a w_a\le 3nU/8+3\epsilon/2.              \tag{5}
$$
Indeed by (4) the positive part is bounded by the sum of the
nonlinear positive parts in (3) plus $5/4$ per vertical zero.
In particular $w_a\le21$ and $8w_a$ is integral.

On hits the constant cost in addition to the marks is at most
$\lceil3A/2\rceil+\lceil3A/8\rceil U+h$. Therefore in (1) take
$$
 R=R_0+(D-\lceil3A/8\rceil)U+\epsilon,\qquad
 R_0=2D-8+\gamma-\lceil3A/2\rceil .
$$
The separate roundings give integral cutoffs at every step.

Use Mixed with $l=64,b_*=21$. We get
$$
 Z=117232873309136696843782,\qquad
 \rho=106151603587366984931208139/1344 .
$$
For each $M$ start the excess bands at $1020000000$, $880000000$
and $2D$ respectively for $M=10,11,12$. The first band at $M=11$
ends at $905000000$. Use increments of $100000000$ everywhere
else, clipping the last band to end at $1500000000$.
On each band use its endpoints for $\Delta_\pm=12D+e_\pm-8$.
Use $d_-=M+2$, $\mu_-=3d_-+4$, $d_+=14$, $\mu_+=58$.
Evaluate $R_+$ at $U=M$ and $\epsilon=e_+-(M-10)D$.
The checks give
$$
 (D-\lceil3A/8\rceil)T_-\le3l\rho n/8,\qquad
                    T_-\le3l\rho/2 .
$$
Thus after substituting (5) into (1), its lower bound is
nonincreasing in both variables. It suffices to use the same
endpoints as for $R_+$. The smallest resulting margin is
$5004644216443040633615233651481/2$ at $M=11$, $e_-=880000000$.
This proves the required deletion for every factorization.

## Population

Use [the preceding population proof](reduced-half.md#coupling-to-the-initial-weight)
with the revised supports and caps. The common initial singular
charge uses $(94,52)$ and the exception reserve is $53n^2$.
Use $(188,104)$ outside the product and Light on $(94,52)$
except in the retained $(16,8)$ case. At weights through seven
include Middle on $(94,11)$ and Linear on $(39,11)$.
At weights through four add Mixed on $(94,8)$, which covers
Adaptive as well since the two auxiliary degree caps are larger
and only one quadratic deletion is possible.

For the retained $(16,8)$ factor take the maximum over initial
weights $8\le r\le52$. Use outside caps
$X=3113-33\cdot16$, $Y=\max(132,1721-33r)$, with threefold caps
$\lfloor2X/33\rfloor,\lfloor2Y/33\rfloor$. The other Light factors
use at most $(78,r-8)$ in addition to the final Light comparison
on $(16,8)$. All 4,440 initial and 79,964 conditional cofactor
tests pass. The retained-factor maximum is at $r=8$.

| Terminal branch | Rounded population ceiling |
|---|---:|
| Empty or weight through four | 7217014380882287636035969711826881170 |
| Weight five through seven | 127422472000686354580472828050341133362 |
| Other weight at least eight | 153998308125070067331163220445179145603 |
| Retained $(16,8)$ | 153953123254277751821609626475093736993 |

The maximum leaves $96879496888589097658934081722378882$ below
the minimum budget. The largest raw starting cap is $258816<k-2600$.
The [verifier](../../../scripts/probes/fourth_order_lists/mixed_half.py)
also checks the rate, primary family and characteristic requirements
of the preceding argument. Run with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/mixed_half.py
~~~

The [tight-population bound](tight-quadratics.md) is a separate
estimate for words close to exhausting their contact allowance.
It is not needed for the first-failure bound here.
