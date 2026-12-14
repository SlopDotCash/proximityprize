# Quarter rate with primary multiplicity 29

At $n=2^{30}$ and $k=2^{28}$ on every injective grid over a prime
field $p\ge P_{\rm BLS}$, at every positive interleaving width,
at most $\lfloor p/2^{128}\rfloor$ words have at least
**474,151,500 agreements** with any fixed centre. Thus **599,590,324
errors** are safe and first failure is at least **599,590,325**.
This gains 91,355 errors over [multiplicity thirty](thirty-quarter.md).
This is a computer-assisted written proof. The exact crossing remains open.

## Initial schedule

Keep the [scalar reduction and primary argument](quarter-cuts.md)
with $A=474151500$, $D=k-1$, $\gamma=A-D+4$, $\ell=29$. Use the
[second trace](second-trace.md) primary support $(2360,2310,4143,425,11422)$ in the order
$(m,W,v,c,C)$ of local order, weight, total degree, last degree and
$t+4x$ cap, where $t$ counts all jet factors and $x$ the positive ones.
The cutoff $mA-28\gamma=1113237490628>Dv$ gives projection margin
$20016502383610028447269$. Here $\ell^3\le54(\ell-3)^2$.
This fixed primary first passes at $474097092$.

Use [Early and Middle](tilted-quarter.md#interpolation-and-the-four-deletion-stages)
with their original supports and width corrections. At Early test
$(68,4,1),(6,24,1)$ and at Middle $(48,4,1),(5,17,1)$, in the order
$(d,w,q)$ of total degree, derivative weight and fourth-slot degree.
Their minimum margins are $650454702632648087$ and
$2095119427301599594654$. At Late put $m=10^6,W=974800$,
$v=\lfloor mA/D\rfloor=1766351,C=4822000$ and use the
[ordinary comparison](second-trace.md) with allowance $\gamma$,
slope $3/4$ and graded reduction $\max(d,5\lceil w/4\rceil)$.
This reduction applies to any dominating product since a term of
weight at least $w$ needs at least $\lceil w/4\rceil$ positive factors.

| $q$ | $c$ | Tested $(d,w)$ |
|---:|---:|---|
| 1 | 181000 | (4,16), (31,11), (25,12), (20,13), (14,14), (12,15) |
| 2 | 165000 | (34,10), (28,11), (24,12), (19,13), (13,14), (9,15) |
| 3 | 139000 | (22,12), (17,13), (11,14), (8,15) |

The smallest Late margin is $9928936114495321298258022099226832919$
at $(28,11,2)$. Delete factors cut properly and repeat until no
test applies. There are 646 remaining triples including the empty
product. For 599 use the [ordinary partition bound](tilted-quarter.md#accounting-for-all-trajectories).
For the other 47 use the following regular charges. For a split
product take the maximum sum of ordinary charges over proper partitions
instead. Every split at last degree two or three has a last-linear part.

## Fifteen trace quadratics

Use the [quadratic trace dichotomy](quadratic-trace.md) for one
primitive irreducible factor $H$ over the packed function field.
Write $\Delta$ for discounted degree with weights $1,D,\ldots,D-4$.
Choose $A$ hits per word. High contact means their sum of forward
orders is at least $\Delta+\gamma-U$. For lower contact use the
Late comparison with allowance $\gamma-U$, slope $7/10$ and
$(W,c)=(977300,163150)$ at weight eleven, $(974800,165000)$ at twelve and $(972830,166310)$
otherwise. Add this proper charge to the larger of the two high
contact bounds below.

| $w$ | $d$ | $U$ in millions in increasing degree order |
|---:|---|---|
| 11 | 23–27 | 16.60, 15.77, 15.01, 14.32, 13.69 |
| 12 | 17–23 | 16.13, 14.91, 13.87, 12.96, 12.16, 11.46, 10.83 |
| 13 | 12–14 | 16.60, 16.60, 14.92 |

### A fourth invariant with a cubic denominator

Use the [amplified Hankel invariants](amplified-hankel.md), writing
$B,C,E,F$ for $b_1,\ldots,b_4$ and primes for $\mathcal D$. Keep
$I_2=C-(B^2+B')/2$ and $I_3=E-BC+B^3/3-B''/6$. Replace $I_4$ by
$$
\begin{aligned}
 J_4&=I_4+I_2^2/2-I_3'/2+I_2''/12\\
 &=F-BE+C^2/2+(BC'-CB'-E')/2\\
 &\qquad +(C''+2(B')^2-BB'')/12.
\end{aligned}
$$
Indeed the fourth logarithmic coefficient of the invariant series
is $I_4-I_2^2/2=F-BE-C^2/2+B^2C-B^4/4-B'''/24$.
Substitution gives the expansion above.

On each high target, locator cancellation and differentiation along
the trajectory allow substitution of $Q_{4-i}/Q_4$ for $b_i$,
with $\deg Q_{4-i}\le t-i$, $t=\Delta+\gamma-\sum g_a\le U$.
Write $Q=Q_4,b=Q_3$. Then
$$
 2(B')^2-BB''=
 \frac{2(b')^2-bb''}{Q^2}+\frac{b^2Q''-2bb'Q'}{Q^3}.
$$
Every other term already has denominator dividing $Q^3$.
A ratio $b_i$ over $Q$ has numerator degree at most $t-i$.
Differentiation adds at most $t-1$ to the numerator bound and one
to the denominator exponent. Thus the displayed cancellation and
total differential weight four give $\deg(Q^3 J_4)\le3t-4$, also
at repeated roots.

Take $L=k+4$. The determinant of shift 32 for invariant $j$ uses
$h=\min(j,3)U$ and size $r=2h$. Its level after clearing is
$\Lambda=r(r-1+j+32)$ since $J_4$ has weight four. The height
bounds give order at least $r-h$ at each high target. If any of
the three determinants is nonzero, the
[amplified counting lemma](amplified-hankel.md#level-and-multiplicity)
therefore bounds the high population by
$$
 \mathcal E\,L^3\Lambda/(r-h)\le \mathcal E\,L^3(12U+70),
$$
where $\mathcal E$ is the full [ladder degree](separant-ladder.md)
at $(\max(d,w),w,2)$. The four tails are parameters by
[saturated contact](saturated-contact.md), since $U<A-D$.

### When all three determinants vanish

We check that the [ramification test](amplified-hankel.md#a-sufficient-ramification-test)
still works. At a transverse odd discriminant divisor $P$ away from
the leading coefficient write $z=z_0+uP^\alpha$ with $2\alpha$ its
odd multiplicity. For largest positive slot three or two the original
tests use only $I_2,I_3$. The same holds for slot one unless $B$
has half-integral order at least $\alpha+1$ and $B'$ has half order
exactly $\alpha$. In this remaining case $I_4$ has exact half order
$\alpha-2$ from $-B'''/24$. Indeed $C$ has half order at least
$\alpha$, and $E,F,B''$ at least $\alpha-1$. The integral parts
are regular, since $P$ omits slot three and the exchange term in
$\mathcal D$ raises order by at least $\alpha$, with $2\alpha-1\ge0$.

Thus $I_2,I_3$ have half orders at least $\alpha,\alpha-1$
respectively. Equality for either gives a nonzero shifted determinant.
Otherwise their half orders are at least $\alpha+1,\alpha$.
The correction terms $I_2^2,I_3',I_2''$ then have half orders
strictly above $\alpha-2$. In particular an exchange from a regular
integral term at the first differentiation of $I_2$ gives order
at least $\alpha$ before the second differentiation. So $J_4$
retains the leading half term of $I_4$, also impossible.

For an ordinate divisor use the local notation of
[the second trace](second-trace.md). The original $I_3$ test gives
$\partial_s u_0=0$. If $(\alpha+1)v\partial_s u_1+4u_0\partial_s^2g_0$
were nonzero, $B'$ would have half order $\alpha$. Now $C,E$ both
have half orders at least $\alpha$, so the term $-B''/6$ alone
gives half order $\alpha-1$ in $I_3$. This proves the second
coefficient identity with no use of $I_4$.

Through $d=27$ odd multiplicity is at most 51. All three possible
leading exponents $\alpha,\alpha-1,\alpha-2$ are below 32.
Even at $\alpha$ an exchange from a regular integral part in the
first differentiation arrives one order too late. Thus the same
shifted moment proof applies. Derivative indices are below
$12\cdot16600000+32<k$ and doubled factors below
$32\cdot16600000+200<p$. Use $q_0\le\lfloor(4d-6)/5\rfloor$
when the leading coefficient involves $Y_3$, and $q_0\le2d-2$
otherwise.

### A third degree on the split trace

Only at $(23,12,2)$ refine the split-divisor count. Give the base
slots $Y_0,\ldots,Y_3$ degrees $\nu=(0,0,1,2)$. Write
$H=az^2+bz+c$, $b^2-4ac=V^2R$, $r^2=R$, $M=aQ$ as in
[the trace recursion](quadratic-trace.md#finite-poles-and-degrees-at-infinity).
Extend degree by subtraction on fractions, then by
$\nu(u+vr)=\max(\nu(u),\nu(v)+\nu(R)/2)$.
The coefficient weights $4,8,12$ give $\nu(a),\nu(b),\nu(c)\le2,5,8$
respectively, so $\nu(Vr)\le5$. Since $\nu(Q)=0$, $D_0$ adds at
most one and $\partial_3$ saves two, $M\mathcal D$ adds at most
three on base functions. Its formula on $r$ adds at most three
relative to $\nu(R)/2$ as well. Also $\nu(\mathcal D M)\le3$ since
$\nu(z)\le5-\nu(a)$ and $\nu(\partial_3a)\le\nu(a)-2$.
Thus $\nu(M^i c_i)\le3i$.

For normalization by $M^l$ this gives third cap $3l$. Clearing
the second coordinate by the $l$-th power of the split factor of
$a$ adds at most $2l$. Its scaled caps are therefore
$(59+1/L,9,5)$, using $q_0\le17$. In the original positive-slot
simplex $x+2y+3z\le9$ exclude $y+2z>5$. Putting $u=9-x-2y-3z$
gives $2x+y+2u<3$ with $x,y,u\ge0$ and Jacobian $1/3$. Its
volume is $3/8$ and the ordinate width is at least $59-9=50$.
Subtract $4!\cdot50\cdot3/8=450$ from this split coefficient alone
before multiplying by $L^4$ and maximizing over the trace cases.

## Six linear factors

At weight twelve take degrees 22–24, and at thirteen take 17–19.
For contact sum at most $\Delta+4$ use Early with allowance four.
There are at most $c\le m$ quotient steps of cost at most $4Z$ each,
where $Z$ counts source monomials. The signed surplus exceeds $4mZ$
by $58042777863459566386$. Add this proper cost to the following
charge for higher contact.

Use the [linear Taylor numerator presentations](graded-bases.md#taylor-numerator-presentations)
without the third grading. Set $E=d-1,G=w-3$. The five symbols
$H,S,R,B,C$ have respective directions
$$
                (d,w),(E,G-1),(E,G),(d,w+1),(E,G).
$$
The last four have local weights $3,1,2,1$. Write $\Phi$ for the
normalized mixed derivative at $(E,G)$. Moving these five symbols
independently on the twelfth-power cover gives $12^5 M_0$ simple
base points, where $M_0$ is $\Phi$ on the five displayed directions,
equal to half the finite graph base count $J(d,w)$ by multilinearity. Indeed $d\ge w+1$, so
each system prescribes a value everywhere on the homogeneous open
of the [finite graph count](finite-taylor-graph.md#counting-the-base-points).
The boundary has dimension at most six before quotient by the
two scalings, so five generic conditions leave no boundary orbit.
Affine first jets are free by the scaled caps. The same five
backward differences give the stated count.

Start on the original hypersurface with products of at
most $l$ Taylor tails times fixed polynomial point separators. Their
dimension is at least $N_{\rm high}l^4/4!+O(l^3)$ by independence
of the four differentials. Multiply by $S^{kl}$ and use the fixed
numerator presentations. Each cleared tail has level at most $k$
and local weight at least $k-3$, since $S^j c_{4+j}$ has weight at
least $j+1$ for $k-4\le j\le k-1$. Unused levels are filled by $S$.
At the generic base points the last four generators are parameters
of levels at most their weights. The [finite graph interpolation](finite-taylor-graph.md#subtracting-simultaneous-weighted-jets)
and rank specialization, now modulo $H$ alone, gives
$$
       N_{\rm high}\le \Phi((d,w))k^4-M_0(k-3)^4/6 .
$$
This uses free residue multiples of the original independent space,
so targets need no smooth lift through the power cover.

## Twenty-two stopped comparisons and four smaller cubics

At $(d,12,3)$ for $14\le d\le17$ use [the leading cubic bound](leading-cubic-hit.md)
directly, selecting 474,000,000 hits. For the following groups put
$s=A/n$, $B=dD-w+\gamma$, $H_0=B/A$, $e=\Delta+\gamma-B\ge0$.

| $w$ | $q$ | $d$ | $10^6 V$ | $\kappa/10^6$ |
|---:|---:|---|---:|---:|
| 12 | 3 | 18–21 | 130 | 150 |
| 13 | 2 | 15–18 | 210 | 200 |
| 13 | 3 | 9–16 | 330 | 200 |
| 14 | 2 | 10–12 | 180 | 200 |
| 14 | 3 | 8–10 | 180 | 150 |

Use ungraded supports with $v=\lfloor mA/D\rfloor$. For common
weighted orders take $m=10^6,W=970830$, with $c=163000$ for
quadratics and $138000$ for cubics. For the uniform chain and
stopping index $J$ take $m=12000000$ and
$(W,c,J)=(11600000,1950000,300000)$ for quadratics,
$(11500000,1550000,275000)$ for cubics, raising $J$ to 300000 at weight twelve.

**Width loss.** For strict cutoff $L_0$ and step $j$ put
$F_j=L_0+W+\gamma-1-j(dD+\gamma+e)$. For each positive tuple
of length $x$ remaining under caps $W-jw,c-jq$, positive width
requires $Dt\le F_j$. Drop the total cap. When $F_j\ge D(W-jw)$,
at most $1+F_j/D-x$ choices of $t$ remain, each costing at most
$\gamma$. Sum these charges to define $\mathcal L_J(e)$, or
$\mathcal L(e)$ through $\min(\lfloor v/d\rfloor,\lfloor W/w\rfloor,
\lfloor c/q\rfloor)$. The affine guard is checked at both ends.
Count tuples and their length moment by shifting the fourth
exponent by $c-jq+1$ to remove the excess. On each positive
range these unrestricted moments have degree at most five on
residues modulo twelve by the partition series for weights
$1,2,3,4$. Hence the [residue summation](tilted-quarter.md) is exact.

**Site constraint for weight twelve only.** Remove at most $d-3$
polynomial roots of $B_3=[Y_4^3]H$. Give words of contact below
$\Delta+\gamma-7500000$ a separate proper cut using the Late cubic
support, allowance $\gamma-7500000$ and slope $5/7$. Degree 18
suffices for this test. On the remaining population let $g_a$ be
the forward order and $I_f$ the selected hits. By [cubic variation](cubic-variation.md#a-general-coefficient-lemma),
$\operatorname{ord}_a B_3(X,f)\ge g_a-2-\mathbf1_{g_a\ge15}$ at
each hit. Summing and using $\deg B_3(X,f)\le\Delta-3D+12$ gives
$$
        |\{a\in I_f:g_a\ge15\}|\ge 2D-A-8-7500000=55219402=:P .
$$
This uses no miss contribution. At the other weights take the
entire regular population.

**One proper cut on this population.** Use the three alternatives
of [stopped eighth](stopped-eighth.md#three-alternatives-for-one-auxiliary).
Write $S$ for signed uniform surplus $mAZ-DP_t+U_w-nR(m)$,
using total and weight moments $P_t,U_w$ and enlarged rank $R$.
Choose the least positive integer $E$ with $S>\mathcal L(E)$
by the affine formula. For $e\ge E$ the actual width loss only
decreases. For smaller $e$, if every hit distribution has
$n^{-1}\sum_a(p_a-s)^2\ge V$, use the weighted support with scale
$h=\operatorname{round}(0.99Z/M_+)$, where $M_+$ counts positive
tuples. Take cutoff $(m-1)A+\lfloor nhV\rfloor$, subtract the
rank penalty $nM_+(1/8+h^2V/2)$ and the full loss at zero excess
for the lowest degree in the group. All five margins are positive.

Otherwise use a distribution of variance at most $V$. Put $T=mZ$.
On each interval with consecutive endpoints $\lfloor iE/4\rfloor$
for $i=0,\ldots,4$, let $h_*$ be $H_0$ plus the interval midpoint
divided by $A$. For slope $\lambda$ in the verifier's table take
$$
 C_*=\min_{\text{endpoints }e}
 \left[\frac{S-\mathcal L_J(e)-\sum_{\text{step }J}
 (mA+W-J(dD+\gamma+e)-Dt)_+}{T}-\lambda e/n\right].
$$
The expression is concave so this bounds it below throughout.
For all integer $0\le g\le d+w$ by [primitivity](top-jet-contact.md),
and $0\le u\le1$, check
$$
\begin{aligned}
0<{}&nR_J((m-Jg)_+)/T+C_*\\
 &+\lambda[s(g-H_0)+(u-s)(g-h_*)]
 +\kappa((u-s)^2-V)+\mu(P/n-u\mathbf1_{g\ge15}).
\end{aligned}
$$
Use $\mu=0$ except at weight twelve, where it is 500000, raised
to 1000000 on the first two intervals at degree 18 and the first at 19. Minimize at the
clipped quadratic vertex and use adjacent integer secant lower
bounds on the convex terminal rank as in stopped eighth. At
$u=p_a,g=g_a$ the last two terms have nonpositive average. The
linear term averages at most $\lambda e/n$ by $\sum p_a=A$ and
$\sum p_ag_a\le B+e$. This contradicts failure of the
[stopped comparison](stopped-quotient.md#the-signed-inequality).
All three alternatives therefore require only one proper charge,
using the larger uniform caps. At weight twelve add the preceding
low-contact cut and root reserve.

## Population

Use [the previous accounting](thirty-quarter.md) with the primary
small-component cost, singular caps $(142,79)$, outside caps
$(285-2d,159-2w)$ and deletion entry triples $(142,79,14)$,
$(67,23,5),(47,16,4)$. For each deletion subtract the terminal
degrees, omitting the charge when no positive last degree, total
degree or weight four remains. All 87,388 cofactor checks pass.
The starting caps are below $k-2600$, $n/(A-k)\le6$, and the
interpolation and graph characteristic bounds hold as before.

| Group | Maximizer | Rounded ceiling |
|---|---|---:|
| Empty | (0,0,0) | 5604581392595100414296517174292303955 |
| Ordinary linear | (47,10,1) | 151259289969690183761009350633926911499 |
| Ordinary quadratic | (16,12,2) | 153524443470488318814224191319593988359 |
| Ordinary cubic | (13,12,3) | 133000212845197229619310937433160365141 |
| Special linear | (19,13,1) | 148923947200093079660472861805127815504 |
| Special quadratic | (22,12,2) | 153922270740991445730452755447321220092 |
| Special cubic | (16,13,3) | 33613986818052321357126703806750536252 |

The maximum leaves 172916880967210698369399079580304393 below the
minimum sponsor budget. Run the [verifier](../../../scripts/probes/fourth_order_lists/twenty_nine_quarter.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/twenty_nine_quarter.py
~~~
