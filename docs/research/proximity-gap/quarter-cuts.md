# Differential cuts at quarter rate

At $n=2^{30}$ and $k=2^{28}$, take any injective evaluation grid
in a prime field of size $p\ge P_{\rm BLS}$ and any positive
interleaving width. For every received word at most
$\lfloor p/2^{128}\rfloor$ Reed–Solomon words have at least
**474,508,137 agreements**. This covers 599,233,687 errors, so the
**first failure is at least 599,233,688**, a gain of 41,172 over
[the simultaneous graph estimate](joint-quarter.md). This is a
computer-assisted written bound. The exact first failure is open.

The largest term still comes from a quadratic with total degree
18 and derivative weight 11. The [differential cuts](differential-cuts.md)
reduce the cost of the primary intersections and of the deleted
factors enough to retain this entire case with the ordinary
[quadratic graph](separant-caps.md).

## Interpolation and deletion tests

Use [scalar packing](coupled-incidence.md) with $A=474508137$,
$D=k-1$, $\gamma=A-D+4$, $B=kn/A$, and $K_2=1+2B+4B^2$.
Take the [clipped supports](clipped-rank.md) in the table.
For total jet degree $t$ and degree $x$ in the four positive slots,
the caps $W,v,c,C$ bound derivative weight, $t$, last degree and
$t+4x$, respectively. Write $Z,P,U,R$ for the jet count, total
moment, weight moment and local rank.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2310 | 2264 | 4058 | 416 | 11180 |
| First | 1800 | 1750 | 3182 | 300 | 8712 |
| Second | 15000 | 14580 | 26520 | 2400 | 72600 |
| Third | 300000 | 292200 | 530400 | 48300 | 1449000 |

Use subscript 4 for the primary support. Set $\ell=32$ and take
the strict [discounted cutoff](contact-division.md)
$$
 L=m_4 A-(\ell-1)\gamma=1089725543204>Dv_4 .
$$
The source widths are positive. The dimension comparison is
$$
 L(Z_4-1)-DP_4+U_4-nR_4=27509184265251866617056.
$$
Thus the kernel has rank at least two over the rational function
field by projection onto a nonzero jet coefficient. Mixed partial
descent gives multiplicity at least 32 on all listed jets.
Let $G_0$ be the initial squarefree product of all common irreducible
last-slot factors of minimum multiplicity at least 32.
Its degree caps are $(126,70,13)$ in total degree, weight and last
degree. Write $(d,w,q)$ for the corresponding actual degrees of
the product remaining at any step.

On each auxiliary use the signed surplus $mAZ-DP+U-nR$ plus
$$
 \sum_{Dt>mA+W}(Dt-mA-W)Z_t ,
$$
where $Z_t$ counts allowed monomials of total degree exactly $t$.
This is a lower bound by [the width correction](joint-quarter.md#a-correction-for-negative-coefficient-widths).
Use the [ordinary quotient loss](graded-tilt.md) with both widths
clipped separately, allowance $\gamma$, and the lower bound $d$
for the product's degree in $t+4x$. In particular the calculation
needs no extra hypothesis on this degree.

* The first auxiliary tests $(44,4,1)$ and $(4,15,1)$.
  Monotonicity and $4q\le w\le4d$ leave $d\le43$, $w\le14$.
* The second tests the first excluded total degree for every
  entry below 43 in the table. Each row starts at weight $4q$.
* The third tests $(19,11,2)$ and $(14,12,2)$, leaving respective
  total-degree caps 18 and 13 at those two quadratic weights.

| $q$ | Upper bounds on $d$ after the second auxiliary |
|---|---|
| 1 | 43,43,43,43,43,33,28,23,18,14,12 |
| 2 | 35,27,25,20,15,10,8 |
| 3 | 12,7,5 |

| Auxiliary | Tests | Weakest triple | Minimum surplus minus loss |
|---|---:|---|---:|
| First | 2 | $(44,4,1)$ | 5041473899914953562959 |
| Second | 16 | $(28,9,2)$ | 734606394886370483756894400 |
| Third | 2 | $(19,11,2)$ | 864853753061490545360810432980 |

Whenever the current triple dominates a test, a successful quotient
comparison gives an auxiliary equation missing some current factor.
Delete that factor and repeat. The auxiliary can depend on the
current product. At the start of the third stage only triples in
the second table dominating a third-stage test require deletion.
Their coordinatewise caps are $(20,12,2)$. Consequently the sums
of the degree pairs removed at the three stages have respective
caps $(126,70)$, $(43,14)$ and $(20,12)$.

## Charging all trajectories

Write $L_3=k+80$, $L_4=k+260$, $M=4L_3^3+K_2$.
Use the [volume notation](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
and abbreviate the two-directional $\Phi_4$ by $\Phi$ as in
[the primary cylinder formula](primary-cylinder.md). Put
$$
 C(s,t)=\big[V_3(s,t+1)+\Phi(s,t+1;s,t;s,t)\big]M
             +V_2(s,t)K_2.
$$
All instances of $C$ and all deletion pairs below satisfy $s\ge t+1$.

**Outside the initial product.** Divide out the actual minimum
common powers of its factors. They are units at these jets. Keep
the original caps $(v_4,W_4)$ on the reduced family. Apply
[the primary decomposition](graded-primary.md#the-three-exceptional-sets)
and take one projected compressed equation with caps
$(V,T)=(\lfloor2v_4/\ell\rfloor,\lfloor2W_4/\ell\rfloor)=(253,141)$.
The outside cost is at most
$$
                  V_4(v_4,W_4)K_2+C(V,T).
$$
The first term covers small components. For the proper intersections
use the cofactor comparison (2) of [the cylinder proof](primary-cylinder.md).
The conditions $24V\ge25(T+1)$ and $\ell^3\le54(\ell-3)^2$ hold.
The verifier checks the two endpoints of each factor degree interval
at the unreduced caps. Its two residual endpoints coincide here.
The sum of the three-dimensional degrees is bounded by
$\Phi(V,T+1;V,T;V,T)$. The
[three-dimensional chart](differential-cuts.md#a-three-dimensional-component)
costs $4L_3^3$ per unit of degree on the regular part and $K_2$
for the complementary proper section. Use the first generically
nonzero positive last partial on each component and its predecessor,
grouping the components as in
[the open chart argument](differential-cuts.md#applying-the-open-charts).

The leading coefficient in $Y_4$ of a polynomial of caps $(s,t)$
has caps $(s,t)$ in the first four slots, even if the polynomial
omits $Y_4$. In those slots use caps $(s,t+1)$ so that the
order-three cylinder always has room for one more unit of weight.
A level-one cut gives degree at most $V_3(s,t+1)$. Apply the same
three-dimensional estimate away from its own leading coefficient
in $Y_3$. Zeros of the latter in the first three slots cost
$V_2(s,t)K_2$ by [ordinary stratification](graded-primary.md#the-cost-of-solving-a-regular-equation).
This last charge suffices by itself if the first leading coefficient
omits $Y_3$. These are the two remaining terms of $C$.

**Initial singular locus.** For nonempty $G_0$, charge
$G_0=(G_0)_{Y_4}=0$ globally, including every intersection of
distinct original factors. The equations are coprime by
squarefreeness, last-slot dependence and the characteristic bound.
Use $C(126,70)$ with the same leading-coefficient argument.
For the proper intersection take the actual pairs first, increasing
both to $(126,70)$ in the nonnegative mixed formula at $(126,71)$.
The charge is harmless for an empty product.

**Deleted regular trajectories.** Each remaining exceptional word
solves a unique initial factor regularly. For a factor deleted
using an auxiliary with caps $(v,W)$ we have a proper intersection
on that factor. At a stage of aggregate cap $(s,t)$ use the common
cylinder filtration $(s,t+1)$ and charge
$$
                     4L_3^3\Phi(s,t+1;s,t;v,W).
$$
Indeed the actual pairs of the two equations give the initial mixed
bound with generic lengths. The coefficients are nonnegative,
so increase the second pair to $(v,W)$ and sum the first pairs
by linearity. The trajectory lies on the separant open, so this
charge already covers the whole class. Sum over the three stages.

**Terminal regular trajectories.** Multiply the maximum sum of
factor degrees by $L_4^4$, using the
[four-dimensional charts](differential-cuts.md#four-dimensional-components).
For a linear last slot use the one-directional hypersurface bound
at $(\max(1,d-1),w-3)$. For quadratics use the cheaper of the
[quadratic separant](separant-caps.md) and
[retained coefficient formula (25)](coupled-incidence.md#5-the-charts-used-for-final-factors).
For cubics take the cheaper of (25) and the
[ladder](separant-ladder.md) with total cap increased to
$\max(d,w)$. The coefficient proof of (25) applies at last degree
three as well. Each chart raises the level by at most one under
the scaled derivation. In particular the retained coefficient
$5c_5$ has degree vector $(1,5,1)$ and its derivative has caps
$(d,w+2,2)$. Maximize the sum over all partitions of the terminal
triple into feasible factor triples. Use zero for the empty product.

## Numerical checks

The differential-cut conditions $k>10^4$, $n/A\le6$ and
$n/(A-k)\le10$ hold. The raw degrees and weights of the starting
equations, including the primary cofactor times a separant, are
bounded by $\max(2v_4,2W_4,530400,292200)=530400<k-2600$.
The cylinder equations are built into the open charts.
The characteristic exceeds $n$, $k+1300$, $L+4$,
$\ell(10v_4+51W_4)$, $3(k+1)(126+1)$ and all support bounds
$mA+W$, $v+2W+1$. The cylinder and terminal bounds above include
each starting cycle degree times $L_s^s$ within the full sum, with
no multiplicity division. The final sum is below $10^{44}<p$.
This verifies the cycle-size hypothesis before any recursive cut.

The [verifier](../../../scripts/probes/fourth_order_lists/quarter_cuts.py)
checks all four ranks, 20 quotient inequalities and 463 terminal
triples. Each ceiling rounds the complete rational sum up once.

| Maximizing triple by last degree | Graph degree bound | Ceiling |
|---|---:|---:|
| $(0,0,0)$ | $0$ | 2494623434804773083044400036769038879 |
| $(12,14,1)$ | $3411353/144$ | 125500360170382190464584585944904196911 |
| $(18,11,2)$ | $86536/3$ | 152268737353591985882596411608666298911 |
| $(12,12,3)$ | $219357/8$ | 144866007772898485402503919495621426623 |

The largest ceiling leaves 1826450268366670546225742918235225574
below the minimum budget 154095187621958656428822154526901524485.
Run the following command with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/quarter_cuts.py
~~~
