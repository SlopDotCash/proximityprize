# Pricing initial contact at eighth rate

For $n=2^{30}$ and $k=2^{27}$, take any injective grid over a prime field
$p\ge P_{\rm BLS}$, any positive interleaving width and any fixed centre.
At most $\lfloor p/2^{128}\rfloor$ words have at least **310,672,580
agreements**. Thus **763,069,244 errors** are safe and the first failure
is at least **763,069,245**, gaining 16,219 errors over
[stopped comparisons](stopped-eighth.md). This is a computer-assisted
written proof. The exact crossing and end-to-end Lean verification remain open.

Set $A=310672580$, $D=k-1$ and $\gamma=A-D+4$. Use the scalar packing,
[primary cylinder](primary-cylinder.md) and
[chain counts](stopped-eighth.md#counting-a-chain) of the previous proof.
The new comparison uses the forward order of the remaining equation
to set the initial local threshold at each site. This gives a single
auxiliary for every regular word of each exceptional irreducible case.

## Signed comparison with a variable initial order

Write $(m,W,v,c,X)$ for the reference order and caps on derivative weight
$p'$, total jet degree $t$, last degree $r$ and positive-slot degree $x$.
An unrestricted $X$ means only the other three caps are imposed.
For a squarefree product $G$ of remaining primitive last-slot factors let
$d,w,q,\mu$ denote its degrees in $t,p',r,x$. Its discounted degree
with weights $1,D,D-1,\ldots,D-4$ is $\Delta=dD-w+e$ with $e\ge0$.
Put $B=dD-w+\gamma$. For each regular word choose $A$ hits $I_f$.
The forward orders $g_a$ of $G$ at the marks satisfy
$$
 \sum_{a\in I_f} g_a\le \Delta+\gamma=B+e .
$$
Indeed the separant is nonzero on such a word, has specialized degree
at most $\Delta-D+4$, and has order at least $g_a-1$ at each hit by
differentiating the forward substitution in its last slot.

In the [second stopped test](stopped-quotient.md#a-second-test-using-the-contact-orders-themselves)
use positive integers $C,b$ and keep the whole integer intercept.
At step $j$ use
$$
 m_{ja}=(C-(b+j)g_a)_+,\qquad L_j=CA-(b+j)(B+e).
$$
Here $m_{j+1,a}=(m_{ja}-g_a)_+$ and $\sum_{a\in I_f}m_{ja}\ge L_j$
for **every** regular word. Use the caps
$(W_j,v_j,c_j,X_j)=(W-jw,v-jd,c-jq,X-j\mu)$, omitting the last
constraint throughout if unrestricted. These are exact quotient caps
by additivity of all four degrees. In particular with unrestricted
$X$ the code uses $X_j=W$ and a dummy $\mu=0$ since $x\le W_j$.

Let $S_j$ be the global dimension at strict cutoff $L_j$, the sum of
$(L_j-Dt+p')_+$ over the step-$j$ support. Write $R_j(u)$ for the
[exact enlarged local rank](triangular-contact.md#formula) at threshold
$u$ using all coefficient powers on that support. If no proper
comparison succeeds through step $J-1$, the
[signed inequality](stopped-quotient.md#the-signed-inequality) gives
$$
 S_0-S_J-\mathcal L_J
 \le \sum_a\left[R_0(m_{0a})-R_J(m_{Ja})\right].
$$
Indeed multiplication by $G$ injects the next enlarged local image
into the current one. The next global multiples use the step-$j$ caps
with cutoff $L_{j-1}-\Delta=L_j+\gamma$, explaining the width loss.
For this loss use the integral upper bound from the chain counts
$$
 \mathcal L_J=\gamma\sum_{j=1}^J
 \left[(1+(U_j+\gamma/2)/D)M_j-X'_j\right],
 \quad U_j=\max(L_j+W_j,DW_j).
$$
Here $M_j,X'_j$ sum $1,x$ over the positive tuples with weight, last
and positive caps at that step, dropping the total cap.

For fixed parameters on an excess interval $[l,h]$ take
$t_*=\min(v,\lfloor(mA+W)/D\rfloor)$. Bound $S_0$ below by signed
widths on this fixed prefix and $S_J$ above by replacing $p'$ by $W_J$.
Thus $S_0-S_J-\mathcal L_J\ge P(e)$ for
$$
 P(e)=\sum_{\text{source},\,t\le t_*}(L_0-Dt+p')
       -\sum_{\text{terminal}}(L_J+W_J-Dt)_+ -\mathcal L_J .
$$
The first sum is affine and both subtracted terms are convex in $e$.
The verifier checks for all integers $g\ge0$ that
$$
 \min(P(l),P(h))+n\left[
 R_J((C-(b+J)g)_+)-R_0((C-bg)_+)\right]>0 .
$$
Averaging at $g=g_a$ contradicts the signed inequality. Each rank as
a function of $g$ is a sum of positive parts of affine functions.
The verifier bounds the source above by chords on integer intervals
and the terminal below by the maximum of zero and lines through
adjacent integer samples. Such lines lie below a convex function
outside their open sample interval. It refines at a minimizing integer
until the lower bound passes. From $g=\lceil C/b\rceil$ onward both
ranks vanish. Hence every test uses finitely many exact comparisons.

## Deletion before the last comparison

| Stage | $m$ | $W$ | $v$ | $c$ | $X$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2420 | 2905 | 5568 | 460 | unrestricted |
| Early | 1500 | 1800 | 3480 | 285 | unrestricted |
| Middle | 1400000 | 1687730 | 3248000 | 263720 | 1455690 |

At multiplicity 26 the primary cutoff is 747414889598 with margin
$mA-L-25\gamma=1382577$, giving squarefree caps $(214,111,17)$.
Use [Early deletion](decreasing-cap.md#three-stages-of-deletion)
at $(85,4,1),(7,25,1)$ with minimum margin 2312613885473713790962.
This leaves $d\le84,w\le24,q\le6$.

Use the complete uniform chain for Middle with initial cutoff $mA$,
the negative width refund, $e=0$ and $\mu=\lceil w/4\rceil$ in the
loss bound. Each row gives the tested $d$ at successive weights.
Whenever the product dominates any triple coordinatewise remove a
properly cut factor and restart. Lower degrees in the tests only
increase the loss estimate.

| $q$ | First $w$ | Tested $d$ |
|---:|---:|---|
| 1 | 16 | 73,57,46,38,32,28,6 |
| 2 | 15 | 65,50,39,32,27,23,13 |
| 3 | 14 | 75,55,42,36,31,25,21 |
| 4 | 16 | 41,33,28,23,15 |
| 5 | 20 | 9 |

The least margin occurs at $(33,17,4)$ and is
$3251682749779446868609660954671219044395294387/134217727$.
Enumeration with $4q\le w\le4d$ leaves 2,573 triples including the
empty product. For the nine exceptional triples below retain a reducible
product and charge a proper partition. For an irreducible product
apply one last comparison to remove it.

## Last parameters

Use $m=8000000$. At $e\ge E$ take the complete uniform comparison at
$mA$ on $(W,v,c,X)=(9644160,\lfloor(m-1)A/D\rfloor,1506960,8318240)$.
Bound the loss at $E$ with $\mu=\lceil w/4\rceil$ by monotonicity.
On $[0,E]$ take the stopped comparison with $v=18560000$ and
$C=m+\operatorname{round}(b(B+e_*)/A)$, rounding ties to even.
Take $e_*=0$ unless specified. The table gives unrestricted positive
degree except in the last row.

| Triple | $E/10^6$ | $W$ | $c$ | $J$ | $b$ |
|---|---:|---:|---:|---:|---:|
| (35,17,3) | 110 | 9600000 | 1490000 | 160000 | 34200 |
| (29,18,3) | 215 | 9500000 | 1479000 | 131000 | 44463 |
| (30,18,3) | 80 | 9600000 | 1490000 | 125000 | 47536 |
| (24,19,3) | 80 | 9600000 | 1490000 | 125000 | 50326 |
| (27,18,4) | 90 | 9600000 | 1490000 | 125000 | 48023 |
| (13,20,4) | 255 | 9640000 | 1504000 | 136000 | 49027 |
| (14,20,4) | 125 | 9600000 | 1490000 | 125000 | 53199 |
| (28,18,3) | 350 | 9520000 | 1480000 | 120000 | by interval |
| (34,17,3) | 245 | by interval | by interval | by interval | by degree |

For $(28,18,3)$ use adjacent intervals with endpoints $0,110,175,350$
million. The slopes are $50400,49100,48945$ respectively. Use
$e_*=13A-B$ on the first two and $250000000$ on the third.

For $(34,17,3)$ the actual $\mu$ lies between 5 and 17. Use
$(W,c,X,J)=(9790000,1484000,8330000,66000)$ with consecutive slopes
$$
 74113,74111,74105,74099,74090,74080,74065,
 74048,74027,74004,73978,73947,73910 .
$$
For $\mu=13,\ldots,16$ start these rows at $e=20000000$ and use
the following shorter stops on $[0,20000000]$. The final column is
a certified lower bound for the site test divided by $m$ times
the number of source monomials, rounded down.

| $\mu$ | $W$ | $c$ | $X$ | $J$ | $b$ | Margin |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 9830000 | 1485000 | 8370000 | 15000 | 101728 | 38 |
| 14 | 9830000 | 1485000 | 8370000 | 15000 | 101702 | 13 |
| 15 | 9840000 | 1485000 | 8370000 | 8000 | 105822 | 7 |
| 16 | 9840000 | 1485000 | 8370000 | 8000 | 105794 | 6 |

The verifier directly checks all nine complete and 27 stopped rows
at the stated $A$. It also recounts both enlarged ranks in these
four short rows at $g=15,16$ using the triangular counter at
specialization 100003. The excess and degrees are properties of
the fixed product, so only one of the auxiliary charges is incurred.

## Population and characteristic

Use $K_2,L_3,L_4,P_1,J_a$ from [eighth cuts](eighth-cuts.md#total-population)
at the new agreement count and supports. As in the
[earlier accounting](stopped-eighth.md#population) charge
$$
\begin{aligned}
 C(d,w)={}&V_4(5568,2905)K_2+P_1(428-2d,223-2w)+P_1(214,111)\\
 &+J_{\rm Early}(214-d,111-w)+J_{\rm Middle}(84-d,24-w)
\end{aligned}
$$
for the outside and singular loci and earlier deletions.
The compressed caps use the degrees of the retained product as lower
bounds for the degrees present before deletion. The verifier checks
161,088 primary cofactor inequalities.

For $1\le q\le4$ add the maximum sum of
[finite Taylor graph charges](finite-taylor-graph.md#eighth-rate-certificate)
over partitions of $(d,w,q)$ into triples with $q_i\ge1$ and
$4q_i\le w_i\le4d_i$. Require at least two parts in each exceptional
retained case. For $q=5$ we have $d\le8$ and use the
[total-degree cut](differential-cuts.md) $5d^5L_4^4$, checking that
it also dominates every proper partition. An empty product adds zero.
When removing an exceptional irreducible product use instead
$$
 C(0,0)+4L_3^3\Phi(\max(d,w+1),w+1;d,w;18560000,9900000).
$$
These last caps dominate all the complete and stopped supports
including those after taking quotients.

Here $6A\ge n$, $7(A-k)\ge n$, $0<A-D<n/4$ and $k>10000$.
The starting degree caps, including twice the primary caps, are
below $k-2600$. The positive interpolation cutoffs are below
$2mA+9900000$ for $m=8000000$, since $C<2m$ in the stopped rows.
These cutoffs, $10k\cdot18560000$, $k+1300$ and the selected cycle
degree charges with cut multipliers are below the characteristic.
As in the previous proof the numerical degree estimates can be
checked before counting words, with $7^4\cdot10^{44}<2^{250}<p$.

| Maximizer by retained last degree | Rounded ceiling |
|---|---:|
| (0,0,0) | 9143234325918439082213259063751550743 |
| (72,16,1) | 150968843274160791648444259501985643189 |
| (49,16,2) | 152263325956872489541316018014383564840 |
| (33,17,3) | 152674530364551559394918531241786062717 |
| (32,17,4) | 151163653683907754314429084636700697137 |
| (8,20,5) | 54536110939672941642271030055062896670 |

The empty row includes the exceptional removals. The maximum leaves
1420657257407097033903623285115461768 below the minimum sponsor
budget of 154095187621958656428822154526901524485.
Run the [exact verifier](../../../scripts/probes/fourth_order_lists/refined_eighth.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/refined_eighth.py
~~~
