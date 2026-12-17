# Stopped comparisons at eighth rate

For $n=2^{30}$ and $k=2^{27}$ on any injective grid over a prime field
$p\ge P_{\rm BLS}$, at every positive interleaving width, at most
$\lfloor p/2^{128}\rfloor$ words have at least **310,688,799 agreements**
with any fixed centre. Thus **763,053,025 errors** are safe and the first
failure is at least **763,053,026**. This gains 21,771 errors over
[the previous eighth-rate result](final-eighth.md). This is a
computer-assisted written proof. The exact crossing remains open.

Use the packed scalar reduction and [primary cylinder](primary-cylinder.md)
with $A=310688799$, $D=k-1$, $\gamma=A-D+4$. Choose $A$ hits $I_f$
for each qualifying word. All products below are squarefree products
of the remaining primitive factors involving the fourth slot.

## Counting a chain

Write $(m,W,v,c,X)$ for an order and caps on derivative weight $p'$,
total jet degree $t$, fourth-slot degree $r$ and positive-slot degree $x$.
For exponents $(b,i,j,a,r)$ these are
$p'=i+2j+3a+4r$, $x=i+j+a+r$, $t=b+x$. Omit $X$ when redundant.
Let $Z,P,U$ sum $1,t,p'$ over these monomials, $M_+$ count positive-slot
tuples $(i,j,a,r)$ with $p'\le W,r\le c,x\le X$, and $R(m)$ be the
[exact enlarged local rank](triangular-contact.md#formula).
At strict discounted cutoff $L$ each monomial has width $(L-Dt+p')_+$.
For uniform initial orders the global dimension less the total local
rank is at least
$$
 S(L)=LZ-DP+U-nR(m)+M_+\sum_{(L+W)/D<t\le v}(Dt-L-W).
$$
The sum restores a lower bound for the discarded negative widths.
Its first index exceeds $W$, so every positive tuple occurs there.

For the product $G$ write $d,w,q,\mu$ for its four degrees in the
order $t,p',r,x$. Its discounted degree is $\Delta=dD-w+e$ with
$e\ge0$ by taking a term of total degree $d$. Its forward orders
$g_a$ at the marks satisfy $\sum_{a\in I_f}g_a\le\Delta+\gamma$
by the separant bound on each regular trajectory. Use the
[quotient chain](stopped-quotient.md) with step-$j$ cutoff
$L-j(\Delta+\gamma)$, local orders $(m_a-jg_a)_+$ and caps
$$
 W_j=W-jw,\quad v_j=v-jd,\quad c_j=c-jq,\quad X_j=X-j\mu.
$$
Here $\sum_{I_f}m_a\ge L$ ensures sufficient contact at every step.
When $X$ is omitted, take $X_j=W$ since $x\le W_j$.

For step $j\ge1$ put
$$
 U_j=\max(L+W-j(dD+e+\gamma),DW_j).
$$
For each remaining positive tuple the width lost at $t\ge x$ is
at most $(U_j-Dt+\gamma)_+-(U_j-Dt)_+$, since $p'\le W_j$.
This nonnegative decreasing function of $t$ sums through $v_j$
to at most $\gamma$ plus its integral from $x$ to infinity.
As $Dx\le U_j$, the total loss through step $J$ is bounded by
$$
 \mathcal L_J(e)=\gamma\sum_{j=1}^J
 \left[(1+(U_j+\gamma/2)/D)M_j-X'_j\right],
$$
where $M_j,X'_j$ sum $1,x$ over the positive tuples with caps
$W_j,c_j,X_j$, dropping $v_j$. This is convex and nonincreasing
in $e$. For a complete chain sum until a cap becomes negative,
excluding the negative step which has zero loss. Lower bounds on
$d,w,q,\mu$ suffice for this upper estimate since they enlarge
the tuple sets and increase $U_j$. In particular $\mu\ge\lceil w/4\rceil$.

The verifier splits where the maximum changes and counts the moments
$1,j,x$ over the step and four positive exponents by adjoining a sixth
integer from one to the respective moment. It checks the source ranks
against the triangular formula. When $v\ge m+\min(X,W)$ we can count
at $v=m+W$ since every additional term already has $b\ge m$.

## Reaching the last four comparisons

| Stage | $m$ | $W$ | $v$ | $c$ | $X$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2420 | 2904 | 5568 | 460 | unrestricted |
| Early | 1500 | 1800 | 3480 | 285 | unrestricted |
| Middle | 140000 | 168773 | 324800 | 26372 | 145569 |

Primary uses multiplicity 26 and cutoff 747416476528, leaving
$mA-L-25\gamma=38640152$ and squarefree caps $(214,111,17)$.
Repeat [Early deletion](decreasing-cap.md#three-stages-of-deletion)
at $(85,4,1),(7,25,1)$ with minimum surplus
3491433139076026121927. This leaves $d\le84,w\le24,q\le6$.

For Middle use $L=mA$ and subtract the complete loss at $e=0$ from
$S(L)$. Each row lists the tested $d$ at consecutive weights starting
at the indicated $w$. Whenever the product dominates a test in all
three coordinates, remove the factors cut properly and restart.

| $q$ | First $w$ | $d$ |
|---:|---:|---|
| 1 | 16 | 73, 57, 46, 38, 32, 28, 6 |
| 2 | 15 | 65, 50, 39, 32, 27, 23, 13 |
| 3 | 14 | 75, 55, 42, 35, 30, 24, 21 |
| 4 | 16 | 41, 33, 27, 23, 14 |
| 5 | 20 | 8 |

The minimum at $(35,17,3)$ is
$36568198740479009539963248663958916129/1838599$.
Enumeration with $4q\le w\le4d$ leaves 2,566 triples including
the empty product. The following four need special treatment.
If reducible, retain the product and charge a proper partition.
Otherwise we produce one proper auxiliary on all regular words
of the factor, unless that population is empty.

## Three alternatives for one auxiliary

Set $m=8000000$, $s=A/n$. In the table $W,c,X,J$ apply to the
stopped comparison with $v=18560000$. The other columns give the
excess limit, variance threshold and quadratic penalty.

| $(d,w,q)$ | $W$ | $c$ | $X$ | $J$ | $E$ | $10^7 V$ | $K/10^6$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| (34,17,3) | 9750000 | 1484000 | 8320000 | 121000 | 115000000 | 140 | 330 |
| (28,18,3) | 9520000 | 1480000 | unrestricted | 152000 | 206000000 | 239 | 345 |
| (29,18,3) | 9500000 | 1479000 | unrestricted | 131000 | 78000000 | 90 | 310 |
| (13,20,4) | 9640000 | 1504000 | unrestricted | 136000 | 80000000 | 85 | 510 |

Both complete comparisons use
$(W,v,c,X)=(9644160,\lfloor(m-1)A/D\rfloor,1506960,8318240)$.
For $e\ge E$ take uniform orders and $L=mA$, subtracting the loss
at $E$. Otherwise let $p_a$ be the hit probabilities of a distribution
on the regular words minimizing $V'=n^{-1}\sum_a(p_a-s)^2$.

If $V'\ge V$, projection onto the convex hull of hit indicators gives
$\sum_{I_f}(p_a-s)\ge nV'$ for every word. Follow
[common weighted orders](graded-hit-orders.md) with
$h=\operatorname{round}(Z/M_+)=14486467$ and
$$
 m_a=\lfloor m+h\sqrt{V/V'}(p_a-s)\rfloor,\qquad
 L=(m-1)A+\lfloor nhV\rfloor .
$$
These are nonnegative since $m>hs$, and sum to at least $L$ on
every chosen hit set. At fixed positive tuple, increasing $b$ relaxes
the promotion limit $\min(b,X-x)$ and leaves the other limits unchanged.
The triangular order thus increases strictly. Each integer slope
jump of $R$ is at most $M_+$. By the central slope estimate in the
linked proof, rounding down and summing costs at most
$M_+(n/8+nh^2V/2)$ above $nR(m)$, since the unrounded shifts sum to
zero. Subtract this cost and the complete loss at zero excess from
$S(L)$. Neither complete test uses a negative-width refund.

For $0\le e\le E$ and $V'\le V$ take the stopped support with
$L=mA$. Use the actual $\mu=5,\ldots,17$ in the first row.
Here the terminal rank must use the true caps. In the other rows
the positive cap is redundant. Set $T=mZ$, $H=(dD-w+\gamma)/A$,
and define
$$
 F_J(e)=\sum_{\text{step }J}(mA+W-J(dD+\gamma+e)-Dt)_+,\qquad
 B(e)=\frac{S(mA)-\mathcal L_J(e)-F_J(e)}T .
$$
The terminal global dimension is at most $F_J$ by $p'\le W_J$.
Hence $B$ is concave. Select $0\le\lambda\le n(B(E)-B(0))/E$
and verify for every integer $g\ge0$ and $0\le u\le1$ that
$$
 B(0)+\frac nT R_J((m-Jg)_+)+\lambda u(g-H)+K((u-s)^2-V)>0 ,
$$
where $R_J$ is the enlarged rank on the terminal caps. Indeed
$\sum_a p_a(g_a-H)\le e$ by averaging the separant allowance.
Averaging the test at $(g_a,p_a)$ gives
$B(e)+\sum_a R_J((m-Jg_a)_+)/T>0$, contradicting failure of all
[comparisons through the stop](stopped-quotient.md#the-signed-inequality).
The hit probabilities enter only in this contradiction. The
uniform chain applies to every word regardless of its probability.

The verifier minimizes at $u=s-\lambda(g-H)/(2K)$ clipped to $[0,1]$
and stops at $g=\lceil m/J\rceil$ since the rank then vanishes and
the rest is nondecreasing for fixed $u$. The rank as a function of
$g$ is a sum of positive parts of affine functions. Secants between
adjacent integers therefore bound it below at all integers. The
verifier takes the maximum of zero and such lines, adding lines as
needed. The trial choice of $\lambda$ is checked by exact inequalities.
The tightest stopped row uses $\mu=15,\lambda=4640904$. At orders
15 and 16 the direct triangular counts agree with the accelerated ranks.

| Triple | Weighted | Large excess | Stopped lower bound |
|---|---:|---:|---:|
| (34,17,3) | 0 | 547 | 15 |
| (28,18,3) | 1033 | 563 | 4241 |
| (29,18,3) | 1342 | 1236 | 14115 |
| (13,20,4) | 2392 | 1083 | 282635 |

Entries round down the complete margins divided by their own $mZ$
and the stopped site bounds as displayed. The first weighted margin
is strictly between 0.95 and 0.96 before rounding. At one fewer
agreement the same sufficient test gives a negative lower bound.
This does not imply failure of the list bound.

## Population

Use $K_2,P_1,J_a,L_3,L_4$ from [eighth cuts](eighth-cuts.md#total-population)
at the new $A$. For a terminal product pay the prior cost
$$
\begin{aligned}
 C(d,w)={}&V_4(5568,2904)K_2+P_1(428-2d,223-2w)+P_1(214,111)\\
 &+J_{\rm Early}(214-d,111-w)+J_{\rm Middle}(84-d,24-w).
\end{aligned}
$$
This covers outside and singular words and the removed factors
of each stage. The verifier checks 161,060 cofactor inequalities.
For $1\le q\le4$ add the maximum sum of
[finite Taylor graph charges](finite-taylor-graph.md#eighth-rate-certificate)
over feasible partitions, requiring at least two parts for the four
special retained products. For $q=5$ we have $d\le7$. Use the
[total-degree differential cut](differential-cuts.md) $5d^5L_4^4$
and check that it covers every proper partition as well.
The empty product adds zero. If a special irreducible product is
removed, use instead
$$
 C(0,0)+4L_3^3\Phi(\max(d,w+1),w+1;d,w;18560000,9750000).
$$
The caps cover each of the three alternative auxiliaries. This
charge is paid once and leaves no further regular factor.
The empty-product maximum includes this removal of $(34,17,3)$.

| Maximizer by retained last degree | Rounded ceiling |
|---|---:|
| (0,0,0) | 5927638034499246436729777147398625315 |
| (72,16,1) | 150949699454369020451122338857729354880 |
| (49,16,2) | 152206550644041838508499709139154867879 |
| (23,19,3) | 152631701041138276766015695670074305597 |
| (32,17,4) | 151104849796291237551634284091412450613 |
| (7,20,5) | 28624836765877300653447919726908807624 |

Here $6A\ge n$, $7(A-k)\ge n$ and $0<A-D<n/4$.
The starting caps including twice the primary caps are below
$k-2600$. The characteristic exceeds the interpolation cutoffs,
$10kv$, and the selected cycle costs with their cut multipliers
since $7^4\cdot10^{44}<2^{250}<p$. The maximum leaves
1463486580820379662806458856827218888 below the minimum sponsor
budget. Run the [verifier](../../../scripts/probes/fourth_order_lists/stopped_eighth.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/stopped_eighth.py
~~~
