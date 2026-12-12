# Missed sites also cost multiplicity

Keep the [separate degree calculation](separate-degrees.md), including
its assumptions on primes, length, sites and width. The following
bounds are written proofs with [exact arithmetic](../../../scripts/probes/fourth_order_lists/hit_miss_contact.py).

| Rate | Agreements $A$ | Safe errors | Gain | First failure at least |
|---|---:|---:|---:|---:|
| 1/2 | 724,637,901 | 349,103,923 | 67,469 | 349,103,924 |
| 1/4 | 476,419,493 | 597,322,331 | 110,632 | 597,322,332 |
| 1/8 | 313,823,015 | 759,918,809 | 82,030 | 759,918,810 |
| 1/16 | 207,879,818 | 865,862,006 | 562 | 865,862,007 |

## From one solution to the whole list

The [telescoping argument](telescoping-quotient.md) bounds the
sum of the contact orders of a polynomial $G$ at the agreements
of one regular solution. A single solution could take its agreements
at exactly the most expensive sites. Asking for many solutions at once
creates a restriction. A large number of sites consistently hit by
the entire list would force two distinct polynomials to agree too often.
The leading quadratic coefficient lets us put this restriction to use.
It pays for each expensive hit and also pays at a missed site when
the local order exceeds its entire ordinate degree.

Write $D=k-1$, $\delta=A-D$. In the quotient argument consider
a remaining product $G$ with last degree two, derivative weight
eight and total jet degree $d\le9$. Let $g_a$ be its contact at
site $a$, $\Delta$ its coarse weighted degree. Its coefficient
$B=[Y_4^2]G$ depends only on $X,Y_0$ because the last power uses
all eight derivative units. Its ordinate degree is at most $d-2\le7$.
Let $b_a$ be the multiplicity of $B$ at $(a,y_a)$.

The coefficient of $U_4^2$ in the forward chart has order $2+b_a$.
Use the equivalent backward chart
$$
 Y_0=y_a+TY_1-T^2Y_2+T^3Y_3-T^4Y_4+T^5U_4.
$$
At order $r\ge g_a$ the degree in $U_4$ is at most $\lfloor r/5\rfloor$.
Returning to the forward chart, an additional $U_4$ must come with
$T$ from $Y_4=U_3+TU_4$. Hence
$$
 b_a\ge g_a-\min(2,\lfloor g_a/5\rfloor).
$$
Indeed $r+(2-\lfloor r/5\rfloor)_+$ is nondecreasing in $r$.

Put $H=\{a:g_a\ge10\}$. At any site in $H$, $b_a\ge8$, so
$B(a,Y_0)$ is identically zero by the bound seven. Thus $B(X,f)$
has at least one zero there even if $f$ misses. At most seven
distinct polynomials have $B(X,f)=0$ identically by the root bound
over the rational function field. For any other solution, fix a set
$E$ of $A$ hits. The degree bound on $B(X,f)$ gives
$$
 \sum_{a\in E}g_a\le\Delta-2D+A+|H\cap E|-|H\setminus E|.          \tag{1}
$$

Take any $n$ distinct such words, choosing one $E$ per word.
Write $p_a$ for the fraction of their sets containing $a$.
Off-diagonal intersections have size at most $D$ by the degree
bound on differences of packed messages. Thus
$$
 \sum_a p_a=A,\qquad \sum_a p_a^2\le D+(A-D)/n<D+1.
$$
For $h_a={\bf1}_{a\in H}$ we have $|p_a-h_a|\ge p_a(1-p_a)$.
By Cauchy–Schwarz,
$$
 \sum_{a\in H}(2p_a-1)=\sum_a p_a^2-\sum_a(p_a-h_a)^2
 \le D+1-(\delta-1)^2/n .
$$
Averaging (1), at least one of the $n$ words has contact sum at most
$\Delta+\gamma$, where
$$
             \gamma=\delta+1-\lfloor(\delta-1)^2/n\rfloor .
$$
Consequently fewer than $n$ words violate that bound. In a deletion
step set aside at most $n+7$ words including the exceptional roots
of $B$. Apply the quotient chain with cutoff $mA-i(\Delta+\gamma)$
to the others. The local multiplicities remain $(m-i g_a)_+$.
The dimension test uses no individual word except to justify
vanishing on those retained. This procedure is valid even if none
remain. All deletion steps together cost at most
$(n+7)(1+\lfloor W_4/l\rfloor)$ extra words since each deleted factor
has positive derivative weight. The verifier uses this saving only
at quarter and eighth rate, where the original loss would fail
at the same parameters.

## Exact boundary widths

Use $\gamma=\delta$ in every other test. In the
[chain of spaces](telescoping-quotient.md#the-chain-of-spaces) the loss
at stage $i\ge1$ from a jet monomial of degree $t$ is at most
$$
 (L+\gamma-Dt)_+-(L-Dt)_+,\qquad L=mA-i(Dd+\gamma).
$$
The difference is nondecreasing in $L$ and $\Delta\ge Dd$.
The expression is $\gamma$ for $Dt\le L$, zero for $Dt\ge L+\gamma$,
and the actual remaining width in between. Count the full layers
by the original Gaussian binomial prefix with caps $v-id,W-iw,c-iq$.
Take consecutive differences for **every** intervening integer $t$.
There can be several, since $\gamma$ can exceed $D$. The verifier
compares 60 small cases to explicit monomial enumeration.

For fixed $\gamma$ the exact loss is nonincreasing in $d,w,q$.
Use the same boundary tests as in the separate degree proof, taking
$d\ge\lceil w/4\rceil$ since each slot has derivative weight at most
four. When using the improved $\gamma$ for $q=2,w=8,d\le9$ also
test $d=10,w=8,q=2$ at the unreduced loss. Last degree above two
automatically has weight at least twelve.

## Numerical inputs

At half rate use auxiliary $(m,W,v,c)=(7600,5320,10228,855)$.
The other auxiliary supports and all primary supports are unchanged.
The residual limits begin at weights four and eight, respectively.

| Rate | $l$ | Linear limits | Higher limits | Multiplier |
|---|---:|---|---|---:|
| 1/2 | 38 | 81, 56, 17, 6, 3 | 3 | 296 |
| 1/4 | 43 | 95, 95, 47, 20, 10, 5, 3 | 4, 3 | 828 |
| 1/8 | 59 | 111, 111, 111, 64, 33, 19, 12, 8, 6, 4 | 7, 4 | 2,688 |
| 1/16 | 55 | 158, 158, 158, 158, 87, 51, 32, 22, 15, 11, 9, 7, 5 | 19, 9, 5 | 7,200 |

The primary inequality and all auxiliary margins are strictly
satisfied. The rounded multiplier covers the residual product by
the two linear cases or the cheaper of the two general charts,
choosing a common chart for every factor in the product. The verifier
adds the full off-factor, deletion and exceptional costs and checks
the total against the BLS budget. On the same supports and limits
one fewer agreement fails a boundary test at each rate.
