# Linear weight-eight factors at 723,000,000 agreements

Take $A=723000000$, $n=2^{30}$, $D=2^{29}-1$ and
$\gamma=A-D+4=186129093$. Use the
[regular linear setting](linear-last-half.md) on any injective
grid over a prime field of size at least the BLS scalar prime,
any positive interleaving width and one centre. Suppose $H$ is
primitive and irreducible over the packed function field, linear
in $Y_4$, with derivative weight eight and total jet degree $d$.
Write $\Delta$ for discounted degree and $g_a$ for forward order.
Consider trajectories on which the last partial is nonzero and
which have at least $A$ hits.

For **every grade and discounted degree**, the following proper
sections suffice. The caps sum total jet degree and weight within
each row. Each population ceiling includes the exceptions.

| $d$ | Method | Caps | Exceptions | Population at most |
|---:|---|---|---:|---:|
| 17 | Eight ranges | $(265280,144184)$ | 14 | 10673717648212172873668208086846590 |
| 18 | Two ranges | $(66320,36046)$ | 15 | 2836926989073445951810969847000191 |
| 19 | Signed | $(3400000,1947150)$ | 0 | 161171733123301019866455019537706666 |
| 20 | Signed | $(3400000,1947150)$ | 0 | 170273715509565159641408331791786666 |
| 21 | Signed | $(3400000,1947150)$ | 0 | 179375697895829299416361644045866666 |
| $\ge22$ | Uniform | $(322023,176511)$ | 0 | Depends on degree |

This is a written branch result. The enclosing list argument
accounts separately for singular trajectories and other factors.
For degree 17 take 722000000 of the hits and apply
[the eight-range proof](seventeen-ranges.md).

## Two ranges at degree eighteen

Fix one set $I_f$ of $A$ hits per trajectory. Its deficit
$u_f=\Delta+\gamma-\sum_{a\in I_f}g_a$ is nonnegative by the
separant bound. Use the [Newton polygon argument](newton-half.md#primitive-groups)
with the [additional prices](newton-prices-half.md), as in
[deficit and variance](seventeen-ranges.md#deficit-and-variance).
Choose a shortest positive-slot monomial of weight eight with
nonzero coefficient $B(X,Y_0)$. Its length $r$ is between three
and eight. Exclude at most $18-r\le15$ roots of $B(X,f)$.

For a distribution on the other words let $p_a$ be the probability
of choosing site $a$, $\alpha=A/n$, $V=n^{-1}\sum_a(p_a-\alpha)^2$.
Group the primitive factors of $B$ by multiplicity $\lambda_i$ and
retain groups of ordinate degree $d_i\ge2$. The retained mass
$m_0=\sum_i\lambda_i d_i$ is at most $18-r$. The cited proof
uses the degree only to bound this mass, the number of excluded
roots and the valuation denominators. In particular
$\deg_{(1,D)} B\le\Delta-rD+8$, so after removing degree-one
evaluations its height excess cancels in the same way.

Explicitly, for each row $(c,s,q,(z_{ij}),(b_i))$ of denominator
$M=10^8$ the resulting inequality is
$$
 M\mathbb E u_f\ge M((r+m_0-1)D+A-4)-cn-sA-qn(\alpha^2+V)
 -D\left(\sum_{i\le j}z_{ij}d_i(d_j-[i=j])+\sum_i b_i d_i\right).
$$
Use $V_0=9/10000$. The verifier enumerates every partition of
mass at most $18-r$ with each part repeated at least twice,
including the empty partition. It checks all local inequalities
with valuation denominator $\operatorname{lcm}(1,\ldots,15)$,
for 388 rows and 387029 states. At $V=V_0$ the minimum lower
bound on $\mathbb E u_f$ rounded down is 39445682, at length
three and partition $(3,3,3,3,3)$. Since $q\ge0$, **every**
distribution supported on $u_f<20000000$ therefore has $V>V_0$.

For both ranges use [the range comparison](seventeen-ranges.md#interpolation-in-each-range)
with $(m,W,v,c,C)=(24615,18023,33160,3342,116130)$ and the
same jet count $Z$, positive-tuple count $P$ and rank.
The surplus $S$ uses the present $A$. The sum of positive-step
counts with shifts $(18,8,1,54)$ is $\mathcal L=1641991043400313925611$.
For $u_f\ge20000000$ the floor of
$(S-(\gamma-20000000)\mathcal L)/(mZ)$ is **68049**.
On the other words use [weighted orders](weighted-curvature.md#weighted-interpolation)
with $\ell=19604$ and $L=(m-1)A+\lfloor n\ell V_0\rfloor$.
Here $V_0<1/1000$ and $\ell A<mn$. The floor of
$$
 \frac{S+(L-mA)Z-Pn(9\ell^2V_0/14+\ell/10)-\gamma\mathcal L}{mZ}
$$
is **130217**. Both equations cut the same irreducible factor
properly, each on its own population.

## Signed and uniform comparisons

Use the [single signed comparison](linear-w-half.md#six-single-comparisons)
with $(m,W,v,c,C)=(2517750,1947150,3400000,385650,11910050)$.
The centre and reference count select the price. Transfer the
normalized floor to the present $A$ by adding $A-A_0$, since the
slope at fixed price is the normalization denominator. The excess
slope is nonnegative. The verifier checks all 51 grades
$3d\le\mu\le3d+16$ and 1479 contacts $0\le g\le d+8$ in total.

| $d$ | Centre | $A_0$ | Minimum floor at $A$ |
|---:|---:|---:|---:|
| 19 | 14 | 723120000 | 31401 |
| 20 | 15 | 723080000 | 140322 |
| 21 | 16 | 723000000 | 206292 |

At degree 21 the minimum occurs at grade 63 and contact 16,
with price 42607 and order intercept 3199462.

For $d\ge22$ use the [uniform test](linear-last-half.md#two-uniform-comparisons)
with its support and shifts $(22,8,1,66)$. The shifted sum is
1322760838054451159870915726 and the normalized floor is **3956**.
Larger actual shifts only decrease the loss.

Apply the [regular population charge](linear-last-half.md#population-charge-and-replay)
with filtration $(d-1,5)$ separately to each section in degrees
17 through 21. The table sums the rounded charges and adds the
root exclusions once. The last row gives a proper section without
specifying a common population ceiling for unbounded degree.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/eight_linear.py)
with assertions enabled. Degree 17 uses the previously verified
[range certificate](../../../scripts/probes/fourth_order_lists/seventeen_ranges.py).

~~~sh
python3 -B scripts/probes/fourth_order_lists/eight_linear.py
~~~

## Degree eighteen at 722,000,000 agreements

There is also a stronger independent result for degree 18.
In this section only take $A=722000000$, $\alpha=A/n$ and
$\gamma=185129093$. The same regular population has size at most
**180365997821980410680972901980040544**. This uses 13 sections
of aggregate caps $(4186299,2294643)$ and at most 15 excluded roots.

The limiting Newton partition has length three and five copies of
multiplicity three, hence a squarefree quintic cubed. Replace its
row by all four choices below, retaining the same scale $10^8$.
Use the original rows for the other 387 partitions.

| $c$ | $s$ | $q$ | $z_{11}$ | $b_1$ |
|---:|---:|---:|---:|---:|
| 2435177022 | −6890483839 | 6127651377 | 33620074 | 0 |
| 1312144797 | −3548302960 | 3642435783 | 33619691 | 0 |
| 738333642 | −1838894773 | 2371110773 | 33622372 | 0 |
| 425140488 | −904597130 | 1676581044 | 33618969 | 0 |

For each row let $b$ be the floored lower bound on expected deficit
at zero variance. At variance $V$ this yields $b-qnV/M$.
Take the maximum over choices for a given partition and then
the minimum over partitions to obtain $G(V)$. The verifier checks
all 391 choices against the local Newton states before using them.

For interpolation take the uniform support
$(m,W,v,c,C)=(240000,176511,322023,33030,1131402)$ and
$P=1678718729162113231$ positive-slot tuples including zero.
Set $\kappa=97/100$ and $\ell=\operatorname{round}(Z/(\kappa P))=251932$.
The shift mass at $(18,8,1,54)$ is 1430022686255596488429391238.
The improvement in rank cost comes from checking the following
bound for the [convex rank function](weighted-curvature.md#a-bound-on-slope-changes)
on the whole real interval $-199000\le z\le98000$.
$$
 R(m+z)\le R(m)+sz+P(\kappa z^2/2+2048),\qquad
 s=(R(m+1)-R(m-1))/2 .
$$
For each sign start at zero and increase the absolute displacement
$x$ to $\max(128,\lfloor9x/8\rfloor)$, clipping at the endpoint.
This gives 122 intervals. The function
$(R(m+z)-R(m)-sz)/P$ lies below each corresponding secant by
convexity. Subtract $\kappa z^2/2$ from the secant of slope $t$.
Its maximum is at $t/\kappa$ clipped to that interval. The verifier
checks that value is at most 2048 using exact triangular counts.

Partition the deficits in descending order by the lower endpoints
below, including each lower endpoint and excluding the preceding
one. The first range extends without bound.

| Lower deficit | $10^6V_0$ | Floor |
|---:|---:|---:|
| 81638063 | 0 | 1452 |
| 75833627 | 155 | 1452 |
| 72419147 | 243 | 1452 |
| 69237473 | 325 | 1452 |
| 66094600 | 406 | 1452 |
| 62951727 | 487 | 1452 |
| 59847655 | 567 | 1452 |
| 56743583 | 647 | 1452 |
| 52087474 | 767 | 1452 |
| 44986909 | 950 | 1452 |
| 34200258 | 1228 | 1452 |
| 13907386 | 1751 | 1452 |
| 0 | 2878 | 434589 |

Use uniform order in the first range. For each other range the
verifier checks that $G(V_0)$ exceeds the preceding endpoint.
Consequently every distribution in the range has $V>V_0$.
Choose the minimum-norm hit vector and shifts
$z_a=\ell\sqrt{V_0/V}(p_a-\alpha)$ as in the range comparison.
The certified interval contains all shifts since
$\ell\alpha<199000<m$ and $\ell(1-\alpha)<98000$. The shifts sum
to zero and their squares sum to $n\ell^2V_0$. Monotonicity after
flooring the orders gives rank debit $Pn(\kappa\ell^2 V_0/2+2048)$
at cutoff $(m-1)A+\lfloor n\ell V_0\rfloor$. In every row subtract
the shift mass times $\gamma$ minus the lower endpoint, meaning
$\mathcal L(\gamma-u_{\rm lower})$, and divide the resulting
surplus by $mZ$ for the indicated floor. Each range gives a proper
section on its population. The verifier adds the root exclusions
once after summing the thirteen section charges.
