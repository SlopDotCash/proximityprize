# Higher weights at 722,400,000 agreements

Use the [half-rate reduction](primary-7224.md), one centre, any
injective grid of length $n=2^{30}$ over a prime field of size at
least the BLS scalar prime, and positive interleaving width. Put
$D=2^{29}-1$, $A=722400000$ and $\gamma=A-D+4=185529093$.
Let $H$ be the primitive irreducible equation in that reduction.
Write $q,w,d$ for last degree, derivative weight and total jet
degree. Use its grade bounds on $\mu=\max(3t+2x)$ with $t$ total
degree and $x$ positive-slot length.

For $q=1,2$, weight 11 and degrees 22 through 26, or weight 12
and degree 22, the number of regular trajectories on $H$ with
the specified agreements is at most
**2843267528633303010229784037129453612**.
This statement assumes the indicated grade bounds.

## Paying for actual and retained degree separately

Choose a shortest top-weight monomial of positive length $r$
and its coefficient $B(X,Y_0)$. Use the
[translation losses at the actual weight](higher-weights.md)
and the [grouping by multiplicity](nine-ranges.md#one-coefficient-and-its-newton-polygons).
For the moment calculation delete groups of ordinate degree one.
Write $\pi$ for the remaining multiset of multiplicities with each
multiplicity repeated according to the degree of its group.
Then $d_0=r+\sum\pi$ satisfies
$$
 d_0\le r+\deg_{Y_0} B\le d,\qquad
 3d_0+2r\le 3(r+\deg_{Y_0} B)+2r\le\mu .
$$

For $d_0\le21$ use [the earlier calculation](higher-weights.md#accounting-for-contact-and-width)
on a subset of 722000000 hits. The height allowance after
evaluation of the discarded groups uses $d_0$ in the adjusted
contact inequality, and the quotient count uses lower bounds on
actual gradings. Thus the same four sections suffice, charging
their solutions and the roots of $B$ at the actual degree.
In particular this handles **all of weight twelve**. There
$\mu\le3\cdot22+4=70$ whereas $d_0=22$ would give
$\mu\ge3\cdot22+2\cdot3=72$.

For weight eleven and $d_0\ge22$ use all $A$ hits. If $d_0\le23$,
shift by $(22,11,1,66)$ per step in degree, weight, last degree
and grade. For $d_0\ge24$ shift by $(24,11,1,72)$. Let $\mathcal L$
sum the counts after all positive shifts. Use the same support,
$Z,J,K,\ell$ and two intervals as [the weight-eleven proof](eleven-middle.md#shorter-coefficients)
with the new surplus $S=1065650428854037243954239124097078892$.
The cutoffs $U$ and variance thresholds $V_0$ are as follows.

| $d_0$ | $\mathcal L$ | $U$ | $10^7 V_0$ | Uniform floor | Second floor |
|---:|---:|---:|---:|---:|---:|
| 22–23 | 6136021812863055978573354252 | 11867868 | 2800 | 109 | 2890 |
| 24–26 | 5971116469704296905929989863 | 7071560 | 1615 | 106 | 117 |

The first floor is $(S-(\gamma-U)\mathcal L)/(mZ)$ rounded down,
covering deficit at least $U$. The second is
$$
 \left\lfloor\frac{S+(\lfloor n\ell V_0\rfloor-A)Z-
 n(J\ell^2 V_0/2+K\ell/12)-\gamma\mathcal L}{mZ}\right\rfloor .
$$
It covers deficit below $U$ whenever every distribution in that
interval has variance at least $V_0$. For this use the
[weight-nine price inequalities](nine-ranges.md#price-verification)
at the new $A$, subtracting two from the intercept to account for
weight eleven. The moment test requires $B_\pi-2-QnV_0>U$, where
$Q$ is the curvature after division by $10^9$. Test every retained
partition allowed by at least one actual degree and its grade cap.
Of 1473 partitions, 1459 pass, using 722544 compressed local checks.
The minimum margin rounds down to 5947161. This uses 1380 previous
prices, seven [additional prices](../../../scripts/probes/fourth_order_lists/higher_7224.json)
and the default discriminant prices for the rest.

## The fourteen exceptions

These require a different use of the same coefficient. Restore all
possible singleton groups by adjoining distinct positive multiplicities
absent from $\pi$, of total at most $d-d_0$. Let $\pi'$ denote the
restored multiset. Test **every** integer grade between
$\max(3d,3(r+\sum\pi')+2r)$ and the upper grade bound at $d$.
For each of the 33 resulting full patterns use the
[signed section comparison](signed-7225.md#signed-rows-and-population)
at $A$, with $w=11$ and the length losses for eleven. Include both
branches whenever a group is evaluated at the mean of its roots.
The supports $(m,W,v,c)$ are $(50000,42013,67994,8482)$ and
$(100000,79000,136000,16000)$, plus the graded support
$(50000,40000,67400,8000)$ with $3t+2x\le237000$.
The latter subtracts the actual grade in the multiplier.
The verifier uses the supplied prices to recompute each local
intercept and checks the strict global inequality.

| Actual degree | Comparisons over both last degrees | Least margin floor |
|---:|---:|---:|
| 22 | 0 | All covered by moments |
| 23 | 28 | 33007785 |
| 24 | 116 | 1741842 |
| 25 | 146 | 250643 |
| 26 | 60 | 360043 |

Each factor has a fixed partition. The signed case needs one
section, the two ranges need at most two and the inherited
calculation needs at most four. Apply the
[regular differential charge](primary-w-half.md#regular-proper-sections)
with aggregate caps $(4\cdot429120,4\cdot235968)$, adding $2d$
for the coefficient and group exceptions. All levels lie below
$k-2600$. The [checker](../../../scripts/probes/fourth_order_lists/higher_7224.py)
maximizes $\lceil Q_3\phi(d,w;4\cdot429120,4\cdot235968)\rceil+2d$
at the allowed degrees.

    python3 -B scripts/probes/fourth_order_lists/higher_7224.py

## Extension to 722,389,251 agreements

At $A=722389251$ and $\gamma=185518344$ the same regular population
bound holds for the opening degree ranges and both last degrees.
Assume the following upper bounds on $\mu-3d$.

| Weight | Degree | Upper increment |
|---:|---:|---:|
| 11 | 22, 23 | 22 |
| 11 | 24 | 21 |
| 11 | 25 | 17 |
| 11 | 26 | 13 |
| 12 | 22 | 10 |

As before, retained degree $d_0\le21$ uses 722 million marked hits.
At weight twelve the new grade cap permits $d_0=22$. In this case
$12\le3r+q$ and $2r\le10$ give $r=4$ or $5$. For either length
every retained partition also occurs in the weight-eleven enumeration
at degree 22. None is sent to the separate signed calculation.
The length losses are verified at both weights. The shifts
$(22,11,1,66)$ are lower bounds at both weights. The only change
needed in the moment inequality is the
[weight correction](higher-weights.md#accounting-for-contact-and-width).
Use $B_\pi-3-QnV_0>U$ for both weights since $w-9\le3$.

Recompute the surplus at the new $A$ to obtain
$S=1059648306503201262985806764367158892$. With the same mass
bounds and curvature constants as above, the two intervals give
the following strict comparisons.

| $d_0$ | $U$ | $10^7V_0$ | Uniform floor | Second floor |
|---:|---:|---:|---:|---:|
| 22–23 | 12835297 | 2965 | 109 | 275 |
| 24–26 | 8066004 | 1838 | 106 | 315 |

At weight eleven add three retained partitions to the fourteen
signed cases. They have $r=6$ and $\pi=1^{20-2j}2^j$ for
$j=3,4,5$. Each has $d_0=26$, leaving no room for a singleton
group. The remaining 1527 partitions use the moment estimate.

For the signed cases restore singletons as above and enumerate
all grades through $91$ in degree 26. Keep the two doubled supports
from the [722,394,512 comparison](focused-grades.md#checking-the-regular-population).
The relaxed cap admits six more full patterns from the original
fourteen cases. Together with the three new retained partitions
these account for nine additional rows in the
[price file](../../../scripts/probes/fourth_order_lists/higher_7224.json).
Six use the graded support $(100000,80000,134800,16000,474000)$
with the actual grade subtracted on the multiplier. The other
three use $(50000,42013,67994,8482)$. The numbers of signed
comparisons at degrees 23 through 26 are $28,116,146,124$,
respectively, and the least margin floor is $673521$.
Every new support fits the same section allowance, so the
population charge and the $2d$ exception allowance are unchanged.

Replay both lowered agreement counts from the repository root.

    PYTHONPATH=scripts/probes/fourth_order_lists python3 -B -c \
      'import higher_7224 as h; h.verify(722389251); h.verify(722394512)'
