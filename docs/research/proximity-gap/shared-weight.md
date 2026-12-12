# Sharing the weight of common primary factors

Let $n=2^{30}$, $k=2^{26}$ and let the prime field have size
$p\ge P_{\rm BLS}$. On every injective grid, for every positive
interleaving width and every received word, **204,413,334 agreements**
give list size at most $\lfloor p/2^{128}\rfloor$. Thus the first
failure is at least **869,328,491**, a gain of 70,517 errors over
[the previous multiplicity bound](primary-multiplicity.md). This is
a computer-assisted written result. The exact threshold remains open.

Using multiplicity $\ell=40$ makes some individual intersections too
expensive for the previous uniform estimate. But a factor with a large
minimum multiplicity divides every primary equation to that power.
It leaves little derivative weight for other such factors. We also
use a larger auxiliary support for twelve tests once the remaining
product has small degree and weight.

## Two constraints on the same factors

Use [the primary factor argument](primary-multiplicity.md#the-weight-calculation)
with reduced caps $(x,y)$, $V=\lfloor 2x/\ell\rfloor$ and
$T=\lfloor 2y/\ell\rfloor$. Take the distinct irreducible factors $H$
involving $Y_4$ of the chosen compressed equation. Write $(i,j)$ for
a factor's actual total degree and derivative weight, and $r$ for its
minimum multiplicity across the nonzero reduced primary equations.
The exceptional powers have already been removed, so $0\le r<40$.
Weight additivity gives both inequalities
$$
                  \sum_H j\le T,\qquad \sum_H rj\le y.
$$
The first uses the compressed equation. For the second, fix any
nonzero reduced member. It is divisible by $\prod_H H^r$, even when
different members attain the minima for different factors.

Put $G=j+1$, $E=\max(i,G)$, $z=\min(r,40-r)$ and
$$
 (A_1,A_2)=\frac{2(x-ri,y-rj)+z(i-1,j-4)}{2(40-r)} .
$$
Use the proper intersection with $R^2(H_{Y_4})^z$ where $H^r R$
attains the minimum. The [local multiplicity inequality](primary-multiplicity.md#one-equation-on-the-whole-factor)
and the [graph estimate](separant-ladder.md#arbitrary-base-varieties)
give its cost as at most
$\Phi(E,G;i,j;A_1,A_2)(8B^3/3+K_2)$, with $B=kn/A$,
$A=204413334$ and $K_s=\sum_{h=0}^s(2B)^h$. Compare the ratios
$$
   u_H=\frac{T\Phi(E,G;i,j;A_1,A_2)}
              {j\Phi(V,T+1;V,T;V,T)} .
$$

Call a factor large when $r=39$ and $100j>43T$. For every such
case the verifier checks
$$
             100j\le52T,\qquad 100(y-rj)<21\cdot31T.
$$
The two sums above force any other factor to have $100j'\le57T$
and either $r'\le30$ or $100j'\le21T$. In particular there is at
most one large factor. Call a factor satisfying these two restrictions
a possible companion.

For the caps below the exact checks give the following upper bounds,
rounded outward.

| Class | Upper bound on $u_H$ |
|---|---:|
| Any factor that is not large | 0.5004 |
| Large factor | 0.6601 |
| Possible companion | 0.2736 |

In the absence of a large factor the first row suffices. Otherwise
the large factor uses a fraction $t=j/T\le0.52$ of the weight, and
the rest contribute at most $0.2736(1-t)$. Hence in both cases
$$
 \sum_H (j/T)u_H\le\max(0.5004,0.52\cdot0.6601+0.48\cdot0.2736)
 \le \rho=503/1000.
$$
Thus [equation (3)](primary-multiplicity.md#the-weight-calculation)
holds with this $\rho$ for the whole primary count away from the
initial product.

For reproducibility, test $0\le r<40$ and every $4\le j\le T$
with $rj\le y$. The slot weights imply $i\ge j/4$. Use upper
endpoint $V$ for $2r\le40$ and $x/r$ otherwise. After clearing
the ratio denominator the inequality against a fixed bound is convex
piecewise affine in $i$, since $A_2\ge0$ and $E=\max(i,j+1)$.
At either endpoint, $x=13046-40d$ and $V=652-2d$ make the difference
of the two sides convex piecewise affine in $d$. The classes depend
only on $r,j,T$. Testing $d=0,125$ therefore covers every terminal
degree. The weight subtractions from 6301 are $40$ times each of
$0,\ldots,32,46,91,126$. This gives 1,313,124 endpoint checks.

## Interpolation and two auxiliary supports

Use the [discounted primary cutoff and auxiliary refund](primary-cylinder.md#the-two-supports)
with the following supports. In each tuple the entries are multiplicity,
derivative weight cap, total degree cap and last degree cap.

| Support | Tuple | Local rank |
|---|---|---:|
| Primary | $(4310,6301,13046,918)$ | 9070165357921218604 |
| First auxiliary | $(10805,15441,33166,2135)$ | 2051934153526218794439 |
| Second auxiliary | $(32415,46800,99498,6750)$ | 1562001477206234135681217 |

The primary cutoff $875666590877$ gives margin 4138 at $A$,
margin $-133$ at $A-1$ and regular cofactor margin 137256429.
The initial squarefree product of all common exceptional last-slot
factors has caps $(326,157,22)$. Denote the terminal triple by
$(d,w,q)$ and allow $(0,0,0)$ for the empty product.

The [verifier](../../../scripts/probes/fourth_order_lists/shared_weight.py)
uses the ordinary quotient test with allowance $A-(k-1)+4$ on both
auxiliaries. As long as a boundary of the first table is violated,
delete a factor using the first support. Row $q$ of `CAPS` starts at
weight $4q$. Test one above each cap, the next weight in every row
and $(8,32,8)$ to cover all larger last degrees by monotonicity.
The refund starts at 32912. The smallest of 121 margins is
2187028044999793127381830 at $(30,30,3)$. On passing this table
the remaining product has $d\le125$, $w\le32$ and $q\le7$.

At the indicated weights and last degrees, now use the second
support to exclude degrees at or above the following boundaries.

| $q$ | Weights | First excluded degrees in order |
|---|---|---|
| 2 | 27 | 53 |
| 3 | 25 through 29 | 59, 52, 46, 41, 37 |
| 4 | 25 through 28 | 57, 50, 44, 40 |
| 5 | 26 and 27 | 50, 44 |

Its refund starts at 98736. The smallest margin is
138316955417369369942233088286 at $(52,26,3)$. After every deletion
check the first table again before applying the second. Each deletion
removes at least one factor. From the first use of the second support
onwards the degrees and weights can only decrease. In particular the
aggregate pair for all deletions made with the second support is at
most $(125-d,32-w)$, including when there are no such deletions.

## Joint charge

Partition by the actual weight of the initial exceptional product,
before any auxiliary deletion. For an interval $[a,b]$ in the table
below use $x=13046-40d$ and $y=6301-40\max(a,w)$. The terminal product
divides the initial one. These residual caps follow by dividing out
the actual minimum exceptional powers away from their zero sets.

In addition to the primary charge above, use
[the exceptional-product accounting](primary-cylinder.md#covering-all-exceptional-words)
with $J_*$ the [deletion estimate](separant-caps.md#4-charging-deletions-on-a-cylinder).
The initial singular points and the regular low-contact class together
cost at most
$$
 \Phi(325,b-4;326,b;325,b-4)K_3
 +\frac{B^3}{39}J_*(326,b;13046,6301).
$$
The aggregate first-support deletions are bounded by the initial
pair less the terminal pair. Adding the high-contact charges from
both supports therefore costs at most
$$
 (k+4)^3\big[J_*(326-d,b-w;33166,15441)
               +J_*(125-d,32-w;99498,46800)\big].
$$
Finally add $(k+4)^4$ times the maximum sum of graph costs over
all partitions of the terminal triple, zero for the empty product.
Use [successive separant derivatives](separant-ladder.md) when
cheaper, including the fixed-offset extension for $q>5$.

Maximizing the sum before rounding over all 7,221 terminal triples in
each interval gives the following ceilings.

| Initial weight | Maximizing $(d,w,q)$ | Ceiling |
|---|---|---:|
| 0 through 45 | $(66,24,4)$ | 153991557495156618138116661916558576243 |
| 46 through 90 | $(51,26,3)$ | 142957989079829243076356761314805915631 |
| 91 through 125 | $(66,24,4)$ | 135947150779900455280077813224699197396 |
| 126 through 157 | $(66,24,4)$ | 144180034012015633541936504649150836479 |

The minimum sponsor budget exceeds the largest ceiling by
103630126802038290705492610342948242. Run
`python3 -B scripts/probes/fourth_order_lists/shared_weight.py`
to regenerate the ranks, test margins, ratios and charges. The
geometric arguments and the overall result remain outside Lean.
