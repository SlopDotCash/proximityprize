# Stopping at different grades and heights at half rate

On every injective grid of length $n=2^{30}$ over a prime field
$p\ge P_{\rm BLS}$, for $k=2^{29}$ and every positive interleaving
width, at most $\lfloor p/2^{128}\rfloor$ messages agree on at least
**723,225,000** sites with any given received word. Thus **350,516,824**
errors are safe, a gain of 11,909 over [puncture averaging](shift-half.md).
This is a written proof with [exact arithmetic](../../../scripts/probes/fourth_order_lists/banded_half.py).
The first failure remains unknown.

## Why split the ranges?

In a stopped comparison we upper bound the remaining global dimension
and lower bound the remaining local rank. Both decrease with grade.
Treating grade as completely unknown gives the largest dimension
and the smallest rank. At degree eleven even the smaller interval
$[33,42]$ loses too much at contact nine. There is only one grade for
the entire product at each deletion. This lets us pay for the worst
combination *within* an interval and choose another comparison for
the next interval. There is no sum of list charges across intervals.
The same idea works with the excess in a different way. Its upper
endpoint controls the expense of the early steps and its lower
endpoint reduces the loss on the late steps.

## Common setup

Take $A=723225000$, $D=k-1$, $\gamma=A-D+4=186354093$ and $s=A/n$.
Use [scalar packing and the preceding deletion argument](stopped-half.md)
with the same definitions of regular solutions, forward order $g_a$,
discounted degree $\Delta$, total degree $d$, derivative weight $w$,
last degree $q$ and grade $\mu$. The
[initial supports and aggregate accounting](stronger-linear-half.md)
are unchanged except as stated below. A support is listed in the order
$(m,W,v,c,C)$. Changing $m,c,C$ for one comparison or decreasing $v,W$
does not increase its mixed-degree charge. The primary cutoff and
two-equation surplus are $1787634669152$ and $17817515770578099027564$.
In particular the initial product still has caps $(100,55)$.

## Stopped comparisons

Use the [signed inequality and rank tests](stopped-half.md#three-stopped-comparisons).
For clarity, let the actual grade lie in $[l,u]$. In the quotient loss
through $J$ take lower grade $l$. In the terminal dimension use grade
cap $C-Jl$ and in the rank use $C-Ju$. This follows by inclusion
of the respective monomial spaces. The remaining three caps are
$W-Jw,v-Jd,c-Jq$ as before. With $B=dD-w+\gamma$, write
$e=\Delta+w-dD$, $H=B/A$. For any interval $[e_0,e_1]$ use
the upper chord of the terminal dimension bound $F(e)$ from that
argument. Each contributing width is the positive part of an affine
function and hence convex. Set
$$
 T=mZ,\quad \lambda=\frac{n(F(e_0)-F(e_1))}{T(e_1-e_0)},
 \qquad H_0=(B+e_0)/A .
$$
For any fixed real centre $c_*$ the site test is
$$
 \frac{n r(g)+S-\mathcal L_J-F(e_0)}{T}
 +\lambda[p(g-c_*)+s(c_*-H_0)]+K((p-s)^2-V)>0 .
$$
Indeed $\sum p_a=A$ makes the sum inside the square brackets
at most $e-e_0$. If the variance is at most $V$, averaging the test
proves the strict stopped inequality. In the other case use the
weighted full comparison. The [Lean lemma](../../../ArkLib/Research/ProximityGap/Frontier/BandedQuotient.lean)
`BandedQuotient.band_cut` combines the shift, finite vertex tests,
endpoint bounds and telescoping for supplied ranks and dimension
bounds. The polynomial inputs and the numerical tests here are separate.

For this calculation use $e_0=0,e_1=E$. The full comparisons use
lower grade $3d$ at large excess and high variance, and one more
than the last grade endpoint at higher grade. Use Linear except
that the final row uses $(383068,276838,516012,38102,1808343)$
under the Adaptive charge. Grade intervals start at $3d$, with
successive inclusive upper endpoints as shown. Values of $E,K$ are
in millions.

| $(d,w,q)$ | Endpoints | $J$ | $E$ | Extra slope | $V$ | $K$ | $c_*$ |
|---|---|---:|---:|---:|---:|---:|---:|
| $(24,6,1)$ | 82 | 153600 | 500 | $5/4$ | $1/5000$ | 126 | $H$ |
| $(21,7,1)$ | 73 | 153600 | 500 | $5/4$ | $1/5000$ | 126 | $H$ |
| $(17,8,1)$ | 58 | 204800 | 300 | $5/6$ | $1/10000$ | 50 | $H$ |
| $(12,9,1)$ | 44 | 179200 | 150 | $5/8$ | $1/20000$ | 85 | $H$ |
| $(11,9,1)$ | 38, 42, 46 | 179200 | 675 | $8/5$ | $17/100000$ | 50 | 9 |
| $(15,8,2)$ | 52 | 14500 | 317 | $15/16$ | $1/12500$ | 46 | 11 |

All rows except degree eleven cover degrees at least the displayed
degree, since a larger degree forces $e\ge D>E$. Apply the degree
twelve row **before** the exact degree eleven row. Only then may the
latter take $E>D$. The normalized margin floors are as follows.

| $d$ | Large excess | Higher grade | Weighted | Stopped |
|---:|---:|---:|---:|---:|
| 24 | 47865 | 64616 | 46572 | 254474 |
| 21 | 38956 | 47294 | 41897 | 51014 |
| 17 | 2952 | 1620 | 6587 | 6980 |
| 12 | 5498 | 14746 | 8203 | 42614 |
| 11 | 1762 | 7538 | 597 | 1077, 6435, 14359 |
| 15 | 1700 | 205 | 672 | 1829 |

## Weight nine and degree ten

Apply the [graded isolated charge](graded-cells.md) if the degree-ten
part has maximum weight below eight. Otherwise $36\le\mu\le48$.
Use Linear with $e=\Delta+9-10D$. At $e\ge1180000000$ use lower
grade 36 and extra slope $5/2$, giving margin 870. Below that take
$\ell=2560$ and [leading coefficient marks](height-half.md#leading-coefficient-height)
with $j=0$. The sum of marks is at most $2e$ and each is at most
12. Use the rank secant $\rho$ to order $m+12\ell$. For $F\le e<E$
use early grade 48, early slope $10+\lceil E/D\rceil$, late grade
36 and late slope $10+\sigma$, $D\sigma\le F+\gamma$.
Put $R(e)=10D-9+\gamma-7A+e$. Since $R(0)>\gamma$ and the
guaranteed early count $T_-\le2\ell\rho$,
$(R(e)-\gamma)T_- -2\ell\rho e$ is nonincreasing.
Use $E$ both here and in the late cutoff $mA+\ell R(E)$.
The two rows $(F,E,\sigma)$ and their floors are
$(0,850000000,1/3)$ giving 11666 and
$(850000000,1180000000,19/10)$ giving 5459.

## Other comparisons and total population

* At weight at least twelve use Light as before, raising only
  $c$ to 150 for $(4,12,1)$. Keep the Light allowance-four test.
  Middle uses $\eta_F=132711315$ at weight eight, gap 18000000
  in the [derivative alternatives](shared-contact.md) at weights
  nine through eleven and the degree-forty test. The minimum
  margins are 13751 for the weight-twelve tests and 4212 for Middle.
* Use Linear at $(29,4,1)$ and $(27,5,1)$. At weights ten and eleven
  with last degree one, use $(6,10,1)$ through all larger degrees.
  For $d=4,5$ use extra height $(6-d)D-11$ and lower grade
  $\max(15,3d)$. Weight ten requires at least three positive factors.
  Below the extra height, the [top coefficient bound](height-half.md#leading-coefficient-height)
  with $j\le d-3$ gives
  $\sum_{a\in I}g_a\le2D(d-3)+2e\le dD-11+e\le\Delta$
  since $A\le2D$. Light applies. These Linear tests have minimum
  margin 23768.
* At $(16,8,1)$ use the [repeated cubic proof](repeated-cubic-half.md).
  At $(w,q)=(8,2)$ keep the frequency, split and irreducible cases of
  [the stopped estimate](stopped-half.md#remaining-comparisons)
  below degree fifteen. The two covariance comparisons on the
  original Adaptive support give 1397 and 11497.
* After every proper cut delete the factors missed and restart.
  All alternatives for a reducible product apply to its entire
  regular population. Keep the [same mixed charges](stronger-linear-half.md#population-and-verification)
  and residual caps $(2987,1546)$ in the retained $(10,9)$ case.

The 4772 original and 3968 residual cofactor checks give these ceilings.

| Terminal case | Ceiling |
|---|---:|
| Empty, through weight four or split quadratic | 34786510564191436131173488993366787908 |
| Weights five through seven | 152081780460181614039356117513879615716 |
| Other weight at least eight | 151054220851706811894013216736640361151 |
| Retained $(10,9)$ | 153456710143866994532344730506242464893 |

The largest leaves $638477478091661896477424020659059592$ below the
minimum budget. Run all cases with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/banded_half.py
