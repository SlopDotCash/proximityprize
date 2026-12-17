# A coefficient budget for contact at every site

For length `n=2^30`, dimension `k=2^29` and **722,280,265 joint hits**,
the list has at most `floor(p/2^128)` messages. Hence **351,461,559 errors
are safe**, and the first LIST failure requires at least **351,461,560**
errors. This adds 2,735 safe errors to the
[joint boundary bound](joint-boundary-list.md).

Use any prime at least the BLS12-381 scalar prime, any injective evaluation
grid over that field, an arbitrary received word and any positive finite
interleaving width. Keep the packing, primitive irreducible regular factor,
independent Taylor tails, characteristic guards and population reserve
of [residual synthesis](residual-synthesis.md). An overflowing list gives
at least `R=146759943553630590310599705471681762236` regular trajectories
at a single factor. They retain all available hits, so one can use the
722-million extraction and the higher marking in later comparisons.
The geometry is a written argument. The new Lean lemmas concern the
coefficient estimate and its sum. There is no new operational Lean
LIST or MCA theorem here.

## A common coefficient

Write $D=k-1$. Let $H(X,Y_0,\ldots,Y_s)$ have jet degree $d$,
derivative weight $w$ and weighted degree $\Delta=dD-w+e$, with
weights $1,D,D-1,\ldots,D-s$ and $e\ge0$. For a monomial let $t$ be
its total jet degree and $x$ the sum of its exponents in positive
slots. Select **one monomial** maximizing $\alpha t+\beta x$ with
$\alpha,\beta>0$. Let $C(X)\ne0$ be its scalar coefficient and set
$r=t-x$. At every site write $c_a=\operatorname{ord}_a C$. If its
derivative weight is $u$, then
$$
 \sum_a c_a\le\deg C\le(d-t)D-w+u+e\le(d-t)D+e.               \tag{1}
$$
We count roots with multiplicity on the whole grid, as in the
[occupied-site argument](occupied-sites.md). No choice of the coefficient
depends on the marked hits.

Use the [forward chart](occupied-sites.md#the-common-allowance) at
$(a,y_a)$ and let $g_a$ denote the order of $H$ there. We claim
$$
                 g_a\le r+(s+1)c_a.                            \tag{2}
$$
Translate $X=a+T$, $Y_0=y_a+V$ and keep the degree-$t$ homogeneous
part in $(V,Y_1,\ldots,Y_s)$. The chart preserves these homogeneous
degrees separately. Terms contributing to this part originally had
degree at least $t$, hence positive length at most $x$. Length $x$
is possible only at original degree exactly $t$. Thus the part is
$V^r F(T,V,Y_1,\ldots,Y_s)$, and $F(T,0,Y_1,\ldots,Y_s)$ contains
the selected coefficient $C(a+T)$ unchanged. Its $T$-order is at most
$c_a$ even if other coefficients have smaller orders.

In the forward chart $V=TU_0$ and $Y_i=U_{i-1}+TU_i$ for $i>0$.
Use $Z_i=Y_i$ for $1\le i\le s$ and $W=(-1)^sU_s$.
This is an invertible triangular change over the polynomial ring in $T$,
so it preserves divisibility by every power of $T$. Now
$$
 V=T L+T^{s+1}W,\qquad L=Z_1-TZ_2+\cdots+(-T)^{s-1} Z_s.
$$
The displayed factor $V^r$ has order exactly $r$.
If $g_a>r+(s+1)c_a$, every $W^j$ coefficient of $F$ after substitution
has order greater than $(s+1)c_a$. Set $W=-T^{-s}L$ to recover the
constant term of the original $F$ in $V$. For $j\le c_a$ the loss
$sj$ leaves order greater than $c_a$. For $j>c_a$ the coefficient
was independently divisible by $T^{(s+1)j}$, so the remaining order
is at least $j>c_a$. This contradicts the unchanged coefficient.

[ContactCoefficient.lean](../../../ArkLib/Research/ProximityGap/Frontier/ContactCoefficient.lean)
proves the divisibility argument in `translated` and `contact`, and
the finite sum estimate in `price`. Passing to the homogeneous piece
and identifying the coefficient of the original equation are written
steps.

## Pricing a zero with multiplicity

Keep the [signed quotient notation](joint-boundary-list.md#the-boundary-split-uses-the-same-actual-grade-twice)
$C_g,L,\sigma=Y-\rho z$. Here $C_g$ is the rank debit, distinct from
the polynomial $C(X)$. Failure of the strict comparison implies
$L+\sigma e\le\sum_a C_{g_a}$. For $s=4$ put
$$
 v_g=\max(0,\lceil(g-r)/5\rceil),\qquad
 M_p=\max_{0\le g\le d+w}(C_g-pv_g).
$$
For $0\le p\le\sigma$, (1) and (2) imply
$$
 \sum_a C_{g_a}\le nM_p+p((d-t)D+e).
$$
Consequently $L-nM_p-p(d-t)D>0$ suffices for **all** $e\ge0$.
The remaining excess coefficient is $\sigma-p$. Its sign is essential.
The marking slope stays $(b-\rho)z>0$. The probe checks the endpoints
$0,\sigma$ and every admissible pair slope of $(v_g,C_g)$ with
distinct abscissas. On each interval the debit bound is affine.
After clearing denominators the finite sum lemma applies, extending
the cost by the intercept beyond the checked contact range if needed.

For each actual grade take the largest crossing over possible maximizing
pairs $(t,x)$. Alternatively one can use the entire
[marked comparison](joint-boundary-list.md#degree-23-and-the-moment-schedule).
Choose a marked set maximizing total contact. The price $\lambda$ on
the marked debit alone may be negative. The price applied to the marked
budget is $\rho z+\lambda$, checked to lie in $[0,Y]$. This is the
joint argument in the linked proof.

Take the smaller of the two crossings. Both methods use the original
support once. They do not charge the same excess twice. Integer ties can
select different marked prices on the upper hull and in the all-pairs
search, so the verifier compares their integer crossings.

## The two-order example

At $(q,w,d,\nu)=(2,11,25,32)$ with $\nu=\max(t+x)$ consider the
[relaxed Hankel histogram](log-derivative-hankel.md#exact-contact-and-charge-comparison).
There are $m=116439265$ or $111098143$ sites of order 18 respectively.
All other sites have order 19. The first column below exhausts the
possibilities because $x\le11$ and $t\le25$.

| $(t,x)$ | $r$ | Required $\sum c_a$ at least | Budget at $e=0$ | Coefficient crossing |
|---|---:|---:|---:|---:|
| (21,11) | 10 | $2n$ | $4D$ | 722297609 |
| (22,10) | 12 | $2n$ | $3D$ | 722265346 |
| (23,9) | 14 | $n$ | $2D$ | 722297609 |
| (24,8) | 16 | $n$ | $D$ | 722265346 |
| (25,7) | 18 | $n-m$ | 0 | 722287506 |

Since $2D=n-2$, every row is impossible at zero excess. This closes the
specific realizability question for that relaxed example. The first and
third rows lose this obstruction at $e=4$ and $e=2$ respectively. On
the old support the uniform crossing therefore remains 722,296,513
using the marked comparison. No improved bound on a log-derivative
denominator follows for arbitrary trajectories.

## The degree-25 and degree-26 census

For weight eleven and $d=25$, use exactly the
[weighted supports](degree25-weighted.md) at each grade
$\mu=\max(3t+2x)$ from 75 to 97 and both last degrees.
For each last degree there are 52 possible pairs across 22 realizable
grades. Grade 96 has no maximizer because $t=25$ gives odd grade and
$t\le24$ gives at most 94. The replay retains its marked check as well.
At grade 88 the pairs are $(22,11),(24,8)$, with $r=11,16$.
Taking $p=\sigma$ works at both pairs.

| Last degree | Old grade 88 | New grade 88 | Limiting grade | Crossing |
|---:|---:|---:|---:|---:|
| 1 | 722280638 | 722227004 | 87 | 722279131 |
| 2 | 722281590 | 722228147 | 87 | 722280265 |

At grade 87 the potential maximizer $(25,6)$ has $r=19$. Contact 19
can then cost zero valuation. The marked price is still needed. Its
crossing for last degree two fixes the displayed target. The chosen
price is 315460929861423758641021, supported at orders 18 and 19.
Its surplus at 722280265 is 10145422081005404938723820489 with marking
slope 13075036639086165686097978438 and remaining excess coefficient
1088303046005671573547063. Failure of
that particular certificate one hit earlier gives no list construction.

For $d=26$ use all 24 [affine supports](affine-degree-schedule.md)
with $\nu=\max(t+x)$ from 26 to 37. There are 78 possible pairs per
last degree. The marked comparison at $\nu=33$ is limiting in both
cases, with crossings 722265293 and 722265231 respectively. This
replaces the unpriced 722282662 crossing. A single proper section
costs at most 1535722101943589745504963184677355520 for degree 25
and 1630667688816609175110538803047301120 for degree 26.

## Repairing the other boundary cases

Use the [initial six comparisons](initial-degree-bridge.md) at the new
marking, changing only the first excluded degree at weight eleven to 32.
In increasing weight order the strict margins are 2538255, 489391,
2423668, 2542842, 1677380 and 908167. Keep the larger original scope
when charging the weight-eleven source. The two degree-31 cases now
use the same ungraded affine support as the other 14 boundary cases,
with centre 23 and $\rho=\lfloor98Y/(100z)\rfloor$. They pass by
299267 and 300740 marking units.

At weight twelve and degrees 25, 26, 27 respectively, begin the primary
cut at grades 96, 94, 88. The margins are 514053, 216396, 34484.
Retain the original moment ranges below grades 95, 93, 88. The maximum
numbers of sections become 3, 2, 2 over 1716, 1945, 1569 patterns.
The four squarefree signed comparisons at degree 25 have minimum
normalized margin 84230. For the two intervening grades use
$(W,V,c,b,H)=(577460,980545,118635,907750,3420000)$,
$3t+2x\le H$, and $\rho=\lfloor99Y/(100z)\rfloor$ with the actual
degree, weight, last degree and grade subtracted in the multiplier.
The coefficient crossings in last-degree order are 722165350 and
722169303 for $(d,\mu)=(25,95)$, and 722172132 and 722175355 for
$(26,93)$. These alternatives are included in the maximum charge.

For the weight-eight degree-22 thirteen-root case, the
[graded cutoff sources](joint-boundary-list.md#the-boundary-split-uses-the-same-actual-grade-twice)
themselves now exclude all excesses. At grade $\max(2t+x)=50$
choose the forced monomial $(21,8)$ from the selected coefficient.
Using only $(22,6)$ would give 722337854 and would fail. Grades 51 and
52 force $(22,7)$ and $(22,8)$. The successful crossings are
722168337, 721772845 and 722054094 respectively. Other coefficient
cases still use the ungraded height cutoff 528463810.

For the [low-weight moment comparisons](fibre-low-weight.md), multiply
all five entries of the weight-eight Newton source by four and all five
entries of the refined [joint boundary moment source](joint-boundary-list.md)
by three. Recompute both dimensions, all local ranks, the curvature
constants and all section charges at the new supports. Degrees 21 and
22 use 8 and 29 weight-eight sections. The 1208 other moment patterns
give 567386 ordinary states. Four require the refined source.

| Degree | Positive length | Multiplicities | Fibre states | Sections |
|---:|---:|---|---:|---:|
| 22 | 8 | $1^8 2^3$ | 3581 | 6 |
| 23 | 6 | $1^{11} 2^3$ | 7849 | 96 |
| 24 | 4 | $4^5$ | 43 | 11 |
| 25 | 6 | $1^{19}$ | 4994 | 11 |

Keep the first three [price vectors](../../../scripts/probes/fourth_order_lists/fibre_moments.py).
For the fourth use $(8335538506,-20166666667,29000000000,27777773,0)$
in the same units. The last price is zero. Each of the 4994 local
quadratics and the height allowance is checked afresh. The largest
summed total degree $96\cdot3\cdot515244$ is below $k-2600$.
All 482 signed comparisons pass. The [early weight-eleven argument](graded-eleven.md)
at degrees 22 through 24 passes with section counts 2, 2 and 3.

## Assembly and reproduction

| Argument | Triples |
|---|---:|
| Six primary cuts | 170 |
| Ungraded affine boundary | 16 |
| Upper weights at degree 22 | 8 |
| Weight twelve at degrees 25–27 | 6 |
| Low-weight terminal cases | 48 |
| Early weight eleven | 6 |
| Repriced degrees 25 and 26 | 4 |
| [Degrees 27 and 28](affine-degree-schedule.md) at 722217895 and 722196638 | 4 |
| [Weight twelve at degrees 22–24](twelve-weight-specific.md) at 722000000 | 6 |

The last two lines use published lower-marking comparisons. The probe
recomputes their charges and takes their thresholds as written inputs.
The disjoint union is checked against two terminal inventories of 268
triples. The largest charge is 135716351763242027709850028243660800000.
The largest charge on the 68 remaining triples after the initial cuts
is 127110128484454237290527377266578964530. Both are strictly below
$R$, contradicting the required population.

Run the [probe](../../../scripts/probes/probe_coefficient_list.py) from
the repository root with assertions enabled. Components run in separate
processes to isolate marking-dependent caches.

```sh
python3 -B -m scripts.probes.probe_coefficient_list --jobs 3 --report /tmp/coefficient-list.json
python3 -B -m scripts.probes.probe_coefficient_list --component controls
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ContactCoefficient.lean
```

The separate controls include 14880 small integer price checks,
48 direct support counts, 144 chart matrices and 112320 marked
inequalities. The numerical census and the written geometric inputs
remain distinct from the kernel-checked local divisibility and finite
sum results.
