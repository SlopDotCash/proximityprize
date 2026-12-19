# Charging covered hits in the second-prime MCA bound

At $n=2^{30}$, $p=n(2^{129}+13)+1$ and tolerance $2^{-128}$, the
following **written** bounds hold on every injective grid for every
positive finite interleaving width. The label budget is
$\lfloor p/2^{128}\rfloor=2n=2,147,483,648$.

| Rate | Safe errors | First failure at least | Gain in safe errors | Largest bill | Spare labels |
|---|---:|---:|---:|---:|---:|
| $1/2$ | 314,070,000 | 314,070,001 | 40,000 | 2,147,480,933 | 2,715 |
| $1/4$ | 536,080,000 | 536,080,001 | 50,000 | 2,147,483,288 | 360 |

The baselines are the [half-rate negative curve](mca-nef-alternative.md)
and [quarter-rate integer occupancy](integer-head-occupancy.md)
bounds. The calculation keeps the ordinary single scalar, without
out-of-domain replies. The [integer verifier](../../../scripts/probes/probe_mca_covered_hits.py)
checks the finite allocation. Lean checks the [new incidence and
pricing lemmas](../../../ArkLib/Research/ProximityGap/Frontier/McaCoveredHits.lean)
and the [common subset selection](../../../ArkLib/Research/ProximityGap/Frontier/McaFractionalMiss.lean).
The surface estimates and their complete assembly remain outside Lean.
The exact first failures remain open.

[Huang and Zhang's joint incidence bound](https://opencryptology.org/2026/3123.pdf)
and the affine graphs in [BEEP](https://opencryptology.org/2026/2930.pdf#page=15)
suggested keeping the incidence of a selected section with all heads
at once. The estimates below use polynomial roots on a fixed grid.
We do not use a random encoder or the sampled protocol's probability bound.

## Heads and the common direction

Fix a row with $e$ errors, $t=n-e$, $d=nR-1$. Use the
[nonjoint witness selection and width reduction](mca-tangent-rank.md#1-heads-and-the-two-ordinary-equations).
For each bad scalar $z$, retain its projected section $P_z$ and
choose $t$ hits $T_z$. An affine head $Y=A+ZB$ of degrees at most
$d$ is rich if it contains more than $K$ sections. Remove sections
on rich heads. An unremoved section matches each corresponding
$A+zB$ on at most $d$ sites by the root bound.

Let $j$ be the number of rich heads. Use $C=t-1$ in the full case
where $j\ge3$ and all cores have at least $t-1$ sites. Otherwise
put $C=t-1-\lfloor e/K\rfloor$. Each core, cropped to $C$, consists
of sites where the received pair equals that head. This is valid
by the [fresh-hit count](mca-moving-center.md#rich-heads-and-a-loss-for-deficient-cores).
Here $K$ can be below a plane cap. Cauchy on the $jC$ marks, with
at most $d$ pair intersections, gives directly

$$
 (jC)^2\le n(jC+j(j-1)d),\qquad
 j\le\left\lfloor\frac{n(C-d)}{C^2-nd}\right\rfloor .
$$

Both rows satisfy $C^2>nd$ and $3C>n+2d$. The latter forces each
triple collinear by the determinant argument. Already two distinct
heads define the line. Let $(a_0,b_0)$ be its coprime polynomial
direction of height $h_0$. A site is covered whenever the received
pair lies on this line specialized using the primitive direction,
including sites without a mark. Write $o$ for the uncovered count.
Every pair of cropped cores meets on at most $d-h_0$ sites. Thus
for $1\le i<j$,

$$
 2ijC-j(j-1)(d-h_0)\le i(i+1)(n-o).
 \tag{1}
$$

We partition by $L\le o\le O$ and $l\le h_0\le H$.
Use (1) both ways to discard empty rectangles. With $j<2$ the
ordinary board and determinant need no such information. Charge
the rich labels by $J=\min(j(e+1),n+(j-1)O)$, subtracting
$\lfloor O/2\rfloor$ **inside the second argument** in the
ordinary case with $j\ge3$, as in the fresh-hit proof.

## The polar term can be partly paid already

At each site let $w$ be its number of marks among $r$ chosen heads.
For integers $0\le u<v$ put

$$
 M=(v-u)(u+v+1),\quad R_r=2(v-u)r,\quad
 A_r=r(r-1)(d-l)-2vrC+v(v+1)n.
$$

For $0\le y\le1$ the expression

$$
 (w-v)(w-v-1)+(v-u)(2w-u-v-1)y
 \tag{2}
$$

is a convex combination of the consecutive products at $v$ and
$u$. It is nonnegative for integral $w$.

Sum (2) over covered sites with $r=j$ and $y$ the selected-hit
indicator for any remaining section. Then $\sum wy\le jd$ and

$$
 M|T_z\cap\text{covered}|\le A_j-v(v+1)L+R_jd .
 \tag{3}
$$

Take the least rounded upper bound $B_*$ tested, including the
trivial bound $t$. A retained tangent has coordinates
$(P_z-zV_z,V_z)$ in the chart of the
[graph price](mca-uncovered.md#2-one-effective-divisor-for-three-costs).
If it lies on the head line over the function field, at a regular
hit with correct velocity these coordinates specialize to the
received pair. The direction never vanishes in both coordinates,
so this site is covered. Every other selected hit outside coverage
is a loss. Hence **every on-line tangent** pays at least $t-B_*$
in the graph account $c_z+\ell_z$.

For an off-line tangent the old transverse determinant charges at
least $g+m_z$ where $m_z$ counts misses among $L$ common uncovered
sites. Take $g$ to be the larger of $t-O-d-H$ and

$$
 \max_{1\le i<j}
 \left(t-O-d-\left\lfloor
 \frac{(n-O)i(i+1)-2ijC+j(j-1)d}{j(j-1)}
 \right\rfloor\right).
$$

The former bound uses the actual height interval. The latter uses
(1) at the actual $o$ and monotonicity in $n-o$ because
$i(i+1)\le j(j-1)$. This works also with two heads at half rate.

Apply the [telescoping miss thresholds](mca-center-layers.md#several-thresholds-for-the-same-misses)
to off-line tangents only. If $q$ is the last usable threshold,
$G=\min(d,g+q)$ and $P_b(m)$ bounds the graph cost, the new
numerator for a factor of value degree $b$ and plane degree $m$ is

$$
 P_b(m)+\text{auxiliary charges}
       +2bm\left(G-\min(G,t-B_*)\right).
$$

Divide by $G$. Indeed the on-line population is at most $2bm$
by the polar and already paid the indicated credit. At small value
degrees add the separate $2bm$ exclusions. At larger degrees the
horizontal term $dN_0$ pays them since $G\le d$.

## Stronger clipping on uncovered sites

Follow the [negative-curve calculation](mca-quarter-variance.md#choosing-larger-site-corrections)
with $\lambda_x=\min(f(b-1),(i_x-1)_+)$. Here $i_x$ is the
factor's ordinary site order, and $f$ is stored in thousandths.
A negative curve $E$ has base degree $U>0$, weights
$y_x=E_xE/U\in[0,1]$, mass $s=\sum y_x$ and
$d\le a=\mathcal D E/U<fs$. For every rich head not containing
$E$, its marks have total weight at most $a$.

If at most one head contains $E$, choose $r=j-1$ heads avoiding
it. Sum (2) now on **all** sites. Each uncovered site contributes
at least $u(u+1)$ even at fractional weight. Since $\sum wy\le ra$,

$$
 (M-R_rf)s < A_r-u(u+1)L .
$$

This is impossible when $M>R_rf$ and
$f(A_r-u(u+1)L)\le(M-R_rf)d$. This improves the clipping test.
At the starting $f=0.555$ or $0.330$ in rate order the simpler
$(1-f)d>f(n-C)$ suffices. For at least two containing heads use
the [height test](integer-head-occupancy.md) on each plane interval,

$$
 (m-1)l\ge(b-1)(f(n-L)-d).
$$

It follows by retaining the $(m-b)$ horizontal term and
$\mathcal D E/U\ge d+h_0$ from the resolved projection. The
common point cannot meet an uncovered received line. For $b>96$
use both the original graph price and any justified clipped price.
Use center $0.7b$ at half rate and $0.5b$ at quarter rate in the
squared-deviation bound, with the verified factor-specific lower
bound for $I/W$. The two affine coefficients before integer rounding
are bounded separately at both weight endpoints.

## With zero or one head, a fractional subset suffices

At half rate and $j=0,1$, keep the original graph and try successively
$f=0.575,0.600,0.607$ for $b>250$. If all three divisors are nef,
use the last price with the tangent determinant. If a test fails,
use a negative curve for that test and the graph price of the
last successful test, or the original graph if the first fails.
Every possible first failure is charged. No failed test is presumed
to furnish a nef divisor.

Set $M_0=\sum_x(1-y_x)$. Then $0\le M_0<n-d/f$. Tangents
containing the generic curve point cost at most $2bm$ by the
[linear polar](mca-nef-alternative.md#a-negative-curve).
For every remaining retained tangent the same restriction gives

$$
 c_z+\ell_z\ge \sum_{x\in T_z} y_x-a
 > t-M_0-f(n-M_0)+\mu_z,\qquad
 \mu_z=\sum_{x\notin T_z}(1-y_x).
$$

Cover the real interval of possible $M_0$ by closed bands $[L,O]$
sharing endpoints. Put $g=t-O-\lceil f(n-O)\rceil$. Choose **one**
$L$-subset of sites with the smallest numbers of misses by this
remaining population. Its total misses are at most $\sum_z\mu_z$.
Indeed the fractional selection with weights $1-y_x$ has mass at
least $L$ and entries at most one. Transferring mass to the cheapest
sites and discarding excess proves the inequality. In Lean the
weights are scaled by $U$ before selection. Individual labels need
not see fewer misses after rounding. Summing first supplies exactly
the aggregate inequality needed for the same telescoping thresholds.
There is no on-line credit in this branch.

## Reproducing the integer bill

Use the [strict assignment and cancellation](mca-tangent-rank.md#strict-assignment-and-cancellation)
with $h=\min(j,40)$ cropped cores. Primary and companion orders
have respective per-mark drops one and two. The table records
$K$, the common price per plane degree $\alpha$, both ordinary
orders and both [factor quotient](mca-factor-quotient.md#excluding-large-plane-degrees-and-weights)
orders.

| Rate | Heads | $K$ | $\alpha$ | Ordinary | Quotient |
|---|---|---:|---:|---|---|
| $1/2$ | 0 or 1 | 35,000 | 2,600 | 298, 463 | 475, 1,490 |
| $1/2$ | at least 2 | 35,000 | 2,160 | 318, 545 | 450, 1,209 |
| $1/4$ | any | 11,000 | 2,090 | 235, 360 | 471, 808 |

For $j<3$ use the ordinary conditioned boards. Otherwise use
[center layers](mca-center-layers.md#local-rows-with-a-moving-direction).
The cubic estimate only proposes the plane cap and center multiplicity.
Recompute the columns and every possible local row cost by direct
summation. Interpolate the row majorant at two adjacent occupancies and
$h$, verify every integer occupancy and the sign of the pair coefficient,
and charge at most $\binom h2(d-l)$ pairs. Check both $L,O$ because
the remaining cost is affine in the uncovered count. Increase the plane
cap and repeat the direct test if necessary.

For a factor of value degree $b\ge2$, the larger plane increment
$\beta_b$ for each quotient order is as follows. The smaller is the
order's value cap. Success supplies $\alpha m+\beta_b b$.
In each failure interval of width at most $d$, the two endpoints
bound the plane cap and $I/W$ by the cited concavity argument.
Keep the ratio common to all surviving intervals for this $b$,
capped at $1.415$ and $2.001$ respectively. An interval with plane
cap below $b$ is impossible.

| Rate | $\beta_b$ in increasing order, with inclusive lower cutoffs |
|---|---|
| $1/2$ | 40,000 at 2, 90,000 at 100, 135,000 at 210 |
| $1/4$ | 11,000 at 2, 10,000 at 45, 40,000 at 110, 155,000 at 235 |

Use [mixed slopes](mca-mixed-slopes.md#slope-equations) with
$(l,q,a,y)$ as follows. The verifier checks each row and column sum.

* At half rate use $(11,2,15,430)$ through $b=118$, then
  $(10,2,14,1500)$ with $(17,5,24,110)$. The common factor uses
  $111,110$ for actual slope degrees one and two. Through $b=15$
  use the [small-degree price](mca-nef-alternative.md#small-value-degrees).
* At quarter rate use $(7,2,14,208)$ alone through $b=96$, then
  with $(10,4,20,63)$. Use $64,63$ in the common-factor calculation
  and the [earlier small-degree rule](mca-center-layers.md#the-small-value-degrees)
  through $b=14$.

At half rate use terminal determinant degrees 24 and 1 for $j=0,1$.
At quarter rate use 20 for $j=2$ and 26 for $j=0,1$ and the
$j=3,b\le35$ branch. In the other cases use the transverse estimates.
For each extra drop-one board, $W$ above its weight cap forces a proper
resultant. Partition by these cutoffs. On the finer comparisons also
intersect the current weight and plane caps with the **same** surviving
quotient interval. Maximize the minimum of applicable affine charges at
integer endpoints and the two integers surrounding each crossing, for
each actual slope degree separately. When a wider rectangle passes, no
refinement is required. Every subdivision covers both children and the
verifier stops with an error if an occupied cell cannot be certified.

For $b=1$ the inherited bound $\max(25m,K)$ is at most
$\alpha m+\max(0,K-\alpha)$ since $m\ge1$. Denote all fees above
$\alpha m$ by $f_b$. With primary caps $(s,v)$, companion $(S,B)$,
enlarge $s$ to $S$ when needed. Use $D_0=0$ and
$D_i=\max_{1\le b\le i}(D_{i-b}+f_b)$. The
[allocation argument](mca-factor-quotient.md#the-finite-allocation)
gives $J+\alpha S+\max_{0\le i\le v}((s-S)(B-i)+D_i)$ since
$\alpha\ge B+v$.

| Rate | Branch | Head counts | Initial site bands | Largest bill |
|---|---|---:|---:|---:|
| $1/2$ | full | 371 | 772 | 2,147,477,790 |
| $1/2$ | ordinary, $j\ge2$ | 379 | 809 | 2,147,480,933 |
| $1/2$ | ordinary, $j=0,1$ | 2 | 2 | 2,142,041,315 |
| $1/4$ | full | 337 | 1,235 | 2,147,483,288 |
| $1/4$ | ordinary | 362 | 1,260 | 2,147,470,524 |

For example the quarter-rate maximum occurs at 13 full heads,
$71,158,172\le o\le71,320,671$ and $656,250\le h_0\le699,999$.
There are at least 34,582,500 losses per on-line tangent. Deleting
that credit raises the same bill to 2,152,041,997. In an eleven-head
case deleting just the uncovered-site improvement to (2) changes
2,147,453,555 to 2,151,166,034. At four full heads at half rate
the two deletions separately raise 2,147,477,790 to 2,162,201,397
and 2,190,261,840. These are failed comparisons, not counterexamples
to safety.

Run the following from the repository root. The optional
`--local-only` runs the tight cases and controls without exhaustive coverage.

```sh
python3 -B scripts/probes/probe_mca_covered_hits.py --rate 2 --workers 7
python3 -B scripts/probes/probe_mca_covered_hits.py --rate 4 --workers 7
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaCoveredHits.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaFractionalMiss.lean
```
