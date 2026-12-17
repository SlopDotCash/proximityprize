# Restoring fewer powers at singular intersections

This extends the [full Taylor order proof](mca-full-variations.md).
For length $n=2^{30}$, dimension $k=2^{29}$, prime field of size at
least the BLS12-381 scalar prime, every injective grid and every
positive width, the written bound at tolerance $2^{-128}$ is now

    safety through 344,856,824 errors
    first failure at least 344,856,825.

This adds 75,000 safe errors. The calculation uses $A=728885000$
marked agreements, $D=k-1$ and $\gamma=A-D=192014089$.

## Why the second order matters

At a point where f has order six, the old restoration proof tried to
make the auxiliary carry the entire multiplicity. But the intersection
itself already sees six orders from f. If the order of f jumps only
at special points, those points can instead be cut out by a partial
of f. This suggests controlling the **product** of the two orders
and charging separately for jumps. It allows some divisions without
lowering the weight limit, and some discarded powers can stay out
of the final section. Both effects matter when f has large degree.

### The division estimate

Use the chart, grades, assignment, scalar projection and full nonjoint
supports of §§1–3 of the full Taylor proof. As there, F is a squarefree
product of pending third-order factors with lower corner $(h,d,e)$ for
height, degree and index. Let $g=\max(d,2\lceil e/3\rceil)$.
Use auxiliary caps $(a,V,W,L,F_0)$ on $(c+t,t,I,\ell,t+x)$, with
$V=\lfloor(mA-1)/D\rfloor$. One family also caps $j+2\ell$.

Choose a delay S and target order $b>S$. For $i>S$ let $N_i$ be
the ordinary population at

    a−ih, floor((mA−1−idD−(i−S−1)γ)/D), W−ie, L−i, F₀−ig.

A negative cap gives zero. The fifth linear grade $j+2\ell$ may be
ignored in these upper bounds on cost. Keep that constraint, when
present, in the initial counts. With population N, first moment J
and local rank bound R, require

    m A N − D J − n R > γ ((b−1) N + Σ_{i>S} N_i).              (1)

Impose the initial weight cutoff $mA-(b-1)\gamma$ on the system
of polynomials with chart contact m everywhere. This costs at most
$(b-1)\gamma N$ dimensions. While all members are divisible by F,
divide and retain the resulting space. Divisions are integral and
injective after choosing primitive representatives. For the first
S divisions keep the original cutoff unchanged. For every subsequent
division i reduce it by γ. Before this reduction the quotient fits
the displayed caps by additivity, even ignoring the initial tightening.
The cost is at most $\gamma N_i$. Thus (1) leaves positive dimension.
The third exponent decreases, so we stop at some $Q=F^iG$ with
$F\nmid G$. Put $t=\min(i,S)$ and $q=i-t$. The original Q has weight
below $mA-(b-1+q)\gamma$, so its full Taylor order on each marked
witness is at least $b+q$.

For $S=0$ use [full restoration](mca-full-variations.md) on F and
remove a missed constituent. For $S>0$ use a singleton $F=f$.
In the following formulas j is a number of powers to restore and
t counts delayed divisions. Put

    j = ceil(t²/b),     λ = t−j,     M = b−t,
    U* = (∂₃ f)^(q+j) G.

Here $0\le j\le t$. Since f has third degree positive and below p,
the section is proper on f. Every linear maximum for the section
is at most the initial cap minus λ times that maximum for f.

### Product of orders

Restore q powers first. At an assigned witness let $r\ge1$ be the
full order of f and c the order of $(\partial_3 f)^qG$. By the
one-order loss for a partial, $b\le tr+c$. Thus

    r ord(U*) ≥ r(c+j(r−1)) ≥ b−t.                                (2)

Indeed when $tr\le b$, the difference after replacing c by $b-tr$
is $(r-1)(b-t(r+1)+rj)$. Multiplying its second factor by b gives
$(b-t)(b-tr)+r(bj-t^2)\ge0$. When $tr\ge b$ we have $rj\ge t$,
hence $rj(r-1)\ge t(r-1)\ge b-t$. This proves (2) without an upper
bound on r. In particular the section vanishes on every assigned
witness. [Lean proves this implication at a marked polynomial
message](../../../ArkLib/Research/ProximityGap/Frontier/McaPartialRestoration.lean)
in `at_message`, including the free chart, weight calculation and
derivative replacement.

To spend (2), consider each reduced threefold C of the proper pair.
Let $r_0,u_0$ be the least orders of generically nonzero partials
of f and $U_*$ on C in all five variables. If $r_0u_0<M$, one of
the two orders must increase at every selected point on C. Choose
one generically nonzero partial of each minimal order. Their two zero
sets cover the selected points there. Charge both as proper cuts to
surfaces, in full.

Otherwise the generic length is at least $r_0u_0$. Localize at three
independent coordinates on C. The remaining plane point has residue
degree at most $5088\cdot1280000<p$ by affine Bézout. Split the
separable residue field as in [the previous argument](mca-full-variations.md)
§4. In local parameters the two equations belong to powers $r_0,u_0$
of the maximal ideal by Taylor expansion. Modulo power $r_0+u_0$
there are $(r_0+u_0)(r_0+u_0+1)/2$ monomials. Multiples of the two
equations span at most $u_0(u_0+1)/2$ and $r_0(r_0+1)/2$ dimensions.
At least $r_0u_0$ survive. Apply this discount on the initial pair
before adding graph variables or choosing further componentwise cuts.
The fixed-scalar rank and persistence arguments still use f.

## Parameters and exhaustive cases

### Primary

Use the [mixed local lifts](mca-derivative-products.md) §1 with
order 116 and bounds

    (c+t, t, I, t+x, j+2ℓ, 2j+3ℓ) ≤ P = (5088,157,67,198,37,61),
    ℓ ≤ 18,    j+ℓ ≤ 30,    x ≤ 2 floor((198−t)/2).

The population, moment and local rank bound give

    (N,J,R) = (5904837450,546112619096,191913814944),
    116 A N − D J − n R = 34558782465688.

The factors chosen by strict contact on the primary, with repeated
copies discarded after assignment, fit P together. At most one
third-order factor has index at least 34. There are at most 18
third-order factors in all.

### Small and intermediate indices

Take $m=4000$, $V=5430$, $L=600$, $F_0=6840$, $S=0$. Use the
ordinary chart ranks with the fourth grade. The table gives the
auxiliary height a, index cap W, lower corner for division, order b
from (1) and the embedding for the missed constituent.

| Rule | a | W | Lower corner | b | Embedding |
|---|---:|---:|---|---:|---|
| Height | 80000 | 2280 | 1000,1,3 | 12 | 5088,157,9 |
| Degree | 600000 | 2400 | 1,28,3 | 6 | 999,157,9 |
| Index | 600000 | 2280 | 3,3,9 | 5 | 999,27,9 |
| Both | 1280000 | 2280 | 3,12,7 | 1 | 999,27,8 |
| 10–15 | 600000 | 2280 | 4,4,10 | 12 | 5088,157,15 |
| 16–25 | 600000 | 2280 | 6,6,16 | 34 | 5088,157,25 |
| 26–33 | 400000 | 2280 | 9,9,26 | 46 | 5088,157,33 |

Treat every index at least ten individually, using the enlarged graph
and the large-index rules below as needed. Then apply the first
applicable rule among the top four to the pending product, removing
one missed factor each time. Test height at least 1000, degree at
least 28, index at least nine, then both index at least seven and
degree at least 12. These use the ordinary graph. The earlier tests
give the stated embedding caps. At termination the product fits
$(999,27,8)$ and has degree at most eleven if its index is seven
or eight. Freeze the vanishing separant assignments as in §5 of
the full Taylor proof. At most two regular factors remain.

### At most one index from 34 through 67

Use $m=8000$ and $(a,V,W,L,F_0)=(336000,10861,4560,1240,13680)$.
Impose $j+2\ell\le2480$ in the initial auxiliary. The mixed rank
formula has just this one extra cut beyond the fourth grade. In the
notation of [the mixed graph](mca-mixed-graph.md) §1, its inner
minimum Y becomes $\min(2a',a'+f,j+a')$ where
$a'=2480-j-2\ell$ and $f=1240-\ell$. The maximum shift in x uses
$13680-t-x$ without parity rounding. This gives

    N = 7370355279327174125
    J = 47124144545030459497220
    R = 16301560981070814711118.

For an interval $[l,r]$ set $d_0=\lceil l/3\rceil$. Up to 59 take
corner $(d_0,d_0,l)$, embedding $(5088,157,r)$ and no delay. At
60 and above use the following partition.

| Case | Condition | Lower corner | Embedding | S |
|---|---|---|---|---:|
| Short | Height at most 3299 | $d_0,d_0,l$ | $3299,157,r,198,37,61$ | 0 |
| Low degree | Height at least 3300, degree at most 109 | $3300,d_0,l$ | $5088,130,r,109+r,37,61$ | 0 |
| Remaining | Height at least 3300, degree at least 110 | $3300,110,l$ | $5088,157,r,198,37,61$ | 20 |

In the low-degree case $x\le I$ gives $t+x\le109+r$. Enlarging
the degree cap to 130 keeps the graph bodies within the volume
formula's domain. Equation (1) gives the following orders.

| Index | Unsplit | Short | Low degree | Remaining |
|---|---:|---:|---:|---:|
| 34–45 | 89 | | | |
| 46–52 | 98 | | | |
| 53–56 | 101 | | | |
| 57–59 | 103 | | | |
| 60–62 | | 104 | 107 | 121 |
| 63–64 | | 105 | 108 | 121 |
| 65–67 | | 106 | 108 | 121 |

### Degree charges

Use the unit prices from [full Taylor order](mca-full-variations.md)
§4 with the new A, b in place of μ, and the indicated embeddings.
Here are all changes for a delayed row.

* For the open part of the enlarged graph replace b in the denominator
  by $M=b-t$. Run every $t=0,\ldots,20$. In the auxiliary slot
  start from
  $U=(336000,10861,4560,13680,2480,4560)$ and subtract
  $\lambda(3300,110,60,110,2,3)$. Each deduction follows from the
  lower corner and the occurrence of the last jet. If the third
  coordinate is w, replace the fifth by
  $a'=\min(2480-2\lambda,\lceil2w/3\rceil)$ and the third and sixth
  by $\max(w,\lceil3a'/2\rceil)$. This is valid since
  $3(j+2\ell)\le2(2j+3\ell)\le2I$. The verifier checks the closed
  chamber inequalities. Apply the interior approximation of §4 at
  equality. Only the direction of the primary factor is arbitrary.
* Retain the original auxiliary triple u for all exceptional terms.
  With v the actual triple of f and E the embedding triple with two
  added to its index, pay
  $2C_2([v,u,E,E,E]+[v,u,u,E,E])$.
  The second product pays for both possible jumps. A partial of f
  also fits u. This overestimates its charge and avoids a discount
  on the exceptional surfaces.

For $b=121,t=20$ we restore four powers, saving sixteen copies
of the lower vector. Three powers would fail to imply (2) at
$r=6,c=1$, where $tr+c=121$ but $r(c+3(r-1))=96<101$.

## Regular terminal factors

Use the same signed comparisons, two height endpoints, packet costs
and fees as in [the full Taylor proof](mca-full-variations.md) §5.
The fourth grade, when present, is subtracted at its actual maximum.
For the Newton rows keep the same intercept convention including
the exception at $(w,d,\lambda)=(3,11,4)$. For the direct rows use
the previous slope θ and intercept with these changes, in order.

1. At row 6 subtract nine from the slope computed at height 999.
   At row 9 subtract one.
2. Compute the intercept with the resulting slope. Subtract nine
   at row 9 and twenty-two at row 11.

The signed determinant needs $0<\theta M'\le K'$ with $M'$ the
population difference and $K'$ the inner population. It allows
smaller slopes. The verifier checks these inequalities and that
the cutoff at each site exceeds its order. The last column is the
minimum integer margin in units of agreements.

| Row | w | Degree | Test | m | a | V | W | L | Fourth cap | Margin |
|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 3 | 1–13 | N | 4000 | 35000000 | 5440 | 2560 | 660 | 6840 | 22145 |
| 1 | 3 | 14–27 | S | 4000 | 100000000 | 5440 | 3100 | 760 | — | 96628 |
| 2 | 4 | 2–14 | N | 4000 | 35000000 | 5440 | 2560 | 660 | 6840 | 161006 |
| 3 | 4 | 15 | N | 4531 | 80000000 | 6112 | 2986 | 630 | 7784 | 16429 |
| 4 | 4 | 16–27 | S | 4000 | 70000000 | 5440 | 2840 | 720 | — | 94203 |
| 5 | 5 | 2–15 | N | 4000 | 35000000 | 5440 | 2560 | 660 | 6840 | 142777 |
| 6 | 5 | 16 | S | 6472 | 80000000 | 8763 | 4427 | 1340 | — | 110 |
| 7 | 5 | 17–27 | S | 3500 | 15000000 | 4760 | 2397 | 735 | — | 79124 |
| 8 | 6 | 2–15 | N | 1100 | 1500000 | 1496 | 616 | 158 | — | 99795 |
| 9 | 6 | 16 | S | 6026 | 6500000 | 8141 | 3712 | 1127 | — | 1163 |
| 10 | 6 | 17–27 | S | 2000 | 2700000 | 2720 | 1220 | 360 | — | 20181 |
| 11 | 7 | 3–11 | S | 3600 | 6000000 | 4896 | 1764 | 720 | — | 6152 |
| 12 | 8 | 3–11 | S | 2500 | 5000000 | 3400 | 1225 | 500 | — | 354636 |

## Adding the cases

Take the coordinatewise maximum R of the seven small and intermediate
prices and the lower-order prices of the previous proof at
$(5088,157,69)$. Reserve $1000H$ for scalar ends and the previous
frozen charge at the new A. Let p be the price of the large factor
with actual index e, using zeros if absent. Let h and d cap its actual
height and degree, in particular $d=109$ in the low-degree case.
If the regular terminal factors together have index z, the remaining
index budget is at most $67-e-z$. Allow their height and degree to
be spent again. In addition to the two reserves and terminal fees,
round up the following sum once.

    H R₁ + 157 R₂ + h max(0,p₁−R₁) + d max(0,p₂−R₂)
    + e p₃ + (67−e−z) R₃ + B₄ p₄ + B₅ p₅ + B₆ p₆.

Here B is the embedding of the large factor, with missing entries
set to zero. The bound follows by adding disjoint factor grades and
maximizing independently over height and degree. Enumerate up to two
terminal fees, with repeats, subject to $z\le\min(8,67-e)$.

| Large index | Cases | Largest total charge |
|---|---:|---:|
| Absent | 35 | 137396840869337566235194163020399487275 |
| 34–45 | 420 | 134916563253246021557875065542114601292 |
| 46–52 | 245 | 140777467336440773661610905917263412095 |
| 53–56 | 140 | 146806827608510063891609814071668244659 |
| 57–59 | 105 | 152257636620389216641738357894558960250 |
| 60–62 | 1058 | 147028198601665910722323420298150394710 |
| 63–64 | 207 | 140433690015371590651215682940850667161 |
| 65–67 | 69 | 147426354696257017504130618134777592684 |

The maximum at index 59 with terminal row 9 leaves
1837551001569439787083796632342564235 below the least sponsor
budget. This proves the written bound. The first failing count itself
is still undetermined.

### Checks

The [exact verifier](../../../scripts/probes/probe_mca_partial_restoration.py)
uses integer and rational arithmetic for the 20 dimension tests, 41,820
local comparisons and 2,279 allocations. Run it with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_partial_restoration.py
```

[Lean checks the numerical implications](../../../ArkLib/Research/ProximityGap/Frontier/McaPartialBudget.lean)
with separate rounding. Before the fees and before deducting the
regular index, use at most $141317729\cdot10^{30}$ up to index 62
and $147426355\cdot10^{30}$ thereafter. Deduct $\lfloor R_3\rfloor$
per regular index. The net terminal addition is at most
$10939908\cdot10^{30}$ in the first case and zero in the second.
These checks take the rank totals and geometric estimates as inputs.
The rank construction, intersection estimates and global reduction
of MCA to these alternatives remain written.

### Formal division argument

The [descent lemma](../../../ArkLib/Research/ProximityGap/Frontier/McaDivisionDescent.lean)
works with finite families and their pairwise differences. At each
stage choose an origin, divide differences relative to it, then take
a largest fibre of the high coefficients. The origin may change after
each restriction. The [coefficient window](../../../ArkLib/Research/ProximityGap/Frontier/McaCoefficientWindow.lean)
proves that this enforces the next strict cutoff, including windows
crossing site degree zero. The [delayed section](../../../ArkLib/Research/ProximityGap/Frontier/McaDelayedSection.lean)
includes the initial restriction, charges each later window and
forces a stop by positive third degree. Its marked-message theorem
then gives the product estimate for the same quotient at every
marked message on the equation. To use (1), take the starting
family of size at least $p^{\mathrm{net}}$, initial monomial set of
size N and later covering sets of size $N_i$ after the delay.
Producing the starting family and evaluating those populations
remain separate inputs.
