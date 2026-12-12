# Applying the discriminant estimate at rates one eighth and one sixteenth

Let $n=2^{30}$ and $k=n/r$. For any injective grid over a prime field
with $p\ge P_{\rm BLS}$ as in [compressed contact](compressed-contact.md),
and any positive interleaving width, the list size at $A$ or more hits
is at most $\lfloor p/2^{128}\rfloor$ at the following parameters.

| $r$ | Agreements $A$ | First failure at least | Gain over [product caps](product-caps.md) |
|---:|---:|---:|---:|
| 8 | 312,591,376 | 761,150,449 | 259,321 |
| 16 | 206,201,930 | 867,539,895 | 680,010 |

These are computer-assisted written bounds. Both use just the ordinary
contact estimate at each deletion. The gain comes from allowing more
quadratic factors to survive, and from restricting the last degree
in the primary interpolation as well as the auxiliary interpolation.

## Why the discriminant matters

At a transcendental centre the first four Taylor coefficients give four
parameters. A last-quadratic equation leaves at most two possibilities
for the next coefficient on the regular locus. One would like to save
a parameter by imposing that coefficient $k$ vanishes. But the equation
$Y_4^2=Y_3$ already has this vanishing generically for $k\ge6$.
In this case it is the **cost of describing the trajectory** that drops.
The [discriminant lemma](quadratic-discriminant.md) proves that either
a pole forces the extra equation to be proper or the trajectory admits
a recurrence with smaller degrees on a quadratic cover.

In detail let $B=kn/A$, write $T(d,w)$ for the old irreducible
quadratic multiplier, and use the volume $V_3$ of
[coupled incidence](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees).
Charge an irreducible quadratic of actual degrees $(d,w)$ in units of
$B^4$ by
$$
 T'=\min\{T,\max((A/n)T,\ 2V_3(\max(1,d-2),w-7)+T/B)\}.
$$
The maximum covers the two geometric possibilities, including the
proper cut at a zero of the quadratic coefficient. A product of two
distinct linear factors still costs the sum of their separate linear
bounds. At each $(d,w)$ the verifier compares $T'$ with every such
split. The hypothesis $p>k(2d+5)$ holds even at the aggregate cap.

## Support and coverage

Use the following primary $(m_4,W_4,v_4,c_4,l,b)$ and auxiliary
$(m,W,v,c)$ parameters.

| $r$ | Primary | Auxiliary |
|---:|---|---|
| 8 | 2400,2855,5507,451,51,51 | 11035,13030,25700,1827 |
| 16 | 1962,2813,5921,414,42,58 | 10805,15441,33199,2135 |

The primary cap $\deg_{Y_4}\le c_4$ selects a subspace of the usual
source. It is preserved by translating the received ordinate. Count
the jets, degree moment and local rank on this same subspace, using
[compression](taylor-compression.md) and [the cone sum](brion-bands.md).
If its kernel has dimension greater than $L_4$, it supplies the family
of equations in [the primary argument](codimension-two-jets.md#interpolation-and-notation).
The mixed derivative descent uses only their degrees and contacts.
The ambient degree bounds remain unchanged for the geometric charges.
In particular imposing this cap requires no better bound on those
charges.

From weights four and eight respectively retain the following degrees
for products of last degree one and two.

| $r$ | Linear | Quadratic |
|---:|---|---|
| 8 | 34,32,29,26,23,19,13,6 | 20,15,9 |
| 16 | 46,44,41,38,35,32,28,22,16,7 | 33,29,25,19,13,4 |

At each indicated weight test the next degree by (16)–(17) of
[coupled incidence](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank).
At the next weight outside a row test from $d=\lceil w/4\rceil$.
Also test $(d,w,q)=(3,12,3)$ separately. Every product of last
degree at least three dominates that triple. In particular the
quadratic tests at weights twelve and thirteen at sixteenth rate
need not cover last degree three. Ordinary loss is nonincreasing
in these three degree parameters at fixed allowance. This exhausts
the omitted products. Deletions and the remaining product are charged
together by (28) with the new multiplier. The calculation retains
the reserve $(1+\lfloor W_4/l\rfloor)n^2$ even though no frequency
exception is used.

## Checks

| $r$ | Primary rank | $L_4$ | Contact margin | Auxiliary rank |
|---:|---:|---:|---:|---:|
| 8 | 134677216999200230 | 741297223646 | 3396304 | 1205802265142919415269 |
| 16 | 75963640644040231 | 398865369798 | 1115 | 2051934153526218794439 |

| $r$ | Tests | Smallest margin | Maximizing $(d,w,q)$ | Complete charge ceiling |
|---:|---:|---:|---|---:|
| 8 | 14 | 10032672418637125294034 | (15,9,2) | 154037290237061509830193357424889734085 |
| 16 | 19 | 1103013769230779754803212 | (19,11,2) | 154095039861929542112410433094664996419 |

Both ceilings are below the smallest budget
$154095187621958656428822154526901524485$. The inherited packing
preserves distinct words and joint hits. Thus the first failing
error count is at least $n-A+1$.

```sh
python3 -B scripts/probes/fourth_order_lists/discriminant_caps.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DiscriminantCaps.lean
```

The [verifier](../../../scripts/probes/fourth_order_lists/discriminant_caps.py)
recomputes all four ranks and both maxima.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/DiscriminantCaps.lean)
checks the two branches at the maximizing degree pairs, the greatest
supplied loss and both final inequalities. The geometric estimates,
rank and loss computations, and proof of maximality over all terminal
products are external. The [conditional eighth-rate estimate](conditional-eighth.md)
improves the first row further.
