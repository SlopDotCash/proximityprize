# Fixed Hasse jets give an unrestricted P2 MCA improvement

At length `2^30` and rate `1/4`, Lean now proves MCA safety through
**530,004,682 errors**, and

    mcaDeltaStar >= 530004683 / 2^30

at tolerance `2^-128`. This improves the preceding kernel-checked lower bound
`529979156 / 2^30` by **25,527 error steps**. The result covers every received
word, every injective evaluation domain, and every positive interleaving width.
It specializes to the literal smooth subgroup code of the second named prime
`P2 = 2^30 (2·2^128 + 13) + 1`.

The general finite-field theorem assumes

    |F| >= 2^31 · 2^128,       ringChar F > 826480455764.

The named-prime theorem discharges both guards. The exact MCA answer remains open. This improvement applies to the named
second prime. The separate BLS-to-256-bit bounds are stronger in their field range.

The [quadratic refinement](quadratic-hasse-quarter-safety.md) later
improved the safe count by 81,194. The following calculations record the
original fixed-Hasse parameters.

## From the subgroup to every smooth domain

[SecondPrimeQuarterAnswer](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuarterAnswer.lean)
gives the following interval for `RankReview.mcaAnswer` on **every** smooth
domain of length $2^{30}$ in the second named field, including every
ordering of each multiplicative coset.

$$
530004683 \le e \le 553648129.
$$

The lower bound uses the safety calculation below. The upper bound
uses the [four-cubic failure](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimePlanarQuartet.lean)
on the literal power grid. The power grid enumerates all roots of unity
of this order, by injectivity and the polynomial root bound. The
[smooth-domain equivalence](../../../ArkLib/Research/ProximityGap/Frontier/SmoothDomainMcaEquivalence.lean)
transports its canonical line error to every same-size smooth domain.
The written ceiling of 553,648,128 is one step tighter.

There is also a consequence for list decoding. At every positive width
on every injective grid over P2 of this length, the full maximum list size
equals the scalar maximum through **667,655,525 errors**. Indeed, the
minimum distance is 805,306,369 and the [projection theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaListProjection.lean)
applies while twice the radius is at most this distance plus 530,004,682.
The common maximum may exceed the prize budget.

## Checked sources

- [FixedHasseSectionCap.lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedHasseSectionCap.lean):
  derives the fixed-Hasse count from actual polynomial sections, then handles
  every component degree with a proved fallback.
- [FixedHassePopulation.lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedHassePopulation.lean):
  lifts actual bad-scalar witnesses and constructs the full conditioned
  interpolation and factor-accounting argument.
- [FixedHasseQuarterSafety.lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedHasseQuarterSafety.lean):
  kernel-checked arithmetic tables, unrestricted MCA safety, the named-prime
  specialization, and explicit boundary controls.
- [Exact replay](../../../scripts/probes/probe_fixed_hasse_population.py):
  independently evaluates every numerical hypothesis and all 4,676 nonzero
  factor-degree rows. The replay is not trusted by Lean.

## From fixed rows to arbitrary received words

The [polar-cap theorem](fixed-hasse-polar-cap.md) `uniform_polynomial_heads_polar_cap` assumes actual tangent
coordinates, their degree and agreement properties, geometric irreducibility,
and total height and loss budgets. This round supplies those inputs and joins
the result to the unrestricted MCA population.

The current tree already has `SecondPrimeAnchoredPolar.coordinate_chart_polar_data_chart`
and `chart_injective`. They expose the common Möbius chart and transport ordinary
polynomial anchors. They are reused, not claimed as new. Likewise,
`SecondPrimeAnchoredPipeline.residual_accounting_local` already handles the local
factor price. The older nonlinear-component and height-one regularity gaps are
already closed in their existing consumers.

The new geometric consumer allows the full triangular Hasse jets at each head.
It transports the heads through the same chart as the section tangents, uses
the proved logarithmic height and loss budgets, and applies the polar
count. Its final conclusion has no supplied tangent data, height estimate,
primitive-surface assumption, independent-row hypothesis, or vanishing-minor
hypothesis. The low-degree case is handled separately rather than excluded.

## Actual section estimate

For an irreducible surface of value degree `b >= 2`, scalar/value degree at
most `m`, and coordinate/value weight at most `W`, write

    A = (2b-2)W - b(b-1)d,
    G = (2b-2)m - b(b-1),
    C0 = 2AG + 2Wm,       R0 = (G+m)n.

These are the existing proved logarithmic budgets. With `h` distinct polynomial
heads and every Hasse jet of total order at most `r`, set

    M = binom(s+2,2),    P = h binom(r+2,2),
    V = h r(r+1)(r+2)/3.

Choose head agreement subsets of size at most `C`, each missing at most `ell`
of the target `t` agreements. Under `a <= s`, `h(r+1) <= s+1`, `P < M`, and

    0 < D <= aMt - binom(a+2,3)n - s(s+1)(s+2)d/3 - aP ell - V(C-d),

the high-degree section cap is

    G + 2bm + s[m(m-1) - (m-b)(m-b-1)]
      + floor((aR0+sC0) / ceil(D/(M-P))).

Its high-degree hypothesis concerns the actual support: some nonzero
scalar/value coefficient has degree greater than `s(s-1)`. The characteristic
range includes both the logarithmic guard `max(A,b)` and `m(m-1)`.

`all_sections_le` removes that actual-degree restriction. When the arithmetic
guards permit, it takes the maximum of this high-degree price and the existing
proved component price at total degree `s(s-1)`; otherwise it retains the old
price. It also takes the minimum with the old price at `m`. Thus no geometric
case is omitted, and `allDegreePrice_le` proves the new price never weakens its
fallback. The extra characteristic guard is used only when it follows from
the original logarithmic guard.

## Full population assembly

`FixedHassePopulation.badCount_le` constructs rich affine heads from the actual
bad-scalar family. It chooses `p` of them, crops each joint core to exactly `c`
sites, and builds both conditioned mixed-Hasse interpolation surfaces. Cropping
is necessary because derivative rows need an upper bound on their local charge
as well as a lower bound on agreement.

The local nonlinear cap comes from `all_sections_le` over the rational-function
extension of the original alphabet. The existing factor cover handles all
positive-value-degree factors; scalar content is charged by the existing
exception budget. Linear factors and removed heads retain their proved prices.
The new component price is used for every remaining nonlinear factor, including
small degrees and failed jet guards. A finite degree-allocation table completes
the count. The concrete safety theorem supplies every arithmetic hypothesis.

For the certified quarter-rate window,

    n=1073741824, d=268435455, t=543737142,
    H=11041765, c=543737095, J=40, pmax=6.

The primary order is 20. Its value degrees are `39-p`, and its plane degrees
are `12396, 11499, 10688, 9960, 9313, 8745, 8254`. Its core drop is zero at
`p=0` and one otherwise. The complete companion shapes and fallback ladders
are recorded in the Lean source and exact replay.

| p | Fixed-jet (s,a,r) | Largest allocation | Binding (l,b) |
|---|---|---:|---|
| 0 | (1,1,0) | 925174336 | (39,39) |
| 1 | (30,21,8) | 1321691493 | (38,38) |
| 2 | (29,21,8) | 1730521649 | (37,37) |
| 3 | (28,20,8) | 2132868570 | (36,36) |
| 4 | (27,19,6) | 2147433226 | (35,35) |
| 5 | (24,17,4) | 2141734359 | (34,34) |
| 6 | (23,16,3) | 2141932317 | (33,33) |

The kernel-checked `quarter_badCount_le` bounds every bad-scalar family by
**2,147,433,226**, leaving **50,422** labels below `2^31`. At `p=4`, the old unanchored
price on these same parameters gives **2,225,409,867**, exceeding the budget.
The improvement uses the fixed jets. The critical interpolation condition is
sharp: `4(r+1)=s+1=28`.

## Boundary and remaining obstruction

At **530,004,683 errors**, the same `p=4` companion `(39,71,890,2)` fails the
rank inequality. Increasing its plane degree to 891 repairs interpolation,
but the corresponding fixed-jet row costs **2,147,986,033**, above the budget.
`next_error_boundary` checks both facts in Lean. This is an obstruction to
these parameters, not a counterexample or a proof that other parameters fail.
Exact exploratory searches also tested other primary orders, companion shapes,
and fewer fixed heads; no global optimality is claimed.

The larger written target at 534,425,000 errors still requires substantially
sharper geometry. At its example `b=105`, `m=7750`, `W=28857118954`, the proved
logarithmic total height budget is

    C0 = 9834170407245664120.

The proposed Gauss-graph budget is

    m H = 7750 · 4762450266467 = 36908989565119250.

The former is between 266 and 267 times the latter. With the same full Hasse
parameters `(s,a,h,r)=(24,17,3,6)` and `D=452387951812`, the available section
cap is **125,792,317,940**, already above the entire `2^31` budget. These exact
identities are checked by `written_target_budget_gap`. They compare upper
bounds and do not disprove the sharper written height estimate. The fixed-Hasse
coverage is now complete; the stronger Gauss-graph/blow-up height estimates and
their multiplicity interfaces remain material inputs for the written floor.
No half-rate, eighth-rate, or sixteenth-rate cutoff is changed here.

## Reproduction

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.FixedHasseSectionCap ArkLib.Research.ProximityGap.Frontier.FixedHassePopulation ArkLib.Research.ProximityGap.Frontier.FixedHasseQuarterSafety
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FixedHasseSectionCap.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FixedHassePopulation.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FixedHasseQuarterSafety.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.SecondPrimeQuarterAnswer
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuarterAnswer.lean
python3 scripts/probes/probe_fixed_hasse_population.py
```

The iteration checks pass with axiom sets contained in `propext`,
`Classical.choice`, and `Quot.sound`. The allocation table itself uses only
`propext`; its finite arithmetic is evaluated by `decide +kernel`.
The exact replay took 0.11 seconds and 13,068 KiB peak resident memory in the
measured run. No admissions or `native_decide` are used.
