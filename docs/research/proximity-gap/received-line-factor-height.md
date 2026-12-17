# Aggregate factor contacts and tangent heights

`ReceivedLineFactorHeight.lean` extends the [received-line height bound](received-line-height-discount.md) with a first-moment estimate valid even when a coordinate fiber is
zero. The parent polynomial's order budget now gives an explicit height bound
for each actual irreducible factor, in its original coordinate chart. The [quarter-rate theorem](received-line-quarter-safety.md) uses this
estimate after transporting it to a common chart.

## The saturated discriminant estimate

Write

```
D_b(r) = r(r-1)                   for r <= b,
         (2b-2)r-b(b-1)         for r > b.
```

For every `b >= 2`, `0 <= a < b`, and `r >= 0`, Lean proves

```
2*a*r <= max(0,D_b(r)-1) + a(a+1)+1.
```

The quadratic supporting line remains below the linear tail because its
slope `2a` is at most `2b-2`. There is no hypothesis `r <= b`, no nonzero-fiber
condition, and no characteristic restriction on this arithmetic inequality.
Taking `a=b`, `r=b+1` violates it by exactly two; the slope guard cannot be
dropped. This is an obstruction to that numerical inequality, not to MCA
safety or to a different geometric estimate.

For `n` sites and aggregate order at least `R`, the resulting guaranteed
squarefree-discriminant discount is

```
E = max(0, 2*a*R - n*(a(a+1)+1)).
```

The actual Newton-discriminant divisibility and reduced-denominator theorem
then prove the height bound `2*max(0,A-E)*G+2*W*m`, with
`A=(2b-2)W-b(b-1)d` and `G=(2b-2)m-b(b-1)`. These geometric theorems retain
their irreducibility, support, characteristic, and good-section hypotheses.
They count actual reduced denominators, not a supplied height allowance.

## Transferring the parent's contact budget

Let `F | Q`, `Q != 0`. Let `T` be `n` distinct coordinate sites with received
lines `Y=u(x)+Z*v(x)`, and let `d <= n`. Suppose the parent has value degree
at most `V`, coordinate/value weight at most `Wq`, and total received-line
order at least `Rq`. Put

```
L = max(0,(n-d)*V+Wq-Rq),
R_F = max(0,(n-d)*degY(F)+wt_d(F)-L).
```

`factor_mass` proves that `F` has total order at least `R_F`.
Its generic precursor works over any integral domain with unit site
differences. Coordinate content and repeated factors are included. This
uses the previously proved nonnegative, multiplicative weighted loss;
no independence of factors or local order bound is assumed.

`height_of_factor` uses `R_F` in place of `R`.
`height_of_factor_weight_cap` additionally replaces the unknown actual
factor weight by any proved support cap `Wf` in both `A` and `R_F`.
This is justified by `discounted_weight_mono`: for `u <= v`,

```
x |-> max(0, max(0,v*x-A) - max(0,u*max(0,C+x-L)-B))
```

is nondecreasing, including every truncation boundary. In this application
`u=2a`, `v=2b-2`, so the required slope inequality follows from `a<b`.
One cannot justify the weight substitution by asserting that actual
factor contact is bounded below by the expression evaluated at `Wf`;
that assertion need not hold. The monotonicity theorem bounds the entire
remaining height allowance instead.

The parent order budget must
come from actual interpolation contact; it is not inferred merely from a
support or degree bound. No hypothesis that a factor inherits the parent's
order at each site is used.

## Verification and production limits

The exact probe checks 651,039 supporting-line inequalities and all 16,384
four-site histograms with local orders zero through seven and degrees two
through five. It also checks 91,875 capped-weight monotonicity steps and 360 symbolic factor budgets, including coordinate
content, repeated factors and loose parent degree bounds. Sixteen rational
chart-order controls test the proposed coordinate transport; these controls
are diagnostic evidence only, not a formal chart-transport theorem.

For the full-primary-factor case in the binding `p=3` row,
`(b,W,m,R,a)=(36,10067157714,948,19843967009,18)` gives
`E=346089366692`. The height expression drops from
`47733789472761744` to `2672953929463344`, a factor strictly between 17 and 18.
This is a single allocation diagnostic under the stated contact budget.
It is not an unrestricted MCA bound or an assertion that the full primary
is irreducible.

The [chart proof](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineSurfaceChart.lean)
provides the required order transport. The final population proof also
retains the mixed Hasse interpolation conditions for the original surface.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineFactorHeight.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineFactorHeight
python3 scripts/probes/probe_received_line_factor_height.py
```

The source prints theorem axioms; the allowed set is `propext`,
`Classical.choice`, and `Quot.sound`. Python checks are independent evidence,
not Lean proof oracles.
