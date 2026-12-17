# Sharing the degree budget across derivative charts

A singular solution need not pay for a resultant or for every possible
first nonzero derivative. The first useful derivative on an irreducible
component defines an open chart. Its complement is a **proper section**,
so its dimension decreases. Repeating on that complement charges at most
the ambient dimension many boundary levels, regardless of the number of
derivatives.

This gives a list bound directly on polynomial solutions. It applies to
arbitrary injective domains. It does not determine a new prize cutoff or
an MCA threshold. The four comparisons below use fixed historical profiles.

## The shared geometric budget

Let `F` be algebraically closed, `P` a prime ideal defining an affine
variety of dimension `d` and degree `Delta`, and `S` a finite subset of its
points. Let `s_0,...,s_(t-1)` be polynomials of degree at most `E`. Suppose
every listed point has a nonzero selector. The `i`-th stratum is

    s_0 = ... = s_(i-1) = 0,  s_i != 0.

On each stratum assume the large-subfamily local incidence tests of
`FiniteFibreIncidence`, with the same agreement relation, agreement lower
bound, and rational price `R >= 1`. Define

    C_0(R,E) = 1,
    C_(d+1)(R,E) = R^(d+1) + E C_d(R,E).

Then `|S| <= Delta C_d(R,E)`. In particular,

    C_2 = R^2 + ER + E^2,
    C_3 = R^3 + ER^2 + E^2 R + E^3.

There is **no factor `t`**. Choose the least selector outside `P`. All
previous selectors vanish on the whole component. The open part therefore
lies in one stratum and costs `Delta R^d` by finite-fibre incidence. The
zero locus of the chosen selector is a proper section. Its components
have dimension `d-1` and degree sum at most `E Delta`. Induction counts the
remaining points. If all selectors belong to `P`, coverage forces `S` to
be empty. Dimension zero uses the unconditional degree bound on points.

For a nonzero initial equation `g`, its minimal components have total
degree at most `deg(g)` and dimension one below the ambient space. This
proves the hypersurface version even for reducible or nonreduced `g`.
Two equations `f,g` give `deg(f) deg(g) C_(a-2)` in ambient dimension `a`,
provided `g` avoids **every** minimal prime of `(f)`. This properness
condition must be checked after geometric base change and any pullback.
The full list bound below uses the hypersurface version, so it does not
require geometric irreducibility or properness of a polar pair.

These statements are proved in
[StratifiedPolarIncidence.lean](../../../ArkLib/Research/ProximityGap/Frontier/StratifiedPolarIncidence.lean).
The recovered round-13
[ProperPairIncidence.lean](../../../ArkLib/Research/ProximityGap/Frontier/ProperPairIncidence.lean)
also supplies the single-chart proper-pair version.

## Applying the charts to actual polynomial solutions

Let `Q(X,Y_0,...,Y_d)` have total jet degree at most `v` and index weight
at most `W`. Use affine positive weights `w_i=u+bi`, with `u>0,b>=0`, and set

    J = uv+bW,
    E = max(0,J-w_d),
    C = max(u,b+2E),
    R = knC/A,
    M = product_(i=0)^d w_i.

Assume `u <= b+E`, `M <= R`, `0<k<=A<=n`, and the nonzero weight and
Taylor binomial guards of `WeightedPinnedTaylor`. Write `j` for the
actual affine weighted degree of `Q`, so `j<=J`.

Fix any finite family of degree-below-`k` solutions of `Q`, each agreeing
with the same received word at at least `A` of the `n` distinct sites.
For any integer `c`, the subfamily on which `partial_(Y_d)^c Q` is a
nonzero polynomial after specialization satisfies

    |T| <= j C_d(R,E)/M.                                      (1)

There is no irreducibility or characteristic-zero hypothesis in this
statement; the explicit guards are retained. It is proved over any field
in [StratifiedJetCount.lean](../../../ArkLib/Research/ProximityGap/Frontier/StratifiedJetCount.lean).

Here are the points needed to make the geometric argument apply.
Pass injectively to an algebraic closure. Choose a single centre outside
the domain and the roots of every nonzero derivative specialization up to
order `c`, and outside the roots of all nonzero differences of listed
polynomials. At this centre the specialization zero tests are exact and
the initial jets are distinct. Choose shifted power lifts of these jets;
every jet has exactly `M` lifts.

The selector at index `i` is the lifted initial separant of
`H_i=partial_(Y_d)^i Q`. Its degree is at most `E`. On its stratum,
`H_i` vanishes **identically** after specialization, by the common-centre
zero test, and its separant is nonzero at the centre. Thus the existing
weighted pinned Taylor theorem supplies local cuts. Any subfamily of
more than `R>=M` lifted points has two distinct images, which is the
precise condition required by those tests. The same agreement relation
is used on every stratum. The nonzero final specialization guarantees
selector coverage and nonvanishing of the lifted initial equation.
Applying the shared hypersurface theorem and dividing by `M` proves (1).

## The tail and every lower order

Take `c=degree_(Y_d) Q`, the **actual** top degree. If `Q!=0` and the
positive integers through `c` are nonzero in the field, the final derivative
is nonzero, independent of `Y_d`, and has total jet degree at most
`deg_jet(Q)-c`. All remaining listed solutions satisfy this lower-order
equation. No assertion that every singular point has another independent
constraint is used.

The same argument can be repeated at every lower order without increasing
the degree cap. Put

    R_0 = kn max(1,2(v-1))/A,
    B_0(R,E) = 1,
    B_(d+1)(R,E) = C_(d+1)(R,E) + B_d(R,E).

For `v>=2`, a nonzero equation of order `d` and actual total jet degree
`q<=v` has at most

    q B_d(R_0,v-1)

listed solutions. The base case is the polynomial root bound for an
order-zero equation. At each step the regular part pays `q C_d`, and
the nonzero terminal equation has degree at most `q`. This proof needs
only characteristic zero or characteristic greater than `max(k-1,v)`;
there is no resultant-height condition.

Combining this lower-order theorem with (1), at order three the full list
satisfies

    |S| <= j (R^3+ER^2+E^2R+E^3)/M
           + (v-c) [R_0^2 + v R_0 + v^2-v+1].                (2)

The two terms also cover `c=0`: in that case the whole family is already
lower order. Formula (2) uses actual `c`; an upper cap on `c` cannot be
substituted into `v-c`. The uniform price may conservatively replace
`v-c` by `v`. A zero-degree terminal equation contributes no solutions.
The cap `v>=2` is explicit; the linear-cap case is not covered by this
particular induction.

The lower-tail extraction, all-order induction and full scalar list step
are in [StratifiedListStep.lean](../../../ArkLib/Research/ProximityGap/Frontier/StratifiedListStep.lean).
The statement has no geometric/list-count input. For applications, the
field guard `p>max(k,v,w_d)` suffices for the derivative, binomial and
weight guards, in addition to the stated integer and lift inequalities.
Passing to a rational function field gives the usual finite-family
scalar packing argument for positive interleaving width. That final
packing is written here; the new module's statement is for scalar lists.
Interpolation existence and numerical prize assembly are separate steps.

## Production size and limitations

Since `C>=2E` and `A<=n`, one has `2kE<=R`. The finite geometric sum gives

    C_d(R,E) <= (2k)/(2k-1) R^d.

Thus the **boundary part**, excluding the lower-order tail, is at most
`1/(2k-1)` of the regular price. This comparison is uniform in the degree
cap, weights, derivative count and field, whenever the theorem's guards
hold. At length `2^30` its denominators are:

| Rate | Boundary/regular at most |
|---|---:|
| 1/2 | 1/1,073,741,823 |
| 1/4 | 1/536,870,911 |
| 1/8 | 1/268,435,455 |
| 1/16 | 1/134,217,727 |

The exact probe compares against `WeightedRegularStep` on the four old
fixed profiles in `replay_pinned_list_floors.py`, using `u=10` and
`b=45,43,48,54`. It grants the new count the **older, more expensive**
resultant lower-tail price at cap `v`, so the comparison already holds
before the additional all-order improvement in (2).

| Rate | Old singular/new extra charge, floor | Total same-weight savings, ppm floor |
|---|---:|---:|
| 1/2 | 48,792 | 31 |
| 1/4 | 75,602 | 63 |
| 1/8 | 112,276 | 125 |
| 1/16 | 170,239 | 253 |

These four fixed interpolation profiles gain **zero errors**: their
source surplus fails at the preceding agreement integer even if the
entire price is removed. Their rank computations are inherited, not
rerun by this probe. The prices fit the BLS budget
`154095187621958656428822154526901524485`, but exceed both named-prime
budgets `2^30` and `2^31`. They supply no new named-prime threshold,
no improvement over the newer applicable production floors, and no MCA
bound. New profile optimization can use (2) without repeating any
geometric argument, but its output is not supplied by this handoff.

## Exact controls and replay

[probe_stratified_polar_incidence.py](../../../scripts/probes/probe_stratified_polar_incidence.py)
checks ideal equality in both directions for the universal quartic

    Q=z^4+xz^2+yz+t.

Its polar surface is parametrized by `(x,z)`, its next boundary curve by
`z`, and its final boundary is the origin. All levels occur. For
`Q=(z-t)^c`, the first `c-1` selectors vanish on the entire hypersurface;
the last selector is `c!`. For `Q=xz^c+y`, the plane `x=y=0` survives
all selectors and must be charged to the terminal equation `c!x`.
The derivative of `z^5` in characteristic five checks why the guard
cannot be dropped. These are exact algebraic controls, not small-field
evidence for production thresholds.

The probe also expands shifted power substitutions, verifies the degree
losses, compares the old recursive price with an independent expanded
sum, verifies the further all-order tail reduction in (2), and checks the four fixed-source predecessor failures. It uses only
integers, rationals and symbolic polynomials, with an 8 GiB address-space
limit. The recorded run used under 80 MiB resident memory.

```
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.FiniteFibreIncidence
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.WeightedPinnedCount
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.JetResultantDegree
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ProperPairIncidence.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/StratifiedPolarIncidence.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.StratifiedPolarIncidence
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/StratifiedJetCount.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.StratifiedJetCount
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/StratifiedListStep.lean
python3 -B scripts/probes/probe_stratified_polar_incidence.py
```

The new proofs adapt Quang Dao's affine incidence/component machinery and
reuse the downstream weighted pinned Taylor and shifted-power theorems.
The new step is the componentwise selector recursion and its use at every
derivative order. The round-12 joint resultant bounds remain valid and
frozen; none of those files is changed.
