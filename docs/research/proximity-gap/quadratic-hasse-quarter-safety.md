# Smaller conditioned surfaces improve unrestricted P2 quarter-rate safety

At length `2^30` and dimension `2^28`, the unrestricted MCA event is safe
through **530,085,876 errors** at tolerance `2^-128`. The corresponding
supremum satisfies

    mcaDeltaStar >= 530085877 / 2^30.

This improves the preceding fixed-Hasse safety floor by **81,194 errors**.
The theorem covers every received stack and every positive interleaving width.
It applies to every injective domain over a finite field satisfying

    |F| >= 2^31 * 2^128,       ringChar F > 826357040884.

The literal second-prime subgroup code satisfies these guards. Here
`P2 = 2^30 (2*2^128 + 13) + 1`, with bad-scalar budget `2^31`.
The BLS-to-256-bit bounds use a different budget and remain unchanged.

The kernel-checked count is **2,147,227,484**, leaving **256,164** labels
below that budget. No exact first failure, new list bound, or improvement
at the other three prize rates is claimed.

## Operational consequences

[SecondPrimeQuarterAnswer](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuarterAnswer.lean)
uses this result for the lower bound and the same four-cubic witness as
[the preceding proof](fixed-hasse-quarter-safety.md) for the upper bound.
For every smooth P2 domain of size $2^{30}$ it proves

$$
530085877 \le e^*_{\mathrm{MCA}} \le 553648129.
$$

The projection bound on **every injective P2 grid** also increases.
The scalar and interleaved maximum list sizes agree through 667,696,122
errors since $2\cdot667696122 \le 805306369+530085876$.
Here 805,306,369 is the minimum distance. This comparison leaves the
common list size open.

## What changes

The fixed-Hasse population theorem already constructs actual tangent data
and uses a proved logarithmic height estimate. Its conditioned interpolants
used a convenient quadratic upper bound on the number of local equations.
Keeping the cubic term of that count gives a better quadratic bound on
integer occupancies. This produces smaller actual surfaces, which lowers
their proved height budget.

For total scalar/value degree `s` and local multiplicity `r`, the exact
number of equations is

    R_s(r) = r(r+1)(3s+4-r)/6,       r <= s+1.

Let `m` denote the number of selected cores owning a site, with `0 <= m <= p`.
The local multiplicity becomes `r-u*m`. For any integer `a >= 0`,

    m^3 + ((2a+1)p+a(a+1))*m
        <= (p+2a+1)*m^2 + p*a(a+1).

The difference is `(p-m)(m-a)(m-a-1)`, which is nonnegative for integer `m`.
Applying this to the exact cubic expansion of `6 R_s(r-u*m)` gives

    6 R_s(r-u*m) + B*m <= A + C*m^2,

where

    A = 6 R_s(r) + u^3 p a(a+1),
    B = u(-3r^2+6(s+1)r+3s+4) + u^3((2a+1)p+a(a+1)),
    C = 3u^2(s+1-r) + u^3(p+2a+1).

The previously proved ownership construction supplies
`sum m = p*c` and `sum m^2 <= p*c+p(p-1)d`. Consequently a strict surplus

    n*A + C*(p*c+p(p-1)d) < 6*columns + B*p*c

constructs a nonzero mixed-Hasse surface containing every required residual
section. The new generic theorem permits any nonnegative integer quadratic
certificate and any positive scale, not just this formula.

Lean proves the integer cubic inequality and the generic construction of
the actual interpolation surface. For the production application it checks
every local occupancy inequality and global surplus directly. The general
closed expression for `R_s` and the displayed envelope expansion are used
in the written derivation and independently checked by the replay; the
production proof does not assume those symbolic identities.

## Full population and height accounting

[QuadraticOwnershipSurface.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticOwnershipSurface.lean)
constructs the interpolants from the quadratic certificate.
[QuadraticHassePopulation.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticHassePopulation.lean)
adapts `FixedHassePopulation.badCount_le` to these two interpolants. It
retains head removal, cropped cores, characteristic checks, fixed jets,
actual polynomial sections, scalar-content exceptions, and the complete
factor accounting. No geometric estimate is an external hypothesis of the
concrete safety theorem.

[QuadraticHasseQuarterSafety.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticHasseQuarterSafety.lean)
checks the production tables and proves unrestricted safety and the literal
P2 specialization. Its parameters are

    n=1073741824, d=268435455, t=543655948,
    H=11043456, c=543655901, J=41, pmax=6.

The primary order is 20 and its value degrees are `39-p`. The envelope
indices for `p=0,...,6` are `0,0,0,1,1,2,2`.

| p | Primary plane degree | Companion (order, value degree, plane degree, drop) | Fixed jets (s,a,r) | Maximum allocation |
|---|---:|---|---|---:|
| 0 | 25948 | (38,76,1095,0) | (1,1,0) | 947684113 |
| 1 | 24071 | (38,74,1042,2) | (32,23,8) | 1337846951 |
| 2 | 22287 | (38,72,989,2) | (29,21,8) | 1745194600 |
| 3 | 20595 | (38,70,939,2) | (28,20,8) | 2141155961 |
| 4 | 18989 | (39,71,888,2) | (27,19,6) | 2147227484 |
| 5 | 17473 | (40,71,841,2) | (24,17,4) | 2133702949 |
| 6 | 16037 | (40,68,795,2) | (23,16,3) | 2125531722 |

All **4,676** nonzero degree-allocation cases are checked. The binding case
is `p=4`, with one degree-35 nonlinear factor. At these agreement and core
thresholds the old interpolation charge needs companion plane degree 913;
the new certificate needs only 888. With `W=9799377139`, its proved total
logarithmic height budget drops from

    42268520126651390  to  41088504014187640,

saving **1,180,016,112,463,750**. `height_budget_gain` checks the comparison.
The intrinsic height formula remains `2AG+2Wm`, where
`A=(2b-2)W-b(b-1)d` and `G=(2b-2)m-b(b-1)`.

The stronger Gauss-graph and blow-up height inequalities remain written
geometry. In particular, `GaussPolarSectionHeights` proves the section
slope and arithmetic allocation, not the graph intersection bound itself.
This result does not close that formalization gap.

## Sharp certificate and next-error limitation

For the binding companion, the envelope is

    6 R_888(39-2m) + 412374 m <= 4101304 + 10256 m^2.

It is an optimal quadratic majorant for the available two ownership moments.
An exact certificate puts multiplicities `938042032`, `1773452490`, and
`509730950` at occupancies `1`, `2`, and `4`. They realize three times the
required site count and both moment bounds; the envelope is an equality
on all three occupancies. `binding_envelope_lower` shows that every
quadratic majorant, with arbitrary nonnegative coefficients and scale,
must pay at least this amount. `binding_envelope_attains` proves equality.
These are abstract ownership moments, not a realization by RS heads and
not an MCA counterexample.

At **530,085,877 errors** the selected degree-888 companion fails the rank
inequality. Degree 889 restores interpolation, but this fixed allocation
then costs **2,147,780,594**, above budget. `next_error_parameters` proves
both facts. Other surfaces, head constructions, or sharper geometry may
improve the cutoff; this is not an optimality claim for MCA or the method.

## Reproduction

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuadraticOwnershipSurface.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuadraticHassePopulation.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuadraticHasseQuarterSafety.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.QuadraticOwnershipSurface ArkLib.Research.ProximityGap.Frontier.QuadraticHassePopulation ArkLib.Research.ProximityGap.Frontier.QuadraticHasseQuarterSafety
python3 scripts/probes/probe_quadratic_hasse_quarter.py
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.SecondPrimeQuarterAnswer
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuarterAnswer.lean
```

The [exact replay](../../../scripts/probes/probe_quadratic_hasse_quarter.py)
checks all numerical hypotheses, including the increased head bound `J=41`.
It compares direct row/column sums with independent closed formulas and
checks every allocation with two price implementations in opposite orders.
It also checks 852 cubic defects, 15,625 ownership vectors, the height
comparison, the sharp moment certificate, and the next-error obstruction.
It uses integer and rational arithmetic only. Lean independently checks
the production arithmetic and all target theorem axioms.
