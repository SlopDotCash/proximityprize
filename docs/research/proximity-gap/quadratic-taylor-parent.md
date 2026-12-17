# A common quadratic parent beats support matching

The normalized second-order Taylor substitution sends
`(u,v,w)` to `(V-B+E,V,B)`. The quadratic

$$
q=u(v+w)-v^2
\quad\longmapsto\quad E(V+B)-B^2
$$

has output weight at least two for weights `(V,B,E)=(0,1,2)`.
Thus `w^i q^j` has output weight at least `i+2j`, over every field,
including characteristics two and three. Multiplication by this nonzero
polynomial is injective. Several source rectangles can therefore share one
residual coefficient system; charging them independently loses this saving.

For a finite source monomial set `S` and homogeneous residual set `U` of
degree `d`, suppose every `w^i q^j U` monomial multiple is supported in `S`.
The rank of substitution followed by keeping weights below `c` satisfies

$$
\operatorname{rank}(T|_S)+|U|
 \le |S|+\#\{(b,e):b+e\le d,\ b+2e<c-i-2j\}.
$$

Negative cutoffs mean zero output coefficients. The argument uses
rank-nullity and the inclusion of the residual kernel in the source kernel.
It does not assume that Taylor entries with permitted support are independent.

## Checked Lean statements

- [QuadraticTaylorParent](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticTaylorParent.lean)
  proves the abstract injective-parent rank inequality, the quadratic identity,
  weighted orders, truncation compatibility, and the arbitrary nonzero-parent
  rank bound. It also proves the original unscaled identity
  `Y0*Y1 + X*Y0*Y2 - X*Y1^2` maps at the origin to
  `T*E*V + T^2*E*B - T^3*B^2`, of contact order at least three.
- [QuadraticParentFinite](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticParentFinite.lean)
  proves the displayed finite bound, conditional only on its explicit finite
  support containment and homogeneous-degree premises.
- [TaylorBlockNormalization](../../../ArkLib/Research/ProximityGap/Frontier/TaylorBlockNormalization.lean)
  proves that erasing `T` preserves the relevant coefficient on a fixed
  complementary-weight slice, and identifies actual source coefficients with
  the normalized substitution. Erasing `T` without that slice hypothesis
  would not preserve coefficients.
- [TaylorRankAssembly](../../../ArkLib/Research/ProximityGap/Frontier/TaylorRankAssembly.lean)
  proves rank subadditivity for possibly overlapping supported-row covers,
  the bound from a common linear representation of columns, and the bound
  for coefficient extraction after a polynomial map.

All these statements are kernel checked using only `propext`,
`Classical.choice`, and `Quot.sound`. The [application to all four rates](taylor-parent-mca.md)
discharges the support hypotheses for explicit production blocks.

## An explicit obstruction to support-only optimality

Use the existing quarter-rate profile, `W=26`, `m=42`,
`fs=[26,24,22,20,18,16,14,12,9,7,5,2]`, and block `(t,z)=(28,16)`.
Its source columns are `(a,b)` with `a+b<=28`, `10<=a+2b<=26`,
`a<=fs[b]`. Output rows `(B,E)` have total degree 28 and
`0<=B+2E<24`. There are 157 columns. The maximum matching in its
nonzero pattern has size **156**, certified by a matching and vertex cover.
For parent `q^4`, there are **79** admissible residual monomials of degree
20 and **72** remaining output coefficients below weight 16. Consequently
its actual rank is **at most 150 over every field**. Exact elimination
modulo 101 returns 150, so it also has rank exactly 150 over the rationals.
The latter lower bound is not a claim about every finite characteristic.

The [standard-library replay](../../../scripts/probes/probe_quadratic_taylor_parent.py)
independently expands each selected parent multiple, checks support
containment over the integers, verifies the matching/cover witnesses and
checks the count by enumeration. Coefficient reduction can remove terms,
so these integer containment certificates are valid in all characteristics.
Boundary tests include empty and nonmonotone shapes, zero and impossible
degrees, zero parent powers, truncated thresholds, and exact matrix ranks
in characteristics 2, 3 and 101. Tiny-field tests are checks, not the basis
of the characteristic-independent proof.

## Four-profile replay and limits

Applying the correction to the [positive-jet profiles](positive-jet-covers.md) gives the following arithmetic checks.

| Rate | Previous rank sum | Parent rank sum | Improved blocks | Arithmetic candidate safe errors | Candidate gain |
|---|---:|---:|---:|---:|---:|
| 1/2 | 66,036 | 66,006 | 18 | 334,589,256 | 141,600 |
| 1/4 | 100,008 | 99,940 | 26 | 576,573,703 | 142,762 |
| 1/8 | 111,434 | 111,419 | 9 | 739,339,313 | 19,007 |
| 1/16 | 137,477 | 137,477 | 0 | 847,967,370 | 0 |

The replay reuses the existing exact height and exceptional-charge formulas,
checks the BLS budget, and checks that one more error fails that arithmetic
certificate. The table records the original support search. See
[the quadratic proof](taylor-parent-mca.md) and [the cubic improvement](cubic-parent-mca.md)
for operational bounds on the resulting profiles. The local algebra has
no field-size restriction. The production applications require primes
at least the BLS scalar prime, excluding both smaller benchmark primes.

## Reproduction

Run the following commands from the repository root.
```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.TaylorRankAssembly
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuadraticTaylorParent.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuadraticParentFinite.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorBlockNormalization.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorRankAssembly.lean
python3 scripts/probes/probe_quadratic_taylor_parent.py
```

Every Lean source prints its principal theorem axioms.
