# Exact elimination for the two-product graph

[DerivativeProductElimination.lean](../../../ArkLib/Research/ProximityGap/Frontier/DerivativeProductElimination.lean)
adds exact graph elimination to the frozen
[derivative flow](derivative-product-flow.md). It proves an explicit normal
form for the actual recurrence. The mixed-volume count and the written
344,548,886 first-failure floor still need a formal proof.

## The graph, including its boundary

Over a commutative ring R, write

```
I = (N+S*r, b-r*F, c-r*K) ⊂ R[r,b,c].
```

For any polynomial P of auxiliary total degree at most d, define

```
clear_d(P) = sum_e coeff(P,e) * S^(d-|e|)
                      * (-N)^e_r * (-N*F)^e_b * (-N*K)^e_c.
```

`graph_clear` proves

```
S^d P - clear_d(P) ∈ I.
```

No nonzero-separant or domain assumption is required for this congruence.
For a coefficient domain with `S ≠ 0`, `fraction_saturation` proves

```
(∃d, S^d P ∈ I) ↔ P(-N/S, -N*F/S, -N*K/S) = 0
```

in the actual fraction field. `regular_zero_iff_mem` proves that any supplied
degree bound d already suffices; the exponent is not merely existential.
The resulting saturated ideal is prime and intersects the base ring in
zero. Thus polynomial nonvanishing on this regular graph has an exact
algebraic test.

When S is a unit, `unitGraphEquiv` constructs the algebra isomorphism

```
R[r,b,c] / I ≃ₐ[R] R.
```

This theorem permits nilpotents in R. It applies after passing to a base
component and inverting S, and neither F nor K must be nonzero. The graph
extension therefore preserves the base coordinate ring on that open.
It does not prove that an additional terminal equation is a proper cut.

Saturation cannot be dropped: for `S=x,N=F=K=0`, the ideal is
`(x*r,b,c)`. Here `r` is not in the ideal, whereas `x*r` is. The extra
component at `x=0` disappears on the regular open. If `S=N=0`, the three
equations leave r free, so the unit-chart isomorphism has no unrestricted
extension across that boundary.

## Applying elimination to the actual flow

The variables remain `(x,u0,u1,u2,u3,r,b,c,z)`, with the definitions
`S=M_3`, `N=D0 M`, `F=M_33`, and `K=M_333` from `DerivativeProductFlow`.
Suppose only that M is independent of the three auxiliary variables.

`Actual.ordinary_aux_degree` proves that the actual recurrence numerator
`P_i=iterated M i` has ordinary auxiliary degree at most **i+1**. This is
separate from, and compatible with, the sharper mixed support bound
`3*rExponent+bExponent+2*cExponent ≤ i+3` in the flow module.

`Actual.normal` clears only the auxiliary coordinates. The site, scalar,
and original jets are retained as polynomial variables. Lean proves:

- `normal_base`: the normal form has no auxiliary-variable dependence.
- `iterated_normal_congruence`: `S^(i+1)*P_i-normal_i` belongs to the
  **original nine-variable graph ideal**.
- `normal_derivative`: on every actual differential-algebra solution,
  `eval(normal_i)=eval(S)^(2*i+1) * δ^i(r)`.

The last identity is valid over every commutative differential algebra,
including singular trajectories. It uses the previous actual derivative
identity and the proved graph-ideal congruence. It introduces no generic
rank, separability, or geometric counting hypothesis.

This gives a concrete base-ring representative for testing whether a
terminal numerator vanishes identically on a component. It does not by
itself show the representative is nonzero there. For example, `M=x+u3`
has a regular graph on which every positive derivative of r vanishes.
The rank/persistence argument must still exclude such terminal behaviour
in the relevant strict-contact family.

## Validation and remaining work

```sh
# Only if the flow import is missing:
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.DerivativeProductFlow
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DerivativeProductElimination.lean
python3 -B scripts/probes/probe_derivative_product_elimination.py
```

The [symbolic replay](../../../scripts/probes/probe_derivative_product_elimination.py)
checks ordinary auxiliary degrees, denominator-cleared normal forms, and
rational derivative identities through order ten for the quartic witness
and through order three for a mixed equation. Independent Groebner reductions
check original-ring ideal membership through order two. Boundary cases
include zero product partials, the extra component at S=0, and an identically
vanishing terminal test. All arithmetic is exact. The finite replay is a
diagnostic; the universal statements are Lean proofs.

All printed axioms are among `propext`, `Classical.choice`, and `Quot.sound`.
The unfinished steps for the written threshold remain: the actual third-order
nonrectangular interpolation and companion sections, proper terminal cuts
from strict contact and persistence, the mixed-volume/boundary charges,
and their assembly into MCA. The separate
[half-rate graded-row result](half-graded-mca.md) supplies the new end-to-end
operational improvement this round.
