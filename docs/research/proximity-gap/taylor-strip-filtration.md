# A sharp strip obstruction for Taylor pivots

The [kernel theorem](../../../ArkLib/Research/ProximityGap/Frontier/TaylorStripKernel.lean)
applies to every homogeneous polynomial over every field. Let `P(u,v,w)` have
homogeneous degree `t`, with every source monomial $u^{t-a-b}v^a w^b$ of
derivative weight `a+2b` in `[lo,W]`. Set

$$
T(P)=P(V-B+E,V,B),\qquad \mathrm{wt}(V,B,E)=(0,1,2).
$$

If `T(P)` has weighted order at least `m`, every monomial of `P` has

$$
b\geq \max(0,m-2(W-lo)).
$$

Thus a nonzero pivot of top-jet degree at most `e` necessarily satisfies
`m <= e+2(W-lo)`. Increasing its homogeneous degree alone cannot defeat
this bound. The result allows holes and irregular source supports.

## Formal statements

`TaylorStripFiltration.shift_order_le_span` proves that translating a
nonzero univariate polynomial by one creates contact at most its exponent
span. It factors out the smallest power of the variable; after translation
that factor is a unit at zero. The remaining degree bounds the contact.
Using coefficients makes this argument valid even in small characteristic.

`triangular_first` proves that the first nonzero top-jet layer is isolated
by `u=1+E-B,w=B`. `kernel_divisibility` allows a separate span bound `d_i`
in each layer and forces a common `w^s` factor whenever
`i+2d_i<m` for every `i<s`. `eq_zero_of_layer_cost` gives injectivity when
this covers all layers.

`TaylorStripKernel.commute` connects that calculation to the existing
normalized Taylor map. Homogeneity makes setting `v=1` injective on the
source coefficients. `homogeneous_kernel_support`, `strip_kernel_reduction`
and `pivot_cost` prove the claims above for the actual three-variable map.
Their printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

The sharper first-layer inequality is `m <= i+2d_i`, where `i` is the
smallest top-jet exponent and `d_i` is that layer's actual exponent span.
The quadratic `q=u(v+w)-v^2` and cubic `c=u^2w+uv^2-v^3` both attain it:
`w^i q^d` and `w^i c^d` have source strip width `d` and output order
`i+2d`, in every characteristic. Their bottom layers both equal
`(u-1)^d` after setting `v=1`. The existing parent identities
provide the matching lower order; the first-layer theorem supplies the
upper order. The new replay also checks these sharp boundaries directly.

## Exact verification

Run these checks from the repository root with `python-flint` installed.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorStripFiltration.lean
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.TaylorStripFiltration
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorStripKernel.lean
python3 scripts/probes/probe_taylor_strip_filtration.py --production
```

The probe checks all 64 degree-two support subsets, seven contact cutoffs,
and four characteristics, plus 1,000 seeded larger supports in each of
characteristics 2, 3, 5, and 101: 5,792 exact kernel tests. It includes
empty supports, zero cutoffs, singleton strips, holes, cutoffs beyond the
whole output degree, and degrees at least the characteristic. Another 192
checks verify sharp quadratic/cubic boundaries.

For each matrix it checks the stronger statement
`rank(full)=number of forced columns+rank(remaining columns)`.
The optional production run uses the four [cubic profiles](cubic-parent-mca.md), verifies that omitted lower output rows vanish identically,
and checks every block over `F_(2^61-1)`. Finite-field elimination is a
regression test; the field-uniform claim comes from Lean. All 26,351
production blocks passed, reproducing the four rank totals below.

| Rate | Rank total | Forced independent columns | Full-column blocks |
|---|---:|---:|---:|
| 1/2 | 75,223 | 32,051 | 888 |
| 1/4 | 92,004 | 38,484 | 847 |
| 1/8 | 112,034 | 44,427 | 929 |
| 1/16 | 138,743 | 51,298 | 1,048 |

Column counts are summed over displacement blocks; they are not MCA gains.

## Implication for future rank bounds

The [full matrix replay](../../../scripts/probes/probe_cubic_parent_mca.py)
attains the proved rank upper bound over the prime field of order
$2^{61}-1$ on every one of these blocks. One field attaining that bound
rules out a smaller uniform upper bound on the same blocks. Changing the
source supports or restricting the field can change that conclusion.
The strip theorem itself leaves all operational thresholds unchanged.
