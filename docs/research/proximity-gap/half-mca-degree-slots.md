# One further checked half-rate MCA error from the location-degree slots

At length `2^30`, dimension `2^29`, tolerance `2^-128`, and every prime
`p ≥ P_BLS`, the new closed safe error count is **332,964,310**, on every
injective grid and at every positive interleaving width. This improves
`ExactHalfSlots.safety` by one error.

For each smooth domain in the sponsor range `P_BLS ≤ p < 2^256`,
`HalfMcaDegreeSlots.production` states that `RankReview.mcaAnswer` is
`some e` with

```
332964311 ≤ e.val ≤ 520093680.
```

The upper endpoint is the existing `McaPoleFailure.production_all` result.
Neither endpoint is asserted to be exact. The two smaller named-prime benchmarks are outside this range. The written
344,548,886 first-failure floor from two derivative products remains a
separate result whose geometric assembly is outside Lean.

## The recovered slots

At total jet degree `t` and derivative exponent `b`, the canonical
first-order support allows `m*A + b - (k-1)*t` location coefficients.
The earlier production comparison retained only `m*A-k*t`. Set
`w = min(t,M)`. When `(k-1)*v ≤ m*A`, summing the actual support gives

```
Σ[t=0..v] ((w+1)*(m*A-(k-1)*t) + w*(w+1)/2)*(H+1-t).
```

`exactColumns_eq` proves equality with the library's shifted-height count.
`exact_slots` connects this count and the existing tent rank bound to the
primitive first-order certificate constructor, without a rank hypothesis.
The correction retains `t+b` additional location coefficients per column
family. It does not change the differential equation or its recovery theorem.

The production parameters are

| Parameter | Value |
|---|---:|
| Agreements `A` | 740,777,514 |
| Multiplicity `m` | 51,944 |
| Derivative cap `M` | 16,107 |
| Total jet cap `v` | 71,672 |
| Scalar height `H` | 1,390,811,768 |
| Strict scalar surplus | 61,775,447,661,395,851 |

The existing squarefree-envelope upper charge is exactly

```
5538562858384922492058888015285678785442937298410232 / 35967043546009
```

and is below the integer BLS budget
`154095187621958656428822154526901524485`. Lean checks the numerical
inequalities by telescoping polynomial differences and rational normalization.
The proof follows the summation technique in `HalfMcaSlots`, with multiplier
24 to accommodate the triangular source correction.

The probe independently checks direct summation against finite differences.
For the same `(A,m,M,v)`, the earlier coarse columns need height
1,391,782,880, whose charge exceeds the budget. At one fewer agreement,
the new count's minimum height also exceeds the budget **for this fixed
profile**. Neither check excludes other profiles or support shapes.

## Replay and scope


- [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/HalfMcaDegreeSlots.lean)
- [Exact arithmetic verifier and bounded search](../../../scripts/probes/probe_half_mca_degree_slots.py)

```
python3 -B scripts/probes/probe_half_mca_degree_slots.py
python3 -B scripts/probes/probe_half_mca_degree_slots.py --search
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/HalfMcaDegreeSlots.lean
```

The optional search examines 45,015 profiles in its explicitly bounded
integer range. The global optimum is unknown.
The production proof has no unproved geometric, rank, or arithmetic premise.
`interleaved_safety` handles every positive width. Smoothness is required only
for the failure witness used in `production`. The true threshold remains open.
