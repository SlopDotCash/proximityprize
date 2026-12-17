# Supported products give a general third-contact rank bound

The seven-parent product bound is now proved in Lean for the **actual
truncated Taylor map on every homogeneous band with a joint high-jet cap**.
The proof constructs its kernel polynomials. It no longer requires a table
of independent kernels for each block.

This is a formalization of the written product argument in
[third-joint-kernel-basis.md](third-joint-kernel-basis.md), using the numerical
optimum already proved in
[third-joint-contact-density.md](third-joint-contact-density.md).
It is not a new numerical rank formula or a new MCA or list cutoff.

## Statement

Let `F` be any field, including characteristic two or three. For arbitrary
natural numbers `t, lo, W, K, c`, let `S` consist of exponents
`e = (s,i,j,l)` satisfying

```
s+i+j+l = t
lo ≤ i+2j+3l ≤ W
j+l ≤ K.
```

The source is the `F`-span of precisely these monomials. Substitute

```
(u,v,w,z) ↦ (V-B+C-E, V, B, C)
```

and retain output monomials of weight strictly below `c`, with weights
`(0,1,2,3)` on `(V,B,C,E)`. Write

```
b = W-(i+2j+3l),  q = K-(j+l)
g = min(3s, 3b, b+i+j, floor((6b+3i)/4),
        s+2q, b+2q, b+q+floor(i/2)).
```

Then the image dimension is at most

```
#{e ∈ S : j+2l+g < c}.
```

All bounds and truncations have the displayed weak or strict endpoints.
The theorem includes empty bands, zero caps and zero cutoff. It asserts an
upper bound, not equality. It imposes no assumption about a received word,
chosen kernels, characteristic-zero rank, or geometric components.

[ThirdJointProductRank.rank_bound](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointProductRank.lean)
is the support-set version; `rank_le_bound` uses a directly enumerable
triple count. `block156` obtains rank at most 156 for
`(t,lo,W,K,c)=(16,10,18,5,16)` from the formula. This recovers the earlier
168-column example without importing its twelve-vector certificate.

## Why the vectors exist and are independent

Order source monomials by the lexicographic key
`(i+2j+3l,j,l)`. This key is injective at fixed total degree and is additive.
Normalize each of the seven existing parents to have initial coefficient
one. Their initial monomials, extra weight, extra joint-cap cost, and
contact gains are

| Parent | Initial monomial | Weight cost | Joint cost | Contact gain |
|---|---|---:|---:|---:|
| `u-v` | `u` | 1 | 0 | 1 |
| `u-v+w` | `u` | 2 | 1 | 2 |
| `u-v+w-z` | `u` | 3 | 1 | 3 |
| `uv+uw-v²` | `uv` | 1 | 1 | 2 |
| `-uz+uv+vw-v²` | `uv` | 2 | 1 | 3 |
| `(u-v)(w+z)+w²` | `uw` | 2 | 1 | 3 |
| `-u²z-u²w+2uvw+uv²-v³` | `uv²` | 1 | 1 | 3 |

The last gain in the `uw` row is additional to its one unit of base
contact: that parent has contact at least four. Normalizing signs changes
neither support nor contact.

[ThirdJointProductWitness](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointProductWitness.lean)
checks the integral substitution identities. Its `Witness.mul` theorem
preserves four support facts: total degree, minimum and maximum derivative
index, and maximum joint exponent. It also preserves the strict unit
initial term and adds contact orders. `realize` turns every constructor of
`ThirdJointContactGain.Attains` into multiplication by an actual parent.
The leaf is the remaining monomial. `optimal_witness` therefore realizes
the proved optimum for every exponent and every pair of slacks.

For each `e∈S`, choose that witness. Its support stays in `S`, including
the lower index bound. For pivots with `j+2l+g≥c`, it lies in the kernel of
the actual truncation. The unit initial terms are distinct, so those
polynomials are linearly independent over every field. Rank-nullity gives
the bound. No determinant or numerical elimination is used in Lean.

## Validation and scope

Run from the repository root:

```
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirdJointInitialRank ArkLib.Research.ProximityGap.Frontier.ThirdJointContactGain
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointProductWitness.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirdJointProductWitness
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointProductRank.lean
python3 -B scripts/probes/probe_third_joint_product_rank.py
```

Every printed Lean theorem uses only `propext`, `Classical.choice`, and
`Quot.sound`. The independent replay reads the seven input tables, builds
their images by multinomial expansion, and maximizes products by a finite
resource recurrence. It checks 3,125 integral product certificates and
1,981 bands by exact matrix ranks over the rationals and fields of
characteristics 2, 3 and 65,537. These finite checks validate the replay;
the all-field and all-parameter theorem is the Lean proof.

The separate cap on the last jet is **not** present in this statement.
Intersecting this source with an arbitrary last-jet cap need not preserve
the constructed witnesses. The counterexample in
[third-joint-contact-density.md](third-joint-contact-density.md) still
applies. In particular this theorem does not yet certify the eleven-term
two-cap formula or the full production density calculation from that note.

[Graded interpolation](third-joint-grade-interpolation.md) applies the
single-cap theorem to the canonical local matrix and proves the associated
scalar list bound. The separate two-cap calculation above remains open.
