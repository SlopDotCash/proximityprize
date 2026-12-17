# Operational MCA bounds from a common quadratic Taylor parent

The new four-rate closed safe counts are **334,623,516**, **576,664,415**,
**739,341,054**, and **847,967,370**. The first three improve the
[positive-jet cover theorem](positive-jet-covers.md) by 175,860, 233,474,
and 20,748 errors. The sixteenth-rate count is retained.

The statements in [TaylorParentMca.lean](../../../ArkLib/Research/ProximityGap/Frontier/TaylorParentMca.lean)
use length `2^30`, tolerance `2^-128`, and rates `1/2,1/4,1/8,1/16` in
that order. `safety` covers every injective grid over every prime at
least the BLS scalar prime. `all_width` extends this to every positive
interleaving width. `production` bounds the operational first failing
count on every supplied smooth domain when additionally `p < 2^256`:

| Rate | First failure at least | At most |
|---|---:|---:|
| 1/2 | 334,623,517 | 520,093,680 |
| 1/4 | 576,664,416 | 792,723,457 |
| 1/8 | 739,341,055 | 926,941,185 |
| 1/16 | 847,967,371 | 1,000,341,505 |

The upper endpoints come from earlier witnesses. The two smaller benchmark
primes fall outside the field range. The [cubic calculation](cubic-parent-mca.md)
gives a further improvement at all four rates.

## From source containment to the prize

The [quadratic rank lemma](quadratic-taylor-parent.md) proved the common-parent
rank inequality and coefficient normalization, but left source containment
as a premise. This argument proves the containment and connects the rank bound
to the actual constraint matrices and the operational MCA theorem.

Use normalized source variables `(u,v,w)` and output variables `(V,B,E)`.
Under `(u,v,w) = (V-B+E,V,B)`, the conic

```
q = u(v+w)-v²
```

becomes `E(V+B)-B²`. For the parent `w^i q^j`, every source monomial with
exponent `(r,a,b)` satisfies

```
r+a+b = i+2j,    i ≤ b ≤ i+j,
2i+j ≤ a+2b ≤ 2i+2j.
```

These inequalities are proved by induction on the polynomial support over
every field, including characteristics two and three. The output has contact
weight at least `i+2j`, with weights `(0,1,2)` on `(V,B,E)`.

For a block of total degree `t`, derivative interval `[lo,W]`, top exponent
at most `e`, and first-jet caps `f(b)`, choose residual monomials
`u^(t-i-2j-a-b) v^a w^b` satisfying

```
a+b+i+2j ≤ t,                 b+i+j ≤ e,
lo ≤ a+2b+2i+j,               a+2b+2i+2j ≤ W,
a+2(j-s) ≤ f(b+i+s)           for every 0 ≤ s ≤ j.
```

The support envelope proves that every parent multiple lies in the source
block. Multiplication by the nonzero parent is injective. The common-parent
rank inequality therefore gives

```
rank ≤ |source| - |residual| + countBelow(t-i-2j, hi-i-2j).
```

Here `hi` is the output contact cutoff and natural subtraction is used in
the Lean formula. Empty residual sets and impossible degree bounds are
included. Each residual system is paid once for the entire parent subspace.
The block may instead use its rectangular row/column cover when that is
smaller.

[TaylorParentSupport](../../../ArkLib/Research/ProximityGap/Frontier/TaylorParentSupport.lean)
proves the envelope and containment.
[TaylorParentBlocks](../../../ArkLib/Research/ProximityGap/Frontier/TaylorParentBlocks.lean)
bounds the normalized matrices.
[TaylorParentGrade](../../../ArkLib/Research/ProximityGap/Frontier/TaylorParentGrade.lean)
transfers those bounds to the actual local matrices. Its proof checks both
the complementary weight needed for coefficient normalization and the zero
columns outside the displacement. Row restrictions then sum the ranks.
[TaylorParentCertificate](../../../ArkLib/Research/ProximityGap/Frontier/TaylorParentCertificate.lean)
and [TaylorParentSlots](../../../ArkLib/Research/ProximityGap/Frontier/TaylorParentSlots.lean)
carry the result through primitive interpolation, exact location slots,
class caps, and specialization. The final recovery theorem uses the existing
mixed separant charge and correlated-pair recovery theorem.

## Exact checks

The [standard-library replay](../../../scripts/probes/probe_taylor_parent_mca.py)
checks all 26,165 blocks. It independently enumerates source and output
monomials, checks matching and vertex-cover witnesses of equal size, expands
every selected parent over the integers, and checks every residual multiple
against the actual source set. The 75 parent blocks save 46, 123, and 18 rank
units on the three new profiles; none is used at rate 1/16.

One new quarter-rate block has `(t,z,W,m)=(29,14,25,41)`. It has 143 source
columns and a support matching of size 143. The parent `q^5` has 57 selected
residual monomials and 49 possible residual output coefficients, proving
rank at most 135 over every field.
[TaylorParentStrictBlock.rank_le_135](../../../ArkLib/Research/ProximityGap/Frontier/TaylorParentStrictBlock.lean)
checks that concrete ceiling and all three dimensions in Lean. Exact
elimination over `F_101` gives 135.
The field-uniform upper bound comes from the proved parent argument; the
small-field calculation only checks sharpness in that field. The matching
is a lower bound for unrestricted matrices with this support, not a lower
bound for the Taylor matrix.

The resulting interpolation heights are 1138, 1454, 1936, and 2293. The
replay checks the exact source dimension, scalar row charge, separant
charge, and adjacent agreement at every rate. Reducing `A` by one fails
at the same profile. Reducing `H` by one fails interpolation. Removing the
parent savings at the first three profiles violates the exception budget.
These tests do not assert optimality over other profiles or methods.

Reproduce from the repository root, after building missing imports with
the locked targeted build command:

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.TaylorParentSlots
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorParentSupport.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorParentBlocks.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorParentGrade.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorParentCertificate.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorParentSlots.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorParentMca.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorParentStrictBlock.lean
python3 scripts/probes/probe_taylor_parent_mca.py
```

The proof uses the quadratic parent and normalization modules and
the previously published interpolation and recovery substrate. It adds no
admission, field-specific rank assumption, or compiler-trusted arithmetic.
All principal theorems include `#print axioms`; only `propext`,
`Classical.choice`, and `Quot.sound` are permitted. The large production
inequalities are evaluated in the Lean kernel.
