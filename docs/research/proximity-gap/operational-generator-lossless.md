# Arbitrary generators are exactly interleaving-stable below line saturation

This result is kernel-checked on the canonical `CoreDefinitions.IsMCA` and
`mcaError` definitions. It removes the seed-count restriction from exact
interleaving invariance whenever the scalar affine-line error is below one.
The [conic example](conic-generator.md#the-module-example-in-lean) shows that
without this hypothesis a strict loss is possible.

## Statement

Let F be a finite field of order q, C an F-module code with arbitrary alphabet A,
and δ any real radius. If

    mcaError (AffineLineGenerator F) C δ < 1,

then for every generator G with a finite sampleable seed space S and finite
column type ℓ, and every **nonempty row type κ**, including infinite ones,

    mcaError G (C^⋈κ) δ = mcaError G C δ.

There is no restriction on |S| relative to q, no finite-alphabet hypothesis,
no minimum-distance assumption, and no list-size hypothesis. The generator
itself need not have error below one. The forward inequality also holds at
empty κ. Zero columns cause no bad events and are included without exception.

The main theorem is
`OperationalGeneratorLossless.mcaError_interleaved_eq_of_line_lt_one` in
[OperationalGeneratorLossless.lean](../../../ArkLib/Research/ProximityGap/Frontier/OperationalGeneratorLossless.lean).
The companion `mcaError_interleaved_eq_of_line_nonsaturated` replaces the
probability hypothesis by the exact statement that every scalar pair has at
least one nonbad shift. The two hypotheses are equivalent even for infinite
alphabets: for a finite uniform seed space of size N, absence of a fully bad
family gives the uniform bound `(N-1)/N` on the supremum. No attainment of the
supremum or finite enumeration of the alphabet is assumed.

## A stronger support-level theorem

At integer agreement threshold a, assume every scalar pair has a nonbad shift.
For every family U of finitely many rows, a single functional λ preserves
**joint decoder existence on every support T with |T| ≥ a**:

    (every projected column of λ·U admits a C-decoder on T)
      iff
    (every column of U admits a C^⋈κ-decoder on T).

This theorem, `exists_rowFunctional_preserves_projection`, does not need a
finite coordinate type or even a finite column type. When the column type is
finite, the same λ preserves all bad events simultaneously for **every**
generator on those columns, with the same witness supports. It depends on U,
C and the threshold, independently of the generator and its seed count.

The projection may introduce additional bad seeds. Error equality follows
from containment of the original bad seeds and the reverse embedding.

## Proof

For each admissible support T on which some interleaved column has no decoder,
let K_T be the subspace of row directions for which every projected column has
a C-decoder on T. The canonical library constructs this as
`Code.goodRowFunctionals`. It is proper, since a failing row provides a
coordinate functional outside it.

For any two row directions b,c, form the two row sums and regard their columns
as an ℓ-fold interleaved pair over C. The existing small-seed transfer applies
to this affine-line generator because its seed space has exactly q elements.
Thus this interleaved pair has some nonbad scalar z. If b+zc belongs to K_T,
the generated pair word has a decoder on T. Nonbadness forces both pair inputs
to have decoders on that same T, so both b and c belong to K_T.

The existing `OperationalLosslessLift.exists_escape_of_pair_escape` now gives
one λ outside **all** K_T, regardless of how many there are. Projecting a
bad seed's original decoded combination preserves its decoder by linearity. The choice of
λ outside K_T preserves witness-local nonjointness. The support cardinality
is unchanged. For arbitrary row types, first restrict to a finite collection
of failing rows, one per bad seed. The reverse inequality repeats each scalar
row in the nonempty interleaving.

This argument uses the original operational witness-local nonjointness. It
never substitutes a global nonjointness condition or drops supports where a
pair admits joint decoders.

## Exact agreement and the Jo26 interface

`encard_projectionBad_interleaved_le_of_line_nonsaturated` and
`uniformExactAgreement_interleaved_of_line_nonsaturated` transfer scalar
exceptional-count bounds without the previous alternative `|S| ≤ q` or
`e < q`. These results allow arbitrary seed and row types. The exceptional
bound e is finite. The exact-agreement conclusion retains the canonical
`DeterminedByAgreement C a` hypothesis. The counting conclusion does not need it.

[OperationalGeneratorJo26.lean](../../../ArkLib/Research/ProximityGap/Frontier/OperationalGeneratorJo26.lean)
identifies `Jo26Gen.genMCAEvent` with canonical `IsMCA` and `epsMCAGen` with
`mcaError`, including the NNReal truncation at radii above one. Neither bridge
requires a finite alphabet or nonempty coordinate type. It exports the exact
interleaving result with the canonical line hypothesis, the legacy pair-generator
hypothesis, and the traditional `epsMCA < 1` hypothesis. Only the last wrapper
inherits the existing legacy bridge's finite-alphabet assumptions.

## Production application

[OperationalGeneratorProduction](../../../ArkLib/Research/ProximityGap/Frontier/OperationalGeneratorProduction.lean)
applies the result to the four certificates in
[McaProjectionProduction](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionProduction.lean).
The [absolute count](field-size-projection.md) extends the conclusion to
every finite field of characteristic at least the dimension and order
above $\lfloor P_{\rm BLS}/2^{128}\rfloor$. On every injective grid of
length $2^{30}$, interleaving preserves the exact error of each generator
through the following error counts.

| Rate | Errors through which equality holds |
|---|---:|
| 1/2 | 334,447,656 |
| 1/4 | 576,430,941 |
| 1/8 | 739,320,306 |
| 1/16 | 847,967,370 |

These are sufficient radii inherited from scalar line estimates.
The error of another generator at those radii could be larger than
the scalar line error.

## Reproduction

After warming the checkout, build the operational and Jo26 interfaces with

```sh
scripts/lake-locked.sh build \
  ArkLib.Research.ProximityGap.Frontier.OperationalGeneratorJo26 \
  ArkLib.Research.ProximityGap.Frontier.OperationalGeneratorProduction \
  ArkLib.Research.ProximityGap.Frontier.ConicGeneratorOperational \
  ArkLib.Research.ProximityGap.Frontier.ConicGeneratorBoundary
```

The source files include axiom reports for both probability interfaces.
The proof determines no new scalar Reed–Solomon threshold.
