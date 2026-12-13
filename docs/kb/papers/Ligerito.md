---
kind: paper
bibkey: Ligerito
title: "Ligerito: A Small and Concretely Fast Polynomial Commitment Scheme"
year: "2025"
bib_source: website/blueprint/src/references.bib
canonical_url: "https://eprint.iacr.org/2025/1187"
source_metadata: ../sources/Ligerito/metadata.yml
status: seeded
---

# Ligerito

## At A Glance

Novakovic and Angeris describe a polynomial commitment scheme that uses
recursive folding of interleaved codewords.

## What ArkLib Uses From This Paper

The lane-code abstraction describes one level of the folding operation.
`Whir.lanes` uses the low bits of the message index to choose a lane.
`foldColumn_levelWord` shows that each folded column encodes the folded
message at the same position.

## Main ArkLib Touchpoints

[`ArkLib/ProofSystem/Whir/EvaluableCode.lean`](../../../ArkLib/ProofSystem/Whir/EvaluableCode.lean)

## Version Notes

The bibliography points to ePrint 2025/1187.

## Known Divergences From ArkLib

Ligerito uses the folding recursion without WHIR's out-of-domain samples.

## Open Formalization Gaps

The lane identity alone leaves the commitment, query protocol and
end-to-end security of a Ligerito implementation to be proved.

## Source Access

- Source metadata: [`../sources/Ligerito/metadata.yml`](../sources/Ligerito/metadata.yml)
- Public reference: [`website/blueprint/src/references.bib`](../../../website/blueprint/src/references.bib)
