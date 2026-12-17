---
kind: paper
bibkey: Gruen24
title: "Some Improvements for the {PIOP} for {ZeroCheck}"
year: "2024"
bib_source: website/blueprint/src/references.bib
canonical_url: "https://eprint.iacr.org/2024/108"
source_metadata: ../sources/Gruen24/metadata.yml
status: seeded
---

# Gruen24

## At A Glance

Gruen factors the equality weight out of the round polynomial in a Boolean zero-check.

## What ArkLib Uses From This Paper

The verifier recombines the two endpoint values with weights 1 − τ and τ. The round polynomial can then keep the degree bound of the unweighted summand.

## Main ArkLib Touchpoints

[`ArkLib/ProofSystem/Sumcheck/EqFactored.lean`](../../../ArkLib/ProofSystem/Sumcheck/EqFactored.lean)

## Version Notes

The bibliography points to ePrint 2024/108.

## Known Divergences From ArkLib

ArkLib expresses this rule through a weighted summand and a vector of remaining coordinates.

## Open Formalization Gaps

The round error depends on the degree and the sampling domain. An application still has to instantiate those parameters.

## Source Access

- Source metadata: [`../sources/Gruen24/metadata.yml`](../sources/Gruen24/metadata.yml)
- Public reference: [`website/blueprint/src/references.bib`](../../../website/blueprint/src/references.bib)
