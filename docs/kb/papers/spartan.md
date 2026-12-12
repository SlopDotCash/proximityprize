---
kind: paper
bibkey: spartan
title: "Spartan: Efficient and general-purpose zkSNARKs without trusted setup"
year: "2020"
bib_source: website/blueprint/src/references.bib
source_metadata: ../sources/spartan/metadata.yml
status: seeded
---

# spartan

## At A Glance

Setty reduces the verification of a rank-one constraint system to polynomial checks.

## What ArkLib Uses From This Paper

The protocol checks the weighted row residual, batches three row values and runs a second sum-check before querying the matrix and witness oracles.

## Main ArkLib Touchpoints

[`ArkLib/ProofSystem/Spartan/Protocol.lean`](../../../ArkLib/ProofSystem/Spartan/Protocol.lean)

## Version Notes

The bibliography records the 2020 conference publication. The batching module cites lemma numbers from the full version at ePrint 2019/550.

## Known Divergences From ArkLib

ArkLib presents the interactive reduction as one protocol block with seven stages.

## Open Formalization Gaps

The interactive block alone does not establish security for an arbitrary noninteractive compiler or commitment scheme.

## Source Access

- Source metadata: [`../sources/spartan/metadata.yml`](../sources/spartan/metadata.yml)
- Public reference: [`website/blueprint/src/references.bib`](../../../website/blueprint/src/references.bib)
