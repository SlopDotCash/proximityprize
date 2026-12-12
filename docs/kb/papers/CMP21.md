---
kind: paper
bibkey: CMP21
title: "Formalising a {Turing}-Complete Choreographic Language in {Coq}"
year: "2021"
bib_source: website/blueprint/src/references.bib
canonical_url: "https://doi.org/10.4230/LIPIcs.ITP.2021.15"
source_metadata: ../sources/CMP21/metadata.yml
status: seeded
---

# CMP21

## At A Glance

Cruz-Filipe, Montesi and Peressotti formalize a choreographic programming language in Coq.

## What ArkLib Uses From This Paper

The paper provides context for defining a choreography as a mathematical object with formal projections.

## Main ArkLib Touchpoints

[`ArkLib/Interactive/Choreo/Basic.lean`](../../../ArkLib/Interactive/Choreo/Basic.lean)

## Version Notes

The bibliography records the ITP 2021 proceedings version.

## Known Divergences From ArkLib

The Lean definition indexes a protocol by its statement, witness and message types.

## Open Formalization Gaps

The citation gives background. No equivalence between the Coq language and the Lean protocol type is claimed.

## Source Access

- Source metadata: [`../sources/CMP21/metadata.yml`](../sources/CMP21/metadata.yml)
- Public reference: [`website/blueprint/src/references.bib`](../../../website/blueprint/src/references.bib)
