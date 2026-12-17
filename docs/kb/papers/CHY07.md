---
kind: paper
bibkey: CHY07
title: "Structured Communication-Centred Programming for Web Services"
year: "2007"
bib_source: website/blueprint/src/references.bib
canonical_url: "https://doi.org/10.1007/978-3-540-71316-6_2"
source_metadata: ../sources/CHY07/metadata.yml
status: seeded
---

# CHY07

## At A Glance

Carbone, Honda and Yoshida describe communication from the viewpoint of a whole protocol.

## What ArkLib Uses From This Paper

Endpoint projection gives each participant a local program consistent with the order of messages in a shared script.

## Main ArkLib Touchpoints

[`ArkLib/Interactive/Choreo/Public.lean`](../../../ArkLib/Interactive/Choreo/Public.lean)

## Version Notes

The bibliography records the ESOP 2007 proceedings version.

## Known Divergences From ArkLib

ArkLib specializes the idea to a prover and a verifier with explicit access to oracles.

## Open Formalization Gaps

This reference supplies the programming model. The security claims for each protocol require their own proofs.

## Source Access

- Source metadata: [`../sources/CHY07/metadata.yml`](../sources/CHY07/metadata.yml)
- Public reference: [`website/blueprint/src/references.bib`](../../../website/blueprint/src/references.bib)
