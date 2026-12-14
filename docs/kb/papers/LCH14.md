---
kind: paper
bibkey: LCH14
title: "Novel polynomial basis and its application to Reed–Solomon erasure codes"
year: "2014"
bib_source: website/blueprint/src/references.bib
source_metadata: ../sources/LCH14/metadata.yml
status: seeded
---

# LCH14

## At A Glance

Lin, Chung and Han use a polynomial basis built from normalized subspace
polynomials for Reed–Solomon erasure coding.

## What ArkLib Uses From This Paper

In `Whir.ProductEncoding.novelMonomial`, each set bit of a message index
selects one normalized subspace polynomial. Their product gives the basis
element whose coefficient is the message entry at that index.
`novelMonomial_enc_apply` identifies the resulting encoder pointwise.

## Main ArkLib Touchpoints

[`ArkLib/ProofSystem/Whir/ProductEncoding.lean`](../../../ArkLib/ProofSystem/Whir/ProductEncoding.lean)

## Version Notes

The bibliography identifies the 2014 FOCS paper, pages 316–325.

## Known Divergences From ArkLib

The product encoder applies to arbitrary evaluation domains over fields
satisfying the independence condition. The binary implementation uses
subspace domains in characteristic two.

## Open Formalization Gaps

The evaluation identity leaves open the proof that the additive transform
algorithm computes the same values.

## Source Access

- Source metadata: [`../sources/LCH14/metadata.yml`](../sources/LCH14/metadata.yml)
- Public reference: [`website/blueprint/src/references.bib`](../../../website/blueprint/src/references.bib)
