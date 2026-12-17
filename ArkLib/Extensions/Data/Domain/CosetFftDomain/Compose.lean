/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

Adapted from Verified-zkEVM/ArkLib PR #1669 (b3511947445b3393d887344bb610ad42ff5f7cca).
-/
module

public import ArkLib.Data.Domain.CosetFftDomain.Subdomain

/-! # Composition of coset FFT subdomains -/

@[expose] public section

namespace Domain

variable {F : Type} [Field F]

/-- Once the domain is a singleton every remaining index embeds at zero. -/
protected lemma CosetFftDomainClass.subdomain_embed_of_le_index {n i : ℕ}
    {k : Fin (2 ^ (n - i))} (hi : n ≤ i) :
    CosetFftDomainClass.subdomain_embed i k = 0 := by
  simp [CosetFftDomainClass.subdomain_embed, hi]

namespace CosetFftDomain

/-- Compare domains indexed by propositionally equal logarithmic orders. -/
lemma heq_of_apply_eq {m m' : ℕ} {ω : SmoothCosetFftDomain m F} {ω' : SmoothCosetFftDomain m' F}
    (h₁ : m = m')
    (h₂ : ∀ (a : Fin (2 ^ m)) (b : Fin (2 ^ m')), a.val = b.val → ω a = ω' b) : ω ≍ ω' := by
  subst h₁
  exact heq_of_eq (DFunLike.ext _ _ fun i => h₂ i i rfl)

/-- The subgroup component at the first index is the identity. -/
lemma mkSubgroupUnit_zero {n : ℕ} {ω : SmoothCosetFftDomain n F} :
    CosetFftDomainClass.mkSubgroupUnit ω 0 = 1 :=
  Units.ext (by simp [CosetFftDomainClass.mkSubgroupUnit, CosetFftDomainClass.ne_zero])

/-- Successive folds compose by adding their depths, including depths beyond the order. -/
lemma subdomain_subdomain {n k j : ℕ} {ω : SmoothCosetFftDomain n F} :
    (ω.subdomain k).subdomain j ≍ ω.subdomain (k + j) := by
  apply heq_of_apply_eq (by omega)
  intro a b h
  exact CosetFftDomainClass.subdomain_comp h

end CosetFftDomain

end Domain
