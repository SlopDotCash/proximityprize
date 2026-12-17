/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1826 at 9fc659988f1eafa30a38ecb39f9b5add810396ed
-/
module

public import ArkLib.ProofSystem.Whir.ProductEncoding
public import ArkLib.Extensions.ProofSystem.Whir.EvaluableCode

/-! # Agreement and recovery for a product encoding -/

@[expose] public section

namespace Whir

open scoped BigOperators
open Polynomial

variable {F : Type*} [Field F] {c : ℕ} {ι : Type*}

namespace ProductEncoding

variable (E : ProductEncoding F c ι)

/-- **Any `2 ^ c` positions determine a message.** Two messages whose codewords agree on a set
of at least `2 ^ c` positions are equal. This is `enc_injective` for the product encoding
restricted to that set. -/
theorem eq_of_enc_eqOn {U : Finset ι} (hU : 2 ^ c ≤ U.card) {m₁ m₂ : Fin (2 ^ c) → F}
    (h : ∀ x ∈ U, E.toEvaluableCode.enc m₁ x = E.toEvaluableCode.enc m₂ x) : m₁ = m₂ := by
  let E' : ProductEncoding F c U :=
    ⟨⟨fun x => E.dom x, E.dom.injective.comp Subtype.val_injective⟩,
      E.factor, E.coeff, E.factor_poly, E.coeff_det⟩
  exact E'.enc_injective (by rwa [Fintype.card_coe]) (funext fun x => h x x.property)

/-- **Two distinct codewords agree on at most `2 ^ c - 1` positions.** Agreement on `2 ^ c`
positions determines the message (`eq_of_enc_eqOn`). -/
theorem agree_le [Fintype ι] [DecidableEq F] {u v : ι → F}
    (hu : u ∈ Set.range E.toEvaluableCode.enc) (hv : v ∈ Set.range E.toEvaluableCode.enc)
    (hne : u ≠ v) : Code.agree u v ≤ 2 ^ c - 1 := by
  obtain ⟨m₁, rfl⟩ := hu
  obtain ⟨m₂, rfl⟩ := hv
  by_contra! h
  let U : Finset ι :=
    Finset.univ.filter fun x => E.toEvaluableCode.enc m₁ x = E.toEvaluableCode.enc m₂ x
  have hU : 2 ^ c - 1 < U.card := h
  exact hne (congrArg E.toEvaluableCode.enc
    (E.eq_of_enc_eqOn (U := U) (by omega) fun x hx => (Finset.mem_filter.mp hx).2))

end ProductEncoding

end Whir
