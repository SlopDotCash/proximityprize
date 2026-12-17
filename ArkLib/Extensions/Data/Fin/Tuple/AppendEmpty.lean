/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

Adapted from Verified-zkEVM/ArkLib PR #1669 (b3511947445b3393d887344bb610ad42ff5f7cca).
-/
module

public import ArkLib.Data.Fin.Tuple.Lemmas

/-! # Appending an arbitrary empty dependent tuple -/

@[expose] public section

namespace Fin

universe u v w

variable {A : Sort u} {B : Sort v} {F₂ : A → B → Sort w} {m : ℕ}

/-- Appending any dependent tuple of length zero preserves the left tuple. -/
theorem fappend₂_empty {α₁ : Fin m → A} {α₂ : Fin m → B} {β₁ : Fin 0 → A} {β₂ : Fin 0 → B}
    (u : (i : Fin m) → F₂ (α₁ i) (α₂ i)) (rhs : (i : Fin 0) → F₂ (β₁ i) (β₂ i)) :
    fappend₂ (F := F₂) u rhs = u := rfl

end Fin
