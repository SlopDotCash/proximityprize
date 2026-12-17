/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: František Silváši

Adapted from NethermindEth/ArkLibFri at 48c4fcb027e693ffc3f2d87f2cf844824c0d0b16.
-/
module

public import ArkLib.Data.CodingTheory.Basic.LinearCode

/-!
# Linear encoders for messages with explicit randomness

The encoder includes its inverse on the code. Injectivity distinguishes
different input tuples even when the message component alone is fixed.
Query hiding and the cost of computing the inverse are separate obligations.
-/

@[expose] public section

namespace Whir.Zook

/-- A main message, an auxiliary block, a mask and a seed. -/
structure MessageWithRandomness (R : Type) (ℓ a p r : ℕ) where
  main : Fin ℓ → R
  aux : Fin a → R
  mask : Fin p → R
  seed : Fin r → R

/-- Group the two message blocks and the two randomness blocks. -/
def equivProd (R : Type) (ℓ a p r : ℕ) :
    MessageWithRandomness R ℓ a p r ≃ ((Fin ℓ → R) × (Fin a → R)) × ((Fin p → R) × (Fin r → R)) where
  toFun w := ((w.main, w.aux), (w.mask, w.seed))
  invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {R : Type} {ℓ a p r : ℕ}

instance [AddCommMonoid R] : AddCommMonoid (MessageWithRandomness R ℓ a p r) :=
  (equivProd R ℓ a p r).addCommMonoid

instance [Semiring R] : Module R (MessageWithRandomness R ℓ a p r) :=
  AddEquiv.module R {equivProd R ℓ a p r with map_add' := fun _ _ ↦ rfl}

variable {ι A : Type} [Semiring R] [AddCommMonoid A] [Module R A]

/-- An encoder with a linear inverse defined on the entire code. -/
abbrev Encoder (ℓ a p r : ℕ) (C : ModuleCode ι R A) :=
  MessageWithRandomness R ℓ a p r ≃ₗ[R] C

variable {C : ModuleCode ι R A}

/-- Fixing the message and varying the mask and seed gives distinct codewords. -/
theorem injective_randomness (enc : Encoder ℓ a p r C) (main : Fin ℓ → R) (aux : Fin a → R) :
    Function.Injective (fun z : (Fin p → R) × (Fin r → R) ↦ enc ⟨main, aux, z.1, z.2⟩) := by
  intro x y h
  exact congrArg (fun w ↦ (w.mask, w.seed)) (enc.injective h)

end Whir.Zook
