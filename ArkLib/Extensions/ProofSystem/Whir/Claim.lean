/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1824 at ae05ef379c103134d7cc2c4529fa738f70bce0ea
-/
module

public import ArkLib.ProofSystem.Whir.Claim
public import ArkLib.Extensions.ProofSystem.Whir.Weight

/-! # Lists of linear claims -/

@[expose] public section

namespace Whir

open scoped BigOperators

variable {F : Type*} [CommRing F] {n t : ℕ}

/-- Every claim of the list holds on the message `m`. -/
def AllHold (cls : List (LinearClaim F n)) (m : Fin (2 ^ n) → F) : Prop :=
  ∀ cl ∈ cls, cl.Holds m

/-- A list of claims that all hold is decidable when equality in `F` is. -/
instance [DecidableEq F] (cls : List (LinearClaim F n)) (m : Fin (2 ^ n) → F) :
    Decidable (AllHold cls m) :=
  inferInstanceAs (Decidable (∀ cl ∈ cls, cl.Holds m))

end Whir
