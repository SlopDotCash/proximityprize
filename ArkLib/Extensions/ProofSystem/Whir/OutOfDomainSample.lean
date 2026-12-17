/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: generalizes multilinear collisions to arbitrary out-of-domain sample weights
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Ood.lean

Adapted from Verified-zkEVM/ArkLib
  #1824 at ae05ef379c103134d7cc2c4529fa738f70bce0ea
-/
module

public import ArkLib.ProofSystem.Whir.OutOfDomainSample

/-! # Answers at a list of sample indices -/

@[expose] public section

namespace Whir

open Finset

/-! ### Answers -/

section Answers

variable {F : Type*} [Field F] {c : ℕ} {Chal : Type*} {Idx : Type*}

/-- The honest answer to the challenge `z` at the answer indices `idx`: the inner product of the
message `m` with the weight of each index of `idx`. -/
def oodAnswer (P : OutOfDomainSample F c Chal Idx) (idx : List Idx) (z : Chal)
    (m : Fin (2 ^ c) → F) : Fin idx.length → F :=
  fun a => (P.weights z (idx.get a)).inner m

/-- Every answer index occurs in the list `idx`. The weights of a sample at the indices of `idx`
are then all its weights. -/
def CoversIdx (idx : List Idx) : Prop :=
  ∀ j, j ∈ idx

/-- **Agreement on the answers is agreement on the weights.** If the list `idx` covers all answer
indices, two messages have the same inner product with every weight of the challenge `z` exactly
when they have the same answers at `idx`. -/
theorem agreeOnWeights_iff_oodAnswer (P : OutOfDomainSample F c Chal Idx) (idx : List Idx)
    (hidx : CoversIdx idx) (z : Chal) (m m' : Fin (2 ^ c) → F) :
    AgreeOnWeights (P.weights z) m m' ↔ oodAnswer P idx z m = oodAnswer P idx z m' := by
  constructor
  · exact fun h => funext fun i => h (idx.get i)
  · intro h j
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hidx j)
    exact congrFun h i

end Answers

end Whir
