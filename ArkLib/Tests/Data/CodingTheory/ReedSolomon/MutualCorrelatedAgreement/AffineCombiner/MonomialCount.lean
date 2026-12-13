/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 22e8fff9e4704312aacc3d6a2c2d4a4f0f78e4e7.
-/

import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerCount

import ArkLib.Extensions.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.MonomialCount

/-! # Proper-subset challenge count -/

open ReedSolomon Polynomial.SymbolicInterpolation
open scoped Finset

namespace IntegerCountTest

/-- The prime modulus makes ZMod 29 a field for the mapped count. -/
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- The domain of eight points `0, …, 7` of `ZMod 29`. -/
def smallDomain : Fin 8 ↪ ZMod 29 := Fin.castLEEmb (by norm_num : 8 ≤ 29)

/-- The `13` challenges embed into `ZMod 29` as its first `13` elements. -/
def smallChallenges : Fin 13 ↪ ZMod 29 := Fin.castLEEmb (by norm_num : 13 ≤ 29)

/-- The small tuple `(n, d, A, m, D, B) = (8, 1, 7, 1, 1, 5)` is admissible. -/
theorem smallExample : IntegerAffineParams (Fintype.card (Fin 8)) 1 7 1 1 5 := by decide

/-- **One word, challenges from a proper subset.** The count at admissible parameters, with `13`
challenges embedded into `ZMod 29`. The challenge count `q = 13` enters the bound `121`. Using the
field size `29` would give `123`. -/
example (f g : Fin 8 → ZMod 29) :
    ∃ Ex : Finset (Fin 13 × Fin 13),
      (#Ex : ℚ) ≤ 121 ∧
        ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional smallDomain f g 1 7 1
          (smallChallenges c.1) (smallChallenges c.2) P := by
  obtain ⟨Ex, hEx, hgood⟩ := exists_affineExceptional_finset_card_map_le_of_integerAffineParams
    smallDomain f g smallChallenges smallExample
  refine ⟨Ex, hEx.trans ?_, hgood⟩
  norm_num [integerAffineCount, integerPersistentCount, integerNonpersistentCount,
    Code.pairwiseJohnsonListBound, integerRootBudget, Nat.choose_two_right]

end IntegerCountTest

/-- info: 'ReedSolomon.card_monomialSupport_succ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.card_monomialSupport_succ
