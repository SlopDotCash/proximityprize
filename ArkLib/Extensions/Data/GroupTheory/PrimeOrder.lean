/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Prime-order compatibility for multiplicative group representations

The historical representation API needs the cardinality of the basis group
to recover the modulus from the group. Commutativity is local to the compatibility
proofs. The current VCVio group model uses additive groups directly.

The cardinality field follows ArkLib 31ff7ddf, Data/GroupTheory/PrimeOrder.lean.
-/

/-- The cardinality of the multiplicative group determines the scalar modulus. -/
class PrimeOrderWith (G : Type*) [Group G] (p : outParam ℕ) [Fact (Nat.Prime p)] where
  hCard : Nat.card G = p

namespace PrimeOrderWith

variable {G : Type*} [Group G] {p : ℕ} [Fact (Nat.Prime p)] [PrimeOrderWith G p]

scoped instance : IsCyclic G := isCyclic_of_prime_card (PrimeOrderWith.hCard (G := G))

scoped instance : CommGroup G := IsCyclic.commGroup

end PrimeOrderWith
