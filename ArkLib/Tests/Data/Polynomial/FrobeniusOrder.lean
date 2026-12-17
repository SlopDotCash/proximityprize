/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/

import ArkLib.Extensions.Data.Polynomial.FrobeniusOrder
import Mathlib.Algebra.CharP.Two

/-!
# Tests for Frobenius orders

Check the signed binary bound at a pole, cancellation at a shifted point in
characteristic three, and the even multiplicity bound from the binary submission.
-/

namespace FrobeniusOrderTest

open ArkLib.FrobeniusOrder Polynomial

-- Division of the signed order -3 rounds down to -2.
example {R : Type*} [CommRing R] [CharP R 2] (v : AddValuation R (WithTop ℤ))
    (a u t s w y d g n : R) (ht : v (t - s ^ 2) = ↑(1 : ℤ))
    (hf : v (a ^ 2 + t * u ^ 2) = ↑(-3 : ℤ)) (hg : 0 ≤ v g) (hd : 0 ≤ v d) :
    min (v (u * y ^ 2 + w * d ^ 2)) (v (g ^ 2 * w + n ^ 2 * u)) ≤
      ↑(-2 : ℤ) + 2 • v (g * y + n * d) := by
  have hu := binary_order v ht hf (show Odd (-3 : ℤ) from ⟨-2, by decide⟩)
  have h := pair_le (p := 2) v u w y d g n hg hd
  rw [hu, CharTwo.sub_eq_add] at h
  exact h

-- The sixth-order terms cancel. The remaining seventh-order zero forces order two.
example {K : Type*} [CommRing K] [IsDomain K] [CharP K 3] (s : K) :
    let u := (X - C (s ^ 3)) ^ 2
    let a := -(C s * u)
    (a ^ 3 + X * u ^ 3).rootMultiplicity (s ^ 3) = 7 ∧
      u ≠ 0 ∧ u.rootMultiplicity (s ^ 3) = 2 := by
  intro u a
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have he : a ^ 3 + X * u ^ 3 = (X - C (s ^ 3)) ^ 7 := by
    dsimp only [a, u]
    rw [C_pow]
    ring
  have hm : (a ^ 3 + X * u ^ 3).rootMultiplicity (s ^ 3) = 7 := by
    rw [he, rootMultiplicity_X_sub_C_pow]
  exact ⟨hm, root_component (p := 3) (k := 2) s hm⟩

example {K : Type*} [CommRing K] [IsDomain K] [CharP K 2] {f e : K[X]}
    (hne : (f * e).derivative ≠ 0) (S : Finset K) :
    (∑ x ∈ S, (f.rootMultiplicity x - f.rootMultiplicity x % 2)) ≤
      (f * e).derivative.natDegree := by
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (sum_derivative_order_le (p := 2) hne S)
  split <;> omega

-- The binary locator equation from #779 has plus signs in both places.
example {R : Type*} [CommRing R] [CharP R 2] (m i : ℕ) (M J E S : R[X])
    (h : J ^ 2 ^ m = M * E ^ 2 ^ m + S) :
    let q := 2 ^ m
    (E * hasseDeriv i J + J * hasseDeriv i E) ^ q =
      E ^ q * hasseDeriv (i * q) S + S * (hasseDeriv i E) ^ q +
      E ^ q * (∑ k ∈ Finset.range i,
        hasseDeriv ((k + 1) * q) M * (hasseDeriv (i - (k + 1)) E) ^ q) := by
  simpa only [CharTwo.sub_eq_add] using hasse_locator 2 m i M J E S h

end FrobeniusOrderTest

/-- info: 'ArkLib.FrobeniusOrder.component_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.component_order

/-- info: 'ArkLib.FrobeniusOrder.shifted_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.shifted_order

/-- info: 'ArkLib.FrobeniusOrder.weighted_pair_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.weighted_pair_le

/-- info: 'ArkLib.FrobeniusOrder.pair_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.pair_le

/-- info: 'ArkLib.FrobeniusOrder.binary_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.binary_order

/-- info: 'ArkLib.FrobeniusOrder.root_component' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.root_component

/-- info: 'ArkLib.FrobeniusOrder.derivative_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.derivative_order

/-- info: 'ArkLib.FrobeniusOrder.sum_derivative_order_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.sum_derivative_order_le

/-- info: 'ArkLib.FrobeniusOrder.hasse_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.hasse_pow

/-- info: 'ArkLib.FrobeniusOrder.hasse_mul_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.hasse_mul_pow

/-- info: 'ArkLib.FrobeniusOrder.hasse_locator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.FrobeniusOrder.hasse_locator
