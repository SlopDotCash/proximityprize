/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Minimal supports of locator certificates

A coordinate that detects the certificate must cost at least one
dimension in the lower relations. At the extremal size every pivot
costs exactly one and the relation space becomes constant after
extracting one linear factor per label.
-/

set_option autoImplicit false
namespace ProximityGap.McaMinimalCertificates
open Polynomial

/-- The pivot inequality forces the exact support cap. Equality
determines both rank increments and leaves no extra pivot costs. -/
theorem limit (J b a c w r : ℕ) (target : J = 16779667 ∨ J = 16779668)
    (growth : c + 1 ≤ a) (pair : 2 ≤ c)
    (top : w + c ≤ 1073741824 + 4)
    (cost : b + J * a + r ≤ w)
    (marked : c = 2 → b ≤ r + a + 536870912 + 2) :
    b ≤ 1073741824 + 1 - 4 * J ∧
      (b = 1073741824 + 1 - 4 * J → a = 4 ∧ c = 3 ∧ w = 1073741825 ∧ r = 0) := by
  by_cases h : c = 2
  · specialize marked h
    rcases target with rfl | rfl <;> omega
  rcases target with rfl | rfl <;> omega

variable {F I : Type} [Field F]

/-- If both endpoint monomials extend in the same rational graph,
the extension of the constant monomial has only constant entries.
Here the label factors have already been divided out. -/
theorem constantLift (P : Set I) (R : (I → F[X]) → Prop) (m : ℕ)
    (unique : ∀ u v, R u → R v → (∀ i ∈ P, u i = v i) → u = v)
    (shift : ∀ u, R u → R (fun i => u i * X ^ m))
    (u v : I → F[X]) (lo : R u) (hi : R v)
    (agree : ∀ i ∈ P, u i * X ^ m = v i) (bounded : ∀ i, (v i).natDegree ≤ m) :
    ∀ i, ∃ c : F, u i = C c := by
  have eq := unique _ _ (shift _ lo) hi agree
  intro i
  refine ⟨(u i).coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
  by_cases hz : u i = 0
  · simp [hz]
  have hi' : (u i * X ^ m).natDegree ≤ m := (congrFun eq i).symm ▸ bounded i
  rw [natDegree_mul hz (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hi'
  omega

/-- At most three distinct root sets can occur in the pencil.
Four would force too many common roots, each needing three hits. -/
theorem classes (J b h : ℕ) (target : J = 16779667 ∨ J = 16779668)
    (extreme : b = 1073741824 + 1 - 4 * J) (hits : 3 * h ≤ b)
    (many : 4 * (536870912 - J) + 2 ≤ 1073741824 + 3 * h ∨
      5 * (536870912 - J) ≤ 1073741824 + 4 * h) : False := by
  rcases target with rfl | rfl <;> omega

/-- In the quadratic-image branch all but two labels have nearly all
their misses in a common set. The remaining population is too large
to have a common k-site fit. -/
theorem quadratic (J b u h : ℕ) (target : J = 16779667 ∨ J = 16779668)
    (extreme : b = 1073741824 + 1 - 4 * J)
    (bulk : b ≤ u + 2)
    (exceptions : u * (536870912 - J - h) ≤ 2 * 1073741824) :
    536870912 < u ∧ 536870912 - J ≤ h + 2 := by
  have high : 715827883 ≤ u := by omega
  have small : 536870912 - J - h < 3 := by
    by_contra! large
    have := Nat.mul_le_mul high large
    omega
  omega

/-- The two joint regions have the right sizes and provide enough
locations for the selected labels. -/
theorem regions (J H : ℕ) (target : J = 16779667 ∨ J = 16779668)
    (defn : H = 536870912 - 2 * J + 2) :
    let c := 536870912 - H
    let u := (536870912 + H) / 2
    c + 2 * u = 1073741824 ∧ c + u + 1 = 536870912 + J ∧
    H + 2 ≤ u ∧ 2 * H - 3 = 1073741824 + 1 - 4 * J ∧ H + 2 < 2 * H - 4 := by
  dsimp only
  omega

/-- Bound the exceptional shifts for all the near-full subsets and
all the physical site pairs. Use the larger H for both scores. -/
theorem fieldRoom :
    (503311580 - 2) * (Nat.choose (2 * 503311580 + 4) 8 +
      Nat.choose 1073741824 2) < 2 ^ 254 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide

/-- The auxiliary relation in the two-region example has no terms
on the lower half of its support coming from the denominator. -/
theorem highCoeff (p q : F[X]) (H : ℕ) (h : 2 ≤ H) :
    (p - q * X ^ (H - 1)).coeff (H - 2) = p.coeff (H - 2) := by
  rw [coeff_sub, coeff_mul_X_pow', ite_eq_right (by omega), sub_zero]

/-- Three distinct inputs force a quadratic equation at every input. -/
theorem quadraticIdentity (A B D x y z : F) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ex : A + B * x + D * x ^ 2 = 0) (ey : A + B * y + D * y ^ 2 = 0)
    (ez : A + B * z + D * z ^ 2 = 0) : ∀ w, A + B * w + D * w ^ 2 = 0 := by
  have e₁ : B + (x + y) * D = 0 := by
    apply (mul_eq_zero.mp (show (x - y) * (B + (x + y) * D) = 0 by
      linear_combination ex - ey)).resolve_left (sub_ne_zero.mpr xy)
  have e₂ : B + (x + z) * D = 0 := by
    apply (mul_eq_zero.mp (show (x - z) * (B + (x + z) * D) = 0 by
      linear_combination ex - ez)).resolve_left (sub_ne_zero.mpr xz)
  have d : D = 0 := (mul_eq_zero.mp (show (y - z) * D = 0 by
    linear_combination e₁ - e₂)).resolve_left (sub_ne_zero.mpr yz)
  have b : B = 0 := by simpa [d] using e₁
  have a : A = 0 := by simpa [d, b] using ex
  intro w
  simp [a, b, d]

/-- A triple of hits over three different joint regions imposes one
scalar equation on a potential split of lower degree. -/
theorem threeHits (x y z u v w p q r a b α β : F)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (diff : α ≠ p * β)
    (hx : α + x * β = u * (p + x)) (hy : α + y * β = v * (p + y)) (hz : α + z * β = w * (p + z))
    (bx : a + x * b = u * (q + x * r)) (by' : a + y * b = v * (q + y * r))
    (bz : a + z * b = w * (q + z * r)) : q = p * r := by
  let A := a * p - α * q
  let B := a + b * p - α * r - β * q
  let D := b - β * r
  have val (t c : F) (ht : α + t * β = c * (p + t)) (bt : a + t * b = c * (q + t * r)) :
      A + B * t + D * t ^ 2 = 0 := by
    unfold A B D
    linear_combination (p + t) * bt - (q + t * r) * ht
  have all := quadraticIdentity A B D x y z xy xz yz
    (val x u hx bx) (val y v hy by') (val z w hz bz) (-p)
  unfold A B D at all
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (α - p * β) * (q - p * r) = 0 by
    linear_combination -all)).resolve_left (sub_ne_zero.mpr diff)

/-- The four equal power fibers give exactly the prescribed number
of labels and the same number of scalar conditions as the split test. -/
theorem threeRegions (J h : ℕ) (target : J = 16779667 ∨ J = 16779668)
    (defn : h = 268435456 - J + 1) :
    3 * h + (h - 3) = 1073741824 + 1 - 4 * J ∧
    h + (h - 3) = 2 * h - 3 ∧ 4 ≤ h ∧ h ≤ 268435456 ∧
    (J - 1) + 2 * 268435456 + 1 = 536870912 + J := by
  omega

/-- Exactly which degrees can occur for three split members of a pencil. -/
theorem pencilInterval (J d : ℕ) (target : J = 16779667 ∨ J = 16779668) :
    (184550194 ≤ d ∧ d ≤ 276825289) ↔
    ∃ c e s h : ℕ, c + 2 * d = 536870912 + (J - 1) ∧ e + d + (J - 1) = 536870912 ∧
      3 * e + s + 4 * J = 1073741825 ∧ h + (J - 1) = d ∧
      e + s + 3 = 2 * h ∧ 3 ≤ h ∧ 2 ≤ e ∧ s ≤ 3 * d := by
  constructor
  · intro bounds
    refine ⟨536870912 + (J - 1) - 2 * d, 536870912 - d - (J - 1),
      3 * d - 536870912 - (J - 1) - 3, d - (J - 1), ?_⟩
    omega
  · rintro ⟨c, e, s, h, hc, he, hs, -⟩
    omega

end ProximityGap.McaMinimalCertificates

#print axioms ProximityGap.McaMinimalCertificates.limit
#print axioms ProximityGap.McaMinimalCertificates.constantLift
#print axioms ProximityGap.McaMinimalCertificates.classes
#print axioms ProximityGap.McaMinimalCertificates.quadratic
#print axioms ProximityGap.McaMinimalCertificates.regions
#print axioms ProximityGap.McaMinimalCertificates.fieldRoom
#print axioms ProximityGap.McaMinimalCertificates.highCoeff
#print axioms ProximityGap.McaMinimalCertificates.quadraticIdentity
#print axioms ProximityGap.McaMinimalCertificates.threeHits
#print axioms ProximityGap.McaMinimalCertificates.threeRegions
#print axioms ProximityGap.McaMinimalCertificates.pencilInterval
