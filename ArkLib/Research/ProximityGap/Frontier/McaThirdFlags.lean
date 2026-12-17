/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring

/-! # The two weight filtrations in third-order contact interpolation

The permitted replacements in the product basis attain the stated gain.
The finite polynomial identities check the rational generating series in
the written histogram proof. Polynomial-space and rank reasoning remain
in the accompanying note.
-/
set_option autoImplicit false
namespace ProximityGap.McaThirdFlags

/-- Extra output order assigned to a monomial with available input budget h. -/
def gain (s i j h : ℕ) : ℕ :=
  min (3*s) (min (3*h) (min (h+i+j) ((6*h+3*i)/4)))

/-- Available replacements of u, uv, uw and uv², tracking s, i, j, budget and gain.
Unpaired variables may be left in the product. -/
inductive Attains : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | zero (s i j h : ℕ) : Attains s i j h 0
  | linear {s i j h g a : ℕ} (ha : a ≤ 3) (p : Attains s i j h g) :
      Attains (s+1) i j (h+a) (g+a)
  | conic {s i j h g : ℕ} (p : Attains s i j h g) :
      Attains (s+1) (i+1) j (h+1) (g+2)
  | second {s i j h g : ℕ} (p : Attains s i j h g) :
      Attains (s+1) (i+1) j (h+2) (g+3)
  | mixed {s i j h g : ℕ} (p : Attains s i j h g) :
      Attains (s+1) i (j+1) (h+2) (g+3)
  | cubic {s i j h g : ℕ} (p : Attains s i j h g) :
      Attains (s+1) (i+2) j (h+1) (g+3)

/-- A recursive selection realizes the paired output order, including both
possibilities for a single remaining v. -/
theorem attain (s i j h : ℕ) : Attains s i j h (gain s i j h) := by
  induction s generalizing i j h with
  | zero => simpa [gain] using Attains.zero 0 i j h
  | succ s ih =>
    cases h with
    | zero => simpa [gain] using Attains.zero (s+1) i j 0
    | succ h =>
      match i with
      | i+2 =>
        have he : gain (s+1) (i+2) j (h+1) = gain s i j h + 3 := by
          unfold gain
          omega
        rw [he]
        exact .cubic (ih i j h)
      | 1 =>
        by_cases hs : gain (s+1) 1 j (h+1) = 3*(s+1)
        · have hp : 0 < h := by unfold gain at hs; omega
          obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
          change gain (s+1) 1 j (h+2) = 3*(s+1) at hs
          have he : gain (s+1) 1 j (h+2) = gain s 0 j h + 3 := by
            rw [hs]
            have hc : 3*(s+1) ≤ (6*(h+2)+3)/4 := by
              rw [← hs]
              exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
            have hj : 3*(s+1) ≤ h+2+1+j := by
              rw [← hs]
              exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            have hh : 2*s ≤ h := by omega
            unfold gain
            omega
          rw [he]
          exact .second (ih 0 j h)
        · have he : gain (s+1) 1 j (h+1) = gain s 0 j h + 2 := by
            unfold gain at hs ⊢
            omega
          rw [he]
          exact .conic (ih 0 j h)
      | 0 =>
        by_cases hj : 1 ≤ j ∧ 1 ≤ h
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj.1)
          obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj.2)
          have he : gain (s+1) 0 (j+1) (h+2) = gain s 0 j h + 3 := by
            unfold gain
            omega
          rw [he]
          exact .mixed (ih 0 j h)
        · let a := min 3 (h+1)
          have he : gain (s+1) 0 j (h+1) = gain s 0 j (h+1-a) + a := by
            unfold gain
            dsimp [a]
            omega
          have ht : h + 1 - a + a = h + 1 := Nat.sub_add_cancel (min_le_right _ _)
          rw [he]
          have hw := Attains.linear (show a ≤ 3 from min_le_left _ _) (ih 0 j (h+1-a))
          rwa [ht] at hw

/-- The cleared two-flag generating series identity. -/
theorem histogram {R : Type*} [CommRing R] (d x y : R) :
    let a := d*x
    let b := d*x*y
    let c := d*x*y^2
    let f₀ := (1-x)*d*(1+y+y^2)+(1-d)
    let f₁ := (1-x)*(1+d*y+d*y^2)+y*(1-d)
    let e₀ := 1-d*x+d*(1-x)*y
    let e₁ := 1-x+y*(1-d*x)
    let l₀ := (1-b)*f₀+b*(1-d*y^3)*e₀
    let l₁ := (1-b)*f₁+b*(1-d*y^3)*e₁
    a*(1-d^2*y^4)*(1-d*y^3)+l₀+d^2*y^2*l₁ =
      (1-b)*(1-c)*(1+d*y+d^2*y^2)*(1+d*y^2) := by
  dsimp
  ring

#print axioms attain
#print axioms histogram
end ProximityGap.McaThirdFlags
