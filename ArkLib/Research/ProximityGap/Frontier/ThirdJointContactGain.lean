/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring

/-! # Optimal product gain with a joint high-jet cap

An exact integer optimization for the seven third-order Taylor replacements.
The two budgets are derivative weight and joint degree in the last two jets.
The numerical formula specializes the written `taylor-intervals.md`; the theorem
here proves exact attainment by the seven direct replacement products.
This theorem concerns products of these replacements; it does not assert
that they span the full Taylor kernel or give a production MCA threshold.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ProximityGap.ThirdJointContactGain

/-- Available `u,v,w` exponents, weight slack `b`, and joint-cap slack `q`. -/
def gain (s i j b q : ℕ) : ℕ :=
  min (3*s) (min (3*b) (min (b+i+j) (min ((6*b+3*i)/4)
    (min (s+2*q) (min (b+2*q) (b+q+i/2))))))

/-- Products of the seven replacements, allowing unused resources. -/
inductive Attains : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | zero (s i j b q : ℕ) : Attains s i j b q 0
  | d {s i j b q g : ℕ} (p : Attains s i j b q g) :
      Attains (s+1) i j (b+1) q (g+1)
  | e {s i j b q g : ℕ} (p : Attains s i j b q g) :
      Attains (s+1) i j (b+2) (q+1) (g+2)
  | f {s i j b q g : ℕ} (p : Attains s i j b q g) :
      Attains (s+1) i j (b+3) (q+1) (g+3)
  | conic {s i j b q g : ℕ} (p : Attains s i j b q g) :
      Attains (s+1) (i+1) j (b+1) (q+1) (g+2)
  | second {s i j b q g : ℕ} (p : Attains s i j b q g) :
      Attains (s+1) (i+1) j (b+2) (q+1) (g+3)
  | mixed {s i j b q g : ℕ} (p : Attains s i j b q g) :
      Attains (s+1) i (j+1) (b+2) (q+1) (g+3)
  | cubic {s i j b q g : ℕ} (p : Attains s i j b q g) :
      Attains (s+1) (i+2) j (b+1) (q+1) (g+3)

/-- Every product satisfies all seven resource inequalities. -/
theorem optimal {s i j b q g : ℕ} (h : Attains s i j b q g) :
    g ≤ gain s i j b q := by
  induction h <;> simp only [gain, le_min_iff] at * <;> omega

/-- The upper bound is attained, including the odd-`i` boundary. -/
theorem attain (s i j b q : ℕ) : Attains s i j b q (gain s i j b q) := by
  induction s generalizing i j b q with
  | zero => simpa [gain] using Attains.zero 0 i j b q
  | succ s ih =>
    cases b with
    | zero => simpa [gain] using Attains.zero (s+1) i j 0 q
    | succ b =>
      cases q with
      | zero =>
        have he : gain (s+1) i j (b+1) 0 = gain s i j b 0 + 1 := by
          unfold gain; omega
        rw [he]
        exact .d (ih i j b 0)
      | succ q =>
        match i with
        | i+2 =>
          have he : gain (s+1) (i+2) j (b+1) (q+1) = gain s i j b q + 3 := by
            unfold gain; omega
          rw [he]
          exact .cubic (ih i j b q)
        | 1 =>
          by_cases hs : gain (s+1) 1 j (b+1) (q+1) = 3*(s+1)
          · have hp : 0 < b := by unfold gain at hs; omega
            obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
            have he : gain (s+1) 1 j (b+1+1) (q+1) = gain s 0 j b q + 3 := by
              unfold gain at hs ⊢; omega
            rw [he]
            exact .second (ih 0 j b q)
          · by_cases hq : gain (s+1) 1 j (b+1) (q+1) = s+1+2*(q+1)
            · have he : gain (s+1) 1 j (b+1) (q+1) = gain s 1 j b (q+1) + 1 := by
                unfold gain at hs hq ⊢; omega
              rw [he]
              exact .d (ih 1 j b (q+1))
            · have he : gain (s+1) 1 j (b+1) (q+1) = gain s 0 j b q + 2 := by
                unfold gain at hs hq ⊢; omega
              rw [he]
              exact .conic (ih 0 j b q)
        | 0 =>
          by_cases hj : 1 ≤ j ∧ 1 ≤ b
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj.1)
            obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj.2)
            have he : gain (s+1) 0 (j+1) (b+1+1) (q+1) = gain s 0 j b q + 3 := by
              unfold gain; omega
            rw [he]
            exact .mixed (ih 0 j b q)
          · match b with
            | 0 =>
              have he : gain (s+1) 0 j 1 (q+1) = gain s 0 j 0 (q+1) + 1 := by
                unfold gain; omega
              rw [he]
              exact .d (ih 0 j 0 (q+1))
            | 1 =>
              have he : gain (s+1) 0 j 2 (q+1) = gain s 0 j 0 q + 2 := by
                unfold gain at *; omega
              rw [he]
              exact .e (ih 0 j 0 q)
            | b+2 =>
              have he : gain (s+1) 0 j (b+2+1) (q+1) = gain s 0 j b q + 3 := by
                unfold gain at *; omega
              rw [he]
              exact .f (ih 0 j b q)

/-- A reusable maximum characterization with no finite-search premise. -/
theorem maximum (s i j b q : ℕ) :
    Attains s i j b q (gain s i j b q) ∧
      ∀ g, Attains s i j b q g → g ≤ gain s i j b q :=
  ⟨attain s i j b q, fun _ h => optimal h⟩

#print axioms optimal
#print axioms attain
#print axioms maximum
end ProximityGap.ThirdJointContactGain
