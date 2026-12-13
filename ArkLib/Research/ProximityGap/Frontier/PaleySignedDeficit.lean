/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyPrefixMean

/-! # Variable slopes for signed Paley prefix deficits

The two signed cutoffs in the terminal comparison require different slopes.
The final algebraic comparison assumes the analytic estimates and integral
certificate. The conclusions do not assert those estimates as axioms.
-/

set_option autoImplicit false
open Finset
noncomputable section
namespace ProximityGap.PaleySignedDeficit

def slope (s w : ℝ) : ℝ := if w ≤ 1/2 then s else 1/(2*w)

theorem support (s w c : ℝ) (hs : 1 ≤ s) (hw : 1 ≤ s*(w+1/2)) (hc : 1/2 ≤ c) :
    slope s w * (w^2-c^2) ≤ w-c := by
  unfold slope
  split
  · rename_i h
    have hsc := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ s)
    have hh : 0 ≤ s*(c+w)-1 := by linarith only [hw, hsc]
    linarith only [mul_nonneg (show 0 ≤ c-w by linarith) hh]
  · rename_i h
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (by linarith : 0 < 2*w)).mpr (by nlinarith only [sq_nonneg (w-c)])

theorem ordered (s x y : ℝ) (hs : 1 ≤ s) (h : y^2 ≤ x^2) (hx : -1/2 ≤ x) :
    slope s x ≤ slope s y := by
  unfold slope
  split <;> split
  · exact le_rfl
  · rename_i ha hb
    exfalso
    nlinarith
  · rename_i ha hb
    apply le_trans _ hs
    exact (div_le_iff₀ (by linarith : 0 < 2*x)).mpr (by linarith)
  · apply one_div_le_one_div_of_le (by linarith)
    nlinarith

theorem range_slope (s x : ℝ) (hs : 1 ≤ s) (hx : x ≤ 1) :
    1/2 ≤ slope s x ∧ slope s x ≤ s := by
  unfold slope
  split
  · constructor <;> linarith
  · refine ⟨one_div_le_one_div_of_le (by linarith) (by linarith), le_trans ?_ hs⟩
    exact (div_le_iff₀ (by linarith : 0 < 2*x)).mpr (by linarith)

/-- The signed mean cost of a prefix with a specified slope s. -/
theorem signed_mean (w c : ℕ → ℝ) (n : ℕ) (s E G : ℝ) (hs : 1 ≤ s)
    (hw : ∀ i, -1/2 ≤ w i ∧ w i ≤ 1) (hc : ∀ i, 1/2 ≤ c i)
    (hlow : ∀ i, 1 ≤ s*(w i+1/2)) (hsort : ∀ i, (w (i+1))^2 ≤ (w i)^2)
    (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hp : ∀ i ≤ n, ∑ j ∈ range i, ((w j)^2 - (c j)^2) ≤ E)
    (ht : E-G ≤ ∑ j ∈ range n, ((w j)^2 - (c j)^2)) :
    (∑ j ∈ range n, c j) + E/2 - s*G ≤ ∑ j ∈ range n, w j := by
  have hp' := PaleyPrefixMean.prefix_sum (fun i => slope s (w i))
    (fun i => (w i)^2 - (c i)^2) E
    (fun i => ordered s _ _ hs (hsort i) (hw i).1) n hp
  have hl := sum_le_sum (s := range n)
    (fun i _ => support s (w i) (c i) hs (hlow i) (hc i))
  rw [sum_sub_distrib] at hl
  have h0 := (range_slope s _ hs (hw 0).2).1
  obtain ⟨hn,hn'⟩ := range_slope s _ hs (hw n).2
  linarith only [hp', hl, mul_le_mul_of_nonneg_right h0 hE,
    mul_le_mul_of_nonneg_right hn' hG,
    mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ slope s (w n))]

/-- The terminal reserve keeps half the excess prefix mass. -/
theorem terminal (E G u : ℝ) (hg : 0 ≤ G) (hu : u ≤ G)
    (he : E ≤ (25/8)*G) :
    (46/100)*E + u/2 ≤ 2*G := by
  linarith only [hg, hu, he]

/-- Combining the tangent bound, signed adjustment and terminal comparisons.
Here C is the prior constant, L the endpoint of the uncut prefix cap,
and I the lower certificate after subtracting the terminal reserve. -/
theorem compare (T e C Q L I J B U : ℝ)
    (hj : 0 ≤ J) (hq : 3/4-Q ≤ 1-L)
    (hjoint : T-2*e+B+U ≤ C+J*(3/4-Q))
    (hint : I+J*(1-L) ≤ B+U) :
    T ≤ C-I+2*e := by
  linarith only [hjoint, hint, mul_le_mul_of_nonneg_left hq hj]

#print axioms signed_mean
#print axioms terminal
#print axioms compare
end ProximityGap.PaleySignedDeficit
