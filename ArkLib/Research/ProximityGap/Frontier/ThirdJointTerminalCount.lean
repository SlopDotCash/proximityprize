/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixCount

/-! # Quadratic terminal-layer evaluation for joint-capped profiles

Under the usual terminal inequalities, reverse the first positive exponent to
weight slack. Only two contact constraints remain, giving progressions of
slopes four and two. The canonical rank cost is evaluated with two loops.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ProximityGap.ThirdJointTerminalCount
open Finset ThirdJointGradeCount ThirdJointPrefixCount ThirdJointPrefixArithmetic
noncomputable section

private theorem sub_min_nat (a b c : ℕ) : a-min b c = max (a-b) (a-c) := by omega
/-- Terminal inequalities eliminate five of the seven product constraints. -/
theorem deficit_eq (m t W i j l K : ℕ) (ht : W ≤ t) (hm : 2*(m+W-t) ≤ W)
    (hw : i+2*j+3*l ≤ W) (hk : j+l ≤ K) :
    m-(t-i-j-l)-ThirdJointContactGain.gain (t-i-j-l) i j
      (W-i-2*j-3*l) (K-j-l) =
    max (m+W-t-j-2*l-4*(W-i-2*j-3*l))
      (m+W-t-j-2*l-2*(K-j-l)-2*(W-i-2*j-3*l)) := by
  have h1 : m-(t-i-j-l)-3*(t-i-j-l) ≤ m-(t-i-j-l)-3*(W-i-2*j-3*l) := by omega
  have h2 : m-(t-i-j-l)-((W-i-2*j-3*l)+i+j) = 0 := by omega
  have h3 : m-(t-i-j-l)-((6*(W-i-2*j-3*l)+3*i)/4) = 0 := by omega
  have h4 : m-(t-i-j-l)-((t-i-j-l)+2*(K-j-l)) ≤
      m-(t-i-j-l)-((W-i-2*j-3*l)+2*(K-j-l)) := by omega
  have h5 : m-(t-i-j-l)-((W-i-2*j-3*l)+(K-j-l)+i/2) = 0 := by omega
  have e1 : m-(t-i-j-l)-3*(W-i-2*j-3*l) =
      m+W-t-j-2*l-4*(W-i-2*j-3*l) := by omega
  have e2 : m-(t-i-j-l)-((W-i-2*j-3*l)+2*(K-j-l)) =
      m+W-t-j-2*l-2*(K-j-l)-2*(W-i-2*j-3*l) := by omega
  simp only [ThirdJointContactGain.gain,sub_min_nat,h2,h3,h5,_root_.max_zero,zero_max]
  rw [max_eq_right h4, max_eq_right (le_max_of_le_left h1),e1,e2]

/-- The terminal scalar sum, split where the two contact bounds cross. -/
def twoSlope (H q n : ℕ) : ℕ :=
  let p := min n (q+1)
  progression H 4 p + progression (H-2*p-2*q) 2 (n-p)

/-- Closed formula for the two surviving terminal constraints. -/
theorem twoSlope_eq (H q n : ℕ) :
    twoSlope H q n = ∑ z ∈ range n, max (H-4*z) (H-2*q-2*z) := by
  let p := min n (q+1)
  have hp : p ≤ n := min_le_left _ _
  have hs := sum_range_add (fun z => max (H-4*z) (H-2*q-2*z)) p (n-p)
  rw [Nat.add_sub_of_le hp] at hs
  rw [hs]
  change progression H 4 p + progression (H-2*p-2*q) 2 (n-p) = _
  rw [progression_eq _ _ _ (by decide : 0<4),progression_eq _ _ _ (by decide : 0<2)]
  congr 1
  · apply sum_congr rfl
    intro z hz
    rw [mem_range] at hz
    dsimp [p] at hz
    omega
  · apply sum_congr rfl
    intro z hz
    rw [mem_range] at hz
    dsimp [p] at *
    omega

/-- Executable terminal evaluator with only the second and third jet loops. -/
def terminal (m t W K : ℕ) : ℕ :=
  ThirdOrderAllWidthLists.sumTo (fun l =>
    ThirdOrderAllWidthLists.sumTo (fun j =>
      twoSlope (m+W-t-j-2*l) (K-j-l) (W+1-3*l-2*j))
      (min (K-l) ((W-3*l)/2)+1)) (min K (W/3)+1)

/-- A terminal grade has exactly the two-loop canonical cost. -/
theorem count_eq_terminal (m t W K : ℕ) (ht : W ≤ t) (hm : 2*(m+W-t) ≤ W) :
    count m t W K = terminal m t W K := by
  rw [count_eq_layer]
  simp only [layer,terminal,ThirdOrderAllWidthLists.sumTo_eq]
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hl hj
  rw [twoSlope_eq,← sum_range_reflect
    (fun z => max (m+W-t-j-2*l-4*z) (m+W-t-j-2*l-2*(K-j-l)-2*z))]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hw : i+2*j+3*l ≤ W := by omega
  have hk : j+l ≤ K := by omega
  rw [ite_eq_left (by omega : i+j+l ≤ t), deficit_eq m t W i j l K ht hm hw hk]
  congr 2 <;> omega

/-- Half-open terminal tail for an arbitrary changing pair of caps. -/
def tail (m h n : ℕ) (W K : ℕ → ℕ) : ℕ :=
  ThirdOrderAllWidthLists.sumTo (fun r => terminal m (h+r) (W (h+r)) (K (h+r))) (n-h)

/-- Production decomposition: one analytic prefix and a two-loop evaluator
for every terminal layer. Both caps may vary arbitrarily in the tail. -/
theorem profile_terminal (m V h w k : ℕ) (W K : ℕ → ℕ) (hh : h ≤ V+1)
    (hW : ∀ t < h, W t = w) (hK : ∀ t < h, K t = k)
    (ht : ∀ t ∈ Ico h (V+1), W t ≤ t)
    (hm : ∀ t ∈ Ico h (V+1), 2*(m+W t-t) ≤ W t) :
    profile m V W K = rankPrefix m w k h + tail m h (V+1) W K := by
  rw [profile_split m V h w k W K hh hW hK]
  congr 1
  have he : (∑ t ∈ Ico h (V+1), layer m t (W t) (K t)) =
      ∑ t ∈ Ico h (V+1), terminal m t (W t) (K t) := by
    apply sum_congr rfl
    intro t hmem
    rw [← count_eq_layer,count_eq_terminal _ _ _ _ (ht t hmem) (hm t hmem)]
  rw [he,sum_Ico_eq_sum_range]
  exact (ThirdOrderAllWidthLists.sumTo_eq _ _).symm

#print axioms deficit_eq
#print axioms twoSlope_eq
#print axioms count_eq_terminal
#print axioms profile_terminal
end
end ProximityGap.ThirdJointTerminalCount
