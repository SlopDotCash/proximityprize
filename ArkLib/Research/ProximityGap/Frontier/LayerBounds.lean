/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdTriangularTail
import ArkLib.Research.ProximityGap.Frontier.LayeredSourceSaturation
import ArkLib.Research.ProximityGap.Frontier.GradedLayeredList

/-! # Checking decreasing index limits

A finite list of changes describes a nonincreasing derivative-index limit.
The rank sum has a constant prefix followed by terminal layers. On the
latter we use a two-index sum or the zero bound after the last active
layer. Both simplifications are exact.
-/
set_option autoImplicit false
namespace ProximityGap.LayerBounds
open ThirdOrderAllWidthLists
open Finset

/-- Each pair specifies the first degree at which the second entry is a cap. -/
def schedule (w : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [] => fun _ => w
  | (s, a) :: rest => fun t =>
    if t < s then w else schedule (min w a) rest t

theorem schedule_le (w : ℕ) (changes : List (ℕ × ℕ)) (t : ℕ) :
    schedule w changes t ≤ w := by
  induction changes generalizing w with
  | nil => exact le_rfl
  | cons p xs ih =>
    rcases p with ⟨s, a⟩
    simp only [schedule]
    split
    · exact le_rfl
    · exact (ih _).trans (min_le_left _ _)

theorem antitone (w : ℕ) (changes : List (ℕ × ℕ)) : Antitone (schedule w changes) := by
  induction changes generalizing w with
  | nil => exact fun _ _ _ => le_rfl
  | cons p xs ih =>
    rcases p with ⟨s, a⟩
    intro i j hij
    simp only [schedule]
    split_ifs with hj hi hi
    · exact le_rfl
    · omega
    · exact (schedule_le _ _ _).trans (min_le_left _ _)
    · exact ih _ hij

private theorem all_of (n a : ℕ) (p : ℕ → Bool)
    (h : ∀ i, a ≤ i → i < a + n → p i = true) :
    allFrom p a n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allFrom, Bool.and_eq_true]
    exact ⟨ih (fun i hil hih => h i hil (by omega)), h _ (by omega) (by omega)⟩

theorem constant_clip (v c : ℕ) :
    StaircaseLists.check (fun _ => c) (fun _ => v) v c = true := by
  unfold StaircaseLists.check
  apply all_of
  intro i _ hi
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (le_refl _), ?_⟩
  exact all_of _ _ _ (fun _ _ _ => decide_eq_true (show i ≤ v by omega))

theorem grade {v u b J : ℕ} (W : ℕ → ℕ)
    (h : allFrom (fun t => decide (u * t + b * W t ≤ J)) 0 (v + 1) = true) :
    ∀ t ≤ v, u * t + b * W t ≤ J := by
  intro t ht
  exact of_decide_eq_true (allFrom_spec h t (Nat.zero_le _) (by omega))

def terminal (m w t : ℕ) :=
  if m + w ≤ t then 0 else ThirdTriangularTail.count (m + w - t) w

def tailCheck (m v z : ℕ) (W : ℕ → ℕ) : Bool :=
  allFrom (fun t => decide (W t ≤ t ∧ 2 * (m + W t - t) ≤ W t)) (v + 1) z

def tailSum (m v z : ℕ) (W : ℕ → ℕ) : ℕ :=
  sumTo (fun i => terminal m (W (v + 1 + i)) (v + 1 + i)) z

theorem split_rank (m w v z : ℕ) (W : ℕ → ℕ)
    (hc : ∀ t ≤ v, W t = w)
    (ht : tailCheck m v z W = true) :
    LayeredTriangularThree.fast m W (v + z) =
      TriangularThree.fast m w v + tailSum m v z W := by
  rw [ThirdTriangularTail.constant_prefix m w v z W hc, tailSum, sumTo_eq, sumTo_eq]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  unfold tailCheck at ht
  obtain ⟨hle, hlt⟩ := of_decide_eq_true
    (allFrom_spec ht (v + 1 + i) (by omega) (by omega))
  unfold terminal
  split
  · exact ThirdTriangularTail.layer_zero _ _ _ (by assumption)
  · exact ThirdTriangularTail.layer_terminal _ _ _ hle hlt

#print axioms antitone
#print axioms constant_clip
#print axioms grade
#print axioms split_rank
end ProximityGap.LayerBounds
