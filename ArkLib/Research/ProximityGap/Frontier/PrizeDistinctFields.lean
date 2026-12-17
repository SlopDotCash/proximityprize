/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Whole-fibre contraction and the unequal-field comparison

This checks the dimension comparison after whole-fibre cuts, the eigenspace
budget, the integral rank propagation, and all production numerical bounds
from `pp26-distinctfields.md`. Generic fibre descent and the geometric
application, including the isolated-root argument, are written mathematics.
-/
set_option autoImplicit false

namespace ProximityGap.PrizeDistinctFields

open Module

/-- Distinct outside scalar coordinates consume independent locator dimensions. -/
theorem eigen_budget {k W I : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype I] (T : Module.End k W)
    (c : I → k) (hc : Function.Injective c) (E : I → Submodule k W)
    (hE : ∀ i, ∀ v ∈ E i, T v = c i • v) :
    ∑ i, finrank k (E i) ≤ finrank k W := by
  classical
  let p (i : I) := T.eigenspace (c i)
  have hind : iSupIndep p := T.eigenspaces_iSupIndep.comp hc
  have hbound := LinearMap.finrank_le_finrank_of_injective hind.dfinsupp_lsum_injective
  have hsum : ∑ i, finrank k (p i) ≤ finrank k W := by
    rw [← Module.finrank_directSum (R := k) (fun i : I => ↥(p i))]
    exact hbound
  refine (Finset.sum_le_sum fun i _ => Submodule.finrank_mono ?_).trans hsum
  intro v hv
  exact Module.End.mem_eigenspace_iff.mpr (hE i v hv)

/-- Fewer than three extra conditions after three fibres give a rank-one
step of excess one or two. The geometric descent of this line is separate. -/
theorem small_excess {a b c : ℕ} (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (hs : c < 6) :
    (b = a + 1 ∧ a ≤ 3) ∨ (c = b + 1 ∧ b = 4) := by
  omega

/-- `i` is the current message dimension minus one and `t` counts prior
whole-fibre cuts. Each path to degree zero has taken exactly `a` more cuts. -/
theorem fibre_contraction (w : ℕ → ℕ → ℕ → ℕ) (d : ℕ → ℕ)
    (hzero : ∀ i t, w 0 i t ≤ d t)
    (hone : ∀ a t, w (a+1) 0 t = 0)
    (hstep : ∀ a i t, w (a+1) (i+1) t ≤ w (a+1) i t + w a (i+1) (t+1)) :
    ∀ a i t, w a (i+1) t ≤ (i+a).choose a * d (t+a) := by
  intro a
  induction a with
  | zero =>
    intro i t
    simpa using hzero (i+1) t
  | succ a ih =>
    intro i
    induction i with
    | zero =>
      intro t
      have h := hstep a 0 t
      rw [hone, zero_add] at h
      apply h.trans
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih 0 (t+1)
    | succ i hj =>
      intro t
      apply (hstep a (i+1) t).trans
      have h := Nat.add_le_add (hj t) (ih (i+1) (t+1))
      rw [show t+1+a = t+(a+1) by omega, show i+1+a = i+a+1 by omega] at h
      rw [show i+1+(a+1) = i+(a+1)+1 by omega, Nat.choose_succ_succ', Nat.add_mul]
      rw [show i+a+1 = i+(a+1) by omega] at h
      omega

/-- Once a concave integral sequence has an increment at most one, all
following increments are at most one. -/
theorem slow_tail {f : ℕ → ℕ} {n i : ℕ}
    (hc : ∀ a, 2 ≤ a → a+2 ≤ n → f a + f (a+2) ≤ 2 * f (a+1))
    (hi : 2 ≤ i) (hin : i+1 ≤ n) (hs : f (i+1) ≤ f i + 1) :
    f n + (i+1) ≤ f (i+1) + n := by
  have aux : ∀ j, i ≤ j → j+1 ≤ n →
      f (j+1) ≤ f j + 1 ∧ f (j+1) + (i+1) ≤ f (i+1) + (j+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨hs, le_rfl⟩
    | succ k hk ih =>
      intro hkn
      obtain ⟨hstep, hsum⟩ := ih (by omega)
      have h : f k + f (k+1+1) ≤ 2 * f (k+1) := hc k (by omega) (by omega)
      constructor <;> omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (aux j (by omega) le_rfl).2

/-- The two pencil bounds force the entire useful part of row seven. -/
theorem row_seven {f : ℕ → ℕ} {m : ℕ}
    (hc : ∀ a, 2 ≤ a → a+2 ≤ m → f a + f (a+2) ≤ 2 * f (a+1))
    (h2 : 14 ≤ f 2) (hm : 2*m+5 ≤ f m) :
    ∀ j, 2 ≤ j → j+5 ≤ m → 2*j+10 ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => h2
  | succ k hk ih =>
    intro hkm
    have ht := ih (by omega)
    by_cases h : f (k+1) ≤ f k + 1
    · have hu := slow_tail hc hk (by omega) h
      omega
    · omega

/-- Concavity with integer increments propagates the seven-row bound. -/
theorem inner_rows {a b c d e j : ℕ}
    (h3 : 2*j+3 ≤ a) (h7 : 2*j+10 ≤ e)
    (h4 : a+c ≤ 2*b) (h5 : b+d ≤ 2*c) (h6 : c+e ≤ 2*d) :
    2*j+5 ≤ b ∧ 2*j+7 ≤ c ∧ 2*j+9 ≤ d := by
  omega

/-- Factorials give small kernel computations for the path counts. -/
def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def budget : ℕ := 154095187621958656428822154526901524485

def cap : ℕ := 149321369887915407299655464012044066185

def previous : ℕ := 140457559935390841199589537827082032850

def pathColumn (r i a b : ℕ) : ℕ :=
  binom (135-i-a) (r-i+1) - binom (134-i-b) (r-i+1)

def pathBound (r : ℕ) : ℕ :=
  binom 133 r - binom 132 r -
  ((List.range 5).map fun k => binom (129-k) (r-3-k)).sum -
  2 * pathColumn r 3 3 (134-r) -
  ((List.range 3).map fun k => pathColumn r (k+4) 3 (129-r)).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The exact crossing budget on every split in the initial interval. -/
theorem path_check :
    ((List.range 12).all fun k => decide (pathBound (k+61) ≤ cap ∧
      binom 130 (k+61) + 73 * binom 73 2 < cap)) = true ∧
    pathBound 67 = cap ∧ cap < budget := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Numerical margins for the exceptional eigenspace and projected-locator
cases. The isolated-root theorem used to get the latter inequality is written. -/
theorem exception_check :
    previous + 73 * 2^107 < cap ∧
    previous * 1024^72 + 2 * 73 * 2121^73 < cap * 1024^72 ∧
    cap + 4773817734043249129166690514857458300 = budget := by
  decide +kernel

#print axioms eigen_budget
#print axioms small_excess
#print axioms fibre_contraction
#print axioms slow_tail
#print axioms row_seven
#print axioms inner_rows
#print axioms binom_eq
#print axioms path_check
#print axioms exception_check

end ProximityGap.PrizeDistinctFields
