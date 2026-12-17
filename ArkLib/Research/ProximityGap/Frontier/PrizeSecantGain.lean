/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Pairwise common annihilators and asymmetric contraction

The geometric translation to subspaces and the derivation of the path formula
are written in `pp26-secantgain.md`. The equal-intersection step, rank gap,
and numerical comparisons here are independent of the Python verifier.
-/
set_option autoImplicit false

namespace ProximityGap.PrizeSecantGain

open Module

/-- When each pair shares the whole dimension of the contracted dual defect,
the basis has one common defect of that dimension. -/
theorem common_defect {k W I : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (E : I → Submodule k W) (i : I) (w : ℕ)
    (hr : ∀ j, finrank k (E j) = w)
    (hp : ∀ j, w ≤ finrank k ↥(E i ⊓ E j)) :
    finrank k ↥(⨅ j, E j) = w := by
  have h : E i ≤ ⨅ j, E j := by
    refine le_iInf fun j => ?_
    have he : E i ⊓ E j = E i := Submodule.eq_of_le_of_finrank_le inf_le_left
      ((hr i).le.trans (hp j))
    exact inf_eq_left.mp he
  rw [le_antisymm (iInf_le E i) h]
  exact hr i

/-- Contracting twice by the anchor separates the dual subspace. This forces
the normalized operators to commute, hence their prescribed values agree
on all pairwise overlaps. -/
theorem coherence {I W Y Z : Type*} (a : I) (T : I → W → W)
    (C : I → W → Y) (D : I → Y → Z)
    (hT : ∀ i w, C a (T i w) = C i w)
    (hcomm : ∀ i j w, D i (C j w) = D j (C i w))
    (hinj : Function.Injective (fun w => D a (C a w))) :
    ∀ i j w, C i (T j w) = C j (T i w) := by
  intro i j w
  have ht : T i (T j w) = T j (T i w) := by
    apply hinj
    change D a (C a (T i (T j w))) = D a (C a (T j (T i w)))
    rw [hT, hT, hcomm a i, hcomm a j, hT, hT, hcomm i j]
  rw [← hT i, ← hT j, ht]

/-- Given a lift on two coprime sections, the comparison maps determine
each further restriction uniquely. This checks the simultaneous extension
step, separately from the existence of the two-section lift. -/
theorem glue {I P W Y : Type*} (a b : I) (C : I → P → W) (D : I → W → Y)
    (hcomm : ∀ i j v, D i (C j v) = D j (C i v))
    (hsep : ∀ x y, D a x = D a y → D b x = D b y → x = y)
    (t : I → W) (hcoh : ∀ i j, D i (t j) = D j (t i))
    (v : P) (ha : C a v = t a) (hb : C b v = t b) :
    ∀ i, C i v = t i := by
  intro i
  apply hsep
  · rw [hcomm, ha, hcoh]
  · rw [hcomm, hb, hcoh]

/-- The opposing pencil forces one more dimension than the common-annihilator
upper bound for the secant with index k+2. -/
theorem incompatible {k m rank : ℕ} (hm : 2 ≤ m)
    (hupper : rank ≤ m + (2*k+1))
    (hlower : 2*(k+2)+(m-2) ≤ rank) : False := by
  omega

/-- A nondecreasing integral concave sequence grows by at least one
until reaching its endpoint. -/
theorem climb {f : ℕ → ℕ} {n b : ℕ}
    (mono : ∀ a, b ≤ a → a < n → f a ≤ f (a+1))
    (conc : ∀ a, b ≤ a → a+2 ≤ n → f a+f (a+2) ≤ 2*f (a+1)) :
    ∀ i, b ≤ i → i ≤ n → min (f b + (i-b)) (f n) ≤ f i := by
  have flat (a : ℕ) (ha : b ≤ a) (han : a < n) (he : f a = f (a+1)) :
      f n ≤ f a := by
    have step : ∀ j, a ≤ j → j < n → f j = f a ∧ f (j+1) = f a := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => ⟨rfl, he.symm⟩
      | succ j hj ih =>
        intro hjn
        obtain ⟨h1,h2⟩ := ih (by omega)
        have h3 : f j + f (j+1+1) ≤ 2*f (j+1) := conc j (by omega) (by omega)
        have h4 := mono (j+1) (by omega) hjn
        exact ⟨h2, by omega⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact (step j (by omega) (by omega)).2.le
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro; simp
  | succ i hi ih =>
    intro hin
    have h := mono i hi hin
    have hu := ih (by omega)
    by_cases he : f i = f (i+1)
    · have := flat i hi hin he
      omega
    · omega

def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def budget : ℕ := 154095187621958656428822154526901524485

/-- Total of the paths from (i,j) as j ranges from 3 through b. -/
def column (r i b : ℕ) : ℕ :=
  binom (132-i) (r-i+1) - binom (134-i-b) (r-i+1)

/-- Dimension left after a steps of the packed chain partition. -/
def tailDim (m p L a : ℕ) : ℕ :=
  ((List.range p).map fun h => 1 + min (L-1) (m-p-h*(L-1)) - a).sum

/-- Zero denotes the unbounded chain case. -/
def pencil (r p L : ℕ) : ℕ :=
  if L = 0 then binom 132 (r-1) + binom (133-p) r
  else ((List.range L).map fun a => binom (r-2+tailDim (134-r) p L a) (r-1)).sum

def path (r p q L : ℕ) : ℕ :=
  pencil r p L -
    ((List.range (q-2)).map fun t => binom (129-t) (r-3-t)).sum -
    column r 3 (134-r) - column r 3 (p-1) -
    ((List.range (q-5)).map fun t =>
      column r (t+4) (if t+4 ≤ q-p+2 then 134-r else q+1-(t+4))).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Exact height and plane comparisons and the first three excluded sectors. -/
theorem outer_checks :
    524287869 / 6291522 = 83 ∧
    524287869 / (4 * 6291522) + 1 = 21 ∧
    524287869 / (5 * 6291522) + 1 = 17 ∧
    ((List.range 10).all fun t => decide (
      binom 136 (71-t) < (72-t)*budget ∧
      binom 142 (71-t) < binom (73-t) 2*budget ∧
      ((t = 0 ∨ 6 ≤ t) → binom 137 (71-t) < (72-t)*budget))) = true ∧
    path 62 5 8 0 = 141908301689146802137835648914740724119 ∧
    path 70 5 8 0 = 150429971865935830429364617672637069469 ∧
    path 71 5 8 0 = 132756651406344578574961328219886588681 ∧
    path 62 5 8 0 < budget ∧ path 70 5 8 0 < budget ∧ path 71 5 8 0 < budget := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- Numerical implication of the cubic quotient for message defect three. -/
theorem three_checks :
    ((List.range 10).all fun t =>
      let r := t+62
      decide (path r 5 (if r ≤ 64 then 11 else 10) 21 ≤ budget ↔
        r ≤ 64 ∨ 69 ≤ r)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
/-- Precise survivors at message defect four for each locator-degree input. -/
theorem four_checks :
    ((List.range 10).all fun t =>
      let r := t+62
      decide ((path r 6 10 17 ≤ budget ↔ r ≠ 66 ∧ r ≠ 67) ∧
        (path r 6 11 17 ≤ budget ↔ r ≠ 66) ∧ path r 6 12 17 ≤ budget)) = true ∧
    path 66 6 12 17 = 153706511277521587314616254224696357450 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- A seven-root growth bound with ten locator roots suffices on every split. -/
theorem five_checks :
    ((List.range 10).all fun t => decide (path (t+62) 7 10 0 ≤ budget)) = true ∧
    path 66 7 10 0 = 152898657406538036626065937717686053889 := by
  decide +kernel

#print axioms common_defect
#print axioms coherence
#print axioms glue
#print axioms incompatible
#print axioms climb
#print axioms binom_eq
#print axioms outer_checks
#print axioms three_checks
#print axioms four_checks
#print axioms five_checks

end ProximityGap.PrizeSecantGain
