/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common integer weights from a minimum of the hit second moment

A convex combination of hit indicators minimizing the sum of coordinate
squares gives one set of site weights valid for every member of the family.
The projection argument is algebraic over an ordered field. Only the existence
step uses compactness over the reals.
-/

namespace ProximityGap.MinimumNormHits

open Finset

variable {ι R : Type*} [Fintype ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The squared Euclidean norm, expressed without square roots. -/
def energy (p : ι → R) : R := ∑ a, p a ^ 2

/-- A minimizer on a convex set gives a supporting linear functional.
The proof takes a single explicit step in the direction of the test point. -/
theorem supporting {K : Set (ι → R)} (hc : Convex R K) {p q : ι → R}
    (hp : p ∈ K) (hmin : IsMinOn energy K p) (hq : q ∈ K) :
    energy p ≤ ∑ a, p a * q a := by
  by_contra! h
  let g := energy p - ∑ a, p a * q a
  let d := ∑ a, (q a - p a) ^ 2
  have hg : 0 < g := sub_pos.mpr h
  have hd : 0 ≤ d := sum_nonneg fun _ _ => sq_nonneg _
  let t := g / (g + d)
  have hgd := add_pos_of_pos_of_nonneg hg hd
  have ht : 0 < t := div_pos hg hgd
  have ht' : t ≤ 1 := (div_le_one hgd).mpr (le_add_of_nonneg_right hd)
  have hstep := hc hp hq (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)
  have he : energy ((1 - t) • p + t • q) = energy p - 2 * t * g + t ^ 2 * d := by
    unfold g d energy
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hh : energy p ≤ energy ((1 - t) • p + t • q) := hmin hstep
  have htgd : t * (g + d) = g := div_mul_cancel₀ g hgd.ne'
  rw [he] at hh
  have htd : t * d ≤ g := by linarith only [htgd, mul_pos ht hg]
  linarith only [hh, mul_le_mul_of_nonneg_left htd ht.le, mul_pos ht hg]

variable [DecidableEq ι]

/-- Hit indicator with entries zero or one. -/
def hit (R : Type*) [Zero R] [One R] (I : Finset ι) (a : ι) : R :=
  if a ∈ I then 1 else 0

/-- The possible marginals of distributions on the marked hit sets. -/
def marginals (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (F : Finset (Finset ι)) : Set (ι → R) :=
  convexHull R (hit R '' (F : Set (Finset ι)))

omit [Fintype ι] in
/-- Every point of the hull really comes from a probability distribution
on the chosen family, so a bound valid for every distribution applies. -/
theorem distribution {F : Finset (Finset ι)} {p : ι → R} (hp : p ∈ marginals R F) :
    ∃ w : Finset ι → R, (∀ I ∈ F, 0 ≤ w I) ∧ (∑ I ∈ F, w I) = 1 ∧
      ∀ a, p a = ∑ I ∈ F, w I * hit R I a := by
  classical
  have hinj : Function.Injective (hit R : Finset ι → ι → R) := by
    intro I J he
    ext a
    have ha := congrFun he a
    by_cases hi : a ∈ I <;> by_cases hj : a ∈ J <;> simp [hit, hi, hj] at ha ⊢
  have hp' : p ∈ convexHull R (↑(F.image (hit R)) : Set (ι → R)) := by
    rw [coe_image]
    exact hp
  obtain ⟨w, hw, hsum, hvec⟩ := Finset.mem_convexHull'.mp hp'
  rw [sum_image hinj.injOn] at hsum hvec
  refine ⟨fun I => w (hit R I), fun I hi => hw _ (mem_image_of_mem _ hi), hsum, ?_⟩
  intro a
  rw [← hvec, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- Every marginal lies in the unit cube and has the common hit mass. -/
theorem mass {F : Finset (Finset ι)} {A : ℕ} {p : ι → R}
    (hsize : ∀ I ∈ F, I.card = A) (hp : p ∈ marginals R F) :
    (∀ a, 0 ≤ p a ∧ p a ≤ 1) ∧ (∑ a, p a) = A := by
  let K : Set (ι → R) := {x | (∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧ (∑ a, x a) = A}
  have hsub : hit R '' (F : Set (Finset ι)) ⊆ K := by
    rintro _ ⟨I, hi, rfl⟩
    constructor
    · intro a
      unfold hit
      split <;> simp
    · simp [hit, hsize I hi]
  have hconv : Convex R K := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    constructor
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1),
        (add_le_add (mul_le_of_le_one_right ha (hx i).2)
          (mul_le_of_le_one_right hb (hy i).2)).trans_eq hab⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
        ← mul_sum, hx', hy', ← add_mul, hab, one_mul]
  exact convexHull_min hsub hconv hp

/-- Centering subtracts the square of the mean times the number of sites. -/
theorem centered_energy {F : Finset (Finset ι)} {A : ℕ} {s : R} {p : ι → R}
    (hsize : ∀ I ∈ F, I.card = A) (hs : (A : R) = Fintype.card ι * s)
    (hp : p ∈ marginals R F) :
    (∑ a, (p a - s) ^ 2) = energy p - (A : R) * s := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    (mass hsize hp).2, sum_const, nsmul_eq_mul, card_univ, energy, hs]
  ring

/-- Every member of the family captures at least the full centered energy.
The equality A = n s avoids a division even when the site type is empty. -/
theorem centered_hits {F : Finset (Finset ι)} {A : ℕ} {s : R} {p : ι → R}
    (hsize : ∀ I ∈ F, I.card = A) (hs : (A : R) = Fintype.card ι * s)
    (hp : p ∈ marginals R F) (hmin : IsMinOn energy (marginals R F) p)
    {I : Finset ι} (hi : I ∈ F) :
    (∑ a, (p a - s) ^ 2) ≤ ∑ a ∈ I, (p a - s) := by
  have hi' : hit R I ∈ marginals R F :=
    subset_convexHull R _ ⟨I, hi, rfl⟩
  have h := supporting (convex_convexHull R _) hp hmin hi'
  have hdot : (∑ a, p a * hit R I a) = ∑ a ∈ I, p a := by simp [hit, mul_ite]
  rw [hdot] at h
  rw [centered_energy hsize hs hp, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize I hi]
  exact sub_le_sub_right h _

/-- Natural-number multiplicities with the same tilt and baseline at every site. -/
def orders [FloorSemiring R] (p : ι → R) (s base L : R) (a : ι) : ℕ :=
  ⌊base + L * (p a - s)⌋₊

/-- Flooring loses at most one unit for each selected hit. -/
theorem floor_hits [FloorSemiring R] {F : Finset (Finset ι)} {A : ℕ} {s : R} {p : ι → R}
    (hsize : ∀ I ∈ F, I.card = A) (hs : (A : R) = Fintype.card ι * s)
    (hp : p ∈ marginals R F) (hmin : IsMinOn energy (marginals R F) p)
    (base L : R) (hL : 0 ≤ L) {I : Finset ι} (hi : I ∈ F) :
    (base - 1) * A + L * (∑ a, (p a - s) ^ 2) ≤ (↑(∑ a ∈ I, orders p s base L a) : R) := by
  calc
    _ ≤ (base - 1) * A + L * ∑ a ∈ I, (p a - s) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (centered_hits hsize hs hp hmin hi) hL) _
    _ = ∑ a ∈ I, (base + L * (p a - s) - 1) := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        hsize I hi, ← mul_sum]
      ring
    _ ≤ _ := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun a _ => (Nat.sub_one_lt_floor _).le

/-- Compactness supplies a minimizer for a nonempty finite family. -/
theorem exists_minimizer {F : Finset (Finset ι)} (hne : F.Nonempty) :
    ∃ p ∈ marginals ℝ F, IsMinOn energy (marginals ℝ F) p := by
  have hc : IsCompact (marginals ℝ F) :=
    (F.finite_toSet.image (hit ℝ)).isCompact_convexHull ℝ
  obtain ⟨I, hi⟩ := hne
  have hmem : hit ℝ I ∈ marginals ℝ F := subset_convexHull ℝ _ ⟨I, hi, rfl⟩
  have hcont : Continuous (energy : (ι → ℝ) → ℝ) :=
    continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2
  exact hc.exists_isMinOn ⟨_, hmem⟩ hcont.continuousOn

/-- With a uniform second-moment lower bound, one choice of natural site
orders works for every hit set simultaneously. The baseline assumption
ensures that the inputs to the floor are nonnegative. -/
theorem exists_orders {F : Finset (Finset ι)} (hne : F.Nonempty) {A : ℕ}
    (hsize : ∀ I ∈ F, I.card = A) {s base L B : ℝ}
    (hs : (A : ℝ) = Fintype.card ι * s) (hL : 0 ≤ L) (hb : L * s ≤ base)
    (hbound : ∀ w : Finset ι → ℝ, (∀ I ∈ F, 0 ≤ w I) → (∑ I ∈ F, w I) = 1 →
      Fintype.card ι * B ≤ ∑ a, (∑ I ∈ F, w I * hit ℝ I a) ^ 2) :
    ∃ p ∈ marginals ℝ F, IsMinOn energy (marginals ℝ F) p ∧
      (∀ a, (orders p s base L a : ℝ) ≤ base + L * (p a - s)) ∧
      ∀ I ∈ F, (base - 1) * A + L * (Fintype.card ι * (B - s ^ 2)) ≤
        (↑(∑ a ∈ I, orders p s base L a) : ℝ) := by
  obtain ⟨p, hp, hmin⟩ := exists_minimizer hne
  obtain ⟨w, hw, hw₁, hpw⟩ := distribution hp
  have hmoment : Fintype.card ι * B ≤ energy p := by
    unfold energy
    simp_rw [hpw]
    exact hbound w hw hw₁
  refine ⟨p, hp, hmin, ?_, ?_⟩
  · intro a
    apply Nat.floor_le
    linarith only [hb, mul_nonneg hL ((mass hsize hp).1 a).1]
  · intro I hi
    have he : Fintype.card ι * (B - s ^ 2) ≤ ∑ a, (p a - s) ^ 2 := by
      rw [centered_energy hsize hs hp, hs]
      linarith only [hmoment]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left he hL) _).trans
      (floor_hits hsize hs hp hmin base L hL hi)

#print axioms exists_orders
#print axioms distribution
#print axioms centered_energy
#print axioms supporting
#print axioms mass
#print axioms centered_hits
#print axioms floor_hits
#print axioms exists_minimizer

end ProximityGap.MinimumNormHits
