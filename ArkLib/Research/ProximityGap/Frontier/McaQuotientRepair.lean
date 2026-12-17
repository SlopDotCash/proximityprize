/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaProjectionLoss

/-! # Repairing projected agreement on complete fibers

In divided-difference coordinates every erased site affects a separate
channel at just one quotient position. This suffices to restore scalar
interpolation even when every fiber contains holes. A common choice of
slots for the blanks gives deterministic gains and bounds witness loss.
-/

set_option autoImplicit false
namespace ProximityGap.McaQuotientRepair
open Finset
variable {F Y I J : Type} [Field F]

/-- Interpolation is recovered if each coordinate can fail once and
every site admits at least one undamaged coordinate of nonzero weight. -/
theorem repair [Fintype Y] [Nonempty Y]
    (C : Submodule F (Y → F)) (k : ℕ)
    (uniq : ∀ p ∈ C, ∀ q ∈ C, ∀ B : Finset Y,
      k ≤ B.card → (∀ x ∈ B, p x = q x) → p = q)
    (size : k + 2 ≤ Fintype.card Y)
    (a : Y → F) (c : J → F) (r : J → Y → F) (code : ∀ j, r j ∈ C)
    (E : J → Finset Y) (few : ∀ j, (E j).card ≤ 1)
    (fit : ∀ j y, y ∉ E j → r j y = c j * a y)
    (cover : ∀ y, ∃ j, c j ≠ 0 ∧ y ∉ E j) :
    a ∈ C := by
  classical
  let f (j : J) := (c j)⁻¹ • r j
  have mem (j : J) : f j ∈ C := C.smul_mem _ (code j)
  have eval (j : J) (hj : c j ≠ 0) (y : Y) (hy : y ∉ E j) : f j y = a y := by
    simp only [f, Pi.smul_apply, smul_eq_mul, fit j y hy, inv_mul_cancel_left₀ hj]
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨j,hj,_⟩ := cover y₀
  have eq : a = f j := by
    funext y
    obtain ⟨l,hl,out⟩ := cover y
    have big : k ≤ (univ \ (E j ∪ E l)).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have := card_union_le (E j) (E l)
      have := few j
      have := few l
      omega
    have same : f j = f l := by
      apply uniq _ (mem j) _ (mem l) _ big
      intro x hx
      have no := (mem_sdiff.mp hx).2
      rw [eval j hj x (fun h => no (mem_union_left _ h)),
        eval l hl x (fun h => no (mem_union_right _ h))]
    rw [same, eval l hl y out]
  exact eq.symm ▸ mem j

/-- Two tests at different physical sites can be prescribed independently
by a single affine choice of projection. -/
theorem interpolate (x y : F) (h : x ≠ y) (u v : J → F) :
    ∃ a b : J → F, (∀ j, a j + x * b j = u j) ∧
      (∀ j, a j + y * b j = v j) := by
  let b (j : J) := (u j - v j) / (x - y)
  refine ⟨fun j => u j - x * b j, b, fun j => sub_add_cancel _ _, ?_⟩
  intro j
  have eq : (x - y) * b j = u j - v j := by
    unfold b
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr h)
  linear_combination -eq

/-- Distinct original labels selected by nonzero discrepancies give a
nonvanishing determinant for the two tests. -/
theorem separate (u v a b t s : F) (ne : t ≠ s) (hv : v ≠ 0) (hb : b ≠ 0)
    (left : u + t * v = 0) (right : a + s * b = 0) : u * b ≠ a * v := by
  intro eq
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne) hv) hb
  linear_combination b * left - v * right - eq

/-- Reuse a common r-subset of slots across all the blocks. Each label
needs only one slot protected. The bound allows repeated requests. -/
theorem slots [Fintype I] [Fintype J] [DecidableEq J]
    (x : I → J) (r : ℕ) (pos : 1 ≤ r) (cap : r ≤ Fintype.card J) :
    ∃ B : Finset J, B.card = r ∧
      Fintype.card I * (Fintype.card J - r) ≤
        Fintype.card J * (univ.filter fun i => x i ∉ B).card := by
  classical
  let d := Fintype.card J
  let L := Fintype.card I
  let R := (univ : Finset J).powersetCard r
  let c := (d - 1).choose (r - 1)
  let count (B : Finset J) := (univ.filter fun i => x i ∉ B).card
  have reg : d * c = R.card * r := by
    have a := Nat.add_one_mul_choose_eq (d - 1) (r - 1)
    rw [Nat.sub_add_cancel (pos.trans cap), Nat.sub_add_cancel pos] at a
    simpa only [R, card_powersetCard, card_univ, c, d] using a
  have total : ∑ B ∈ R, (univ.filter fun i => x i ∈ B).card = L * c := by
    simp only [card_filter]
    rw [sum_comm]
    unfold R
    simp_rw [McaProjectionLoss.frequency pos]
    rw [sum_const, card_univ, smul_eq_mul]
  have sum : (∑ B ∈ R, count B) + L * c = R.card * L := by
    rw [← total, ← sum_add_distrib]
    have eq (B : Finset J) : count B + (univ.filter fun i => x i ∈ B).card = L := by
      unfold count L
      rw [add_comm, card_filter_add_card_filter_not, card_univ]
    simp_rw [eq, sum_const, smul_eq_mul]
  have eq : d * (∑ B ∈ R, count B) = R.card * (L * (d - r)) := by
    have eq' := congrArg (fun z => d * z) sum
    rw [mul_add, show d * (L * c) = R.card * L * r by rw [mul_left_comm, reg]; ring,
      show d * (R.card * L) = R.card * L * d by ring] at eq'
    rw [← mul_assoc, Nat.mul_sub]
    omega
  have rp : R.Nonempty := by
    rw [← card_pos, show R = (univ : Finset J).powersetCard r from rfl,
      card_powersetCard, card_univ]
    exact Nat.choose_pos cap
  by_contra! no
  have bad : ∑ B ∈ R, d * count B < ∑ _B ∈ R, L * (d - r) := by
    exact sum_lt_sum_of_nonempty rp fun B hb => no B (mem_powersetCard.mp hb).2
  rw [← mul_sum, eq, sum_const, smul_eq_mul] at bad
  exact (lt_irrefl _ bad)

/-- At one site, if every test gives equal projective outputs and
the first two-coordinate map is onto, the two maps are proportional.
This controls collisions between requests on the same physical site. -/
theorem proportional {V : Type} [AddCommGroup V] [Module F V]
    (a b c d : V →ₗ[F] F) (u v : V)
    (au : a u = 1) (bu : b u = 0) (av : a v = 0) (bv : b v = 1)
    (all : ∀ x, a x * d x = b x * c x) :
    ∃ t : F, ∀ x, c x = t * a x ∧ d x = t * b x := by
  have du : d u = 0 := by simpa [au, bu] using all u
  have cv : c v = 0 := by simpa [av, bv] using (all v).symm
  have eq : d v = c u := by simpa [au, bu, av, bv, du, cv] using all (u + v)
  refine ⟨c u, fun x => ?_⟩
  have h := all (x + u)
  have g := all (x + v)
  simp only [map_add, au, bu, av, bv, du, cv, eq] at h g
  constructor
  · linear_combination all x - g
  · linear_combination h - all x

/-- The weight for inputs admitting 132m cores when d is m or 2m. -/
theorem weight (L K W : ℕ)
    (cases :
      (L * (4194304 - 16383) ≤ 4194304 * K ∧ K * (4 * 4194304 + 124 * 16383) ≤ W) ∨
      (L * (8388608 - 65535) ≤ 8388608 * K ∧ K * (4 * 4194304 + 62 * 65535) ≤ W)) :
    L * 446682 * 4194304 ≤ 100000 * W ∧
    (0 < W → ∀ U : ℕ, 16 * U ≤ 65 * 4194304 * L → 100000 * U < 90949 * W) := by
  rcases cases with h | h <;> constructor
  · omega
  · intro pos U low
    omega
  · omega
  · intro pos U low
    omega

/-- The sharper ratio when d is twice m. -/
theorem doubleWeight (L K W U : ℕ)
    (count : L * (8388608 - 65535) ≤ 8388608 * K)
    (gain : K * (4 * 4194304 + 62 * 65535) ≤ W)
    (pos : 0 < W) (small : 16 * U ≤ 65 * 4194304 * L) :
    L * 492991 * 4194304 ≤ 100000 * W ∧ 100000 * U < 82406 * W := by
  omega

/-- All the tests needed for at most M projective labels fit at once. -/
theorem room (L : ℕ) (cap : L ≤ 154095187621958656428822154526901524486) :
    L + L * (L - 1) <
      52435875175126190479447740508185965837690552500527637822603658699938581184513 := by
  have h := Nat.mul_le_mul cap cap
  have t := Nat.mul_le_mul_left L (Nat.sub_le L 1)
  omega

end ProximityGap.McaQuotientRepair

#print axioms ProximityGap.McaQuotientRepair.repair
#print axioms ProximityGap.McaQuotientRepair.interpolate
#print axioms ProximityGap.McaQuotientRepair.separate
#print axioms ProximityGap.McaQuotientRepair.slots
#print axioms ProximityGap.McaQuotientRepair.proportional
#print axioms ProximityGap.McaQuotientRepair.weight
#print axioms ProximityGap.McaQuotientRepair.doubleWeight
#print axioms ProximityGap.McaQuotientRepair.room
