/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib

/-!
# S16 lane 11: the exact cross-level (quadratic) recursion of subgroup periods along an
index-two tower step, and why the resulting barrier estimate is circular

Swarm 2026-12-16, lane 11 (low moments / multiplicative chaos / branching structure).

## Setting

`H` is a finite multiplicative subgroup of a commutative ring `F` (`IsMulSubgroup`), `ψ` an
additive character of `F` into a commutative ring `R`, and
`S_b = subgroupSum ψ H b = ∑_{w ∈ H} ψ (b * w)` the subgroup period.  A tower step is an
element `ζ` with `ζ * ζ ∈ H` (for `H = μ_m ⊂ F_p^×`, `m` a power of two, `ζ` a generator of
`μ_{2m}`).  The two *children* of the parent coset `b·(H ∪ ζH)` are `S_b` and `S_{bζ}`; the
parent period and the quadratic-twisted parent period are

* `parentSum ψ H ζ b = S_b + S_{bζ}`  (`= subgroupSum ψ (H ∪ ζH) b`, `parentSum_eq_union`),
* `twistSum ψ H ζ b  = S_b - S_{bζ}`.

The in-tree tower files (`_wf407_tower.eta_fold`, `Sweep_A12_PhaseAlignmentTower`,
`_DyadicParallelogramInvariant`, `_R348PeriodSquareRecursion`) contain the *sum* of the
children, the parallelogram law and the same-level square recursion
`S_b S_{-b} = ∑_v S_{b(1-v)}`; R348 records the latter as scale preserving ("no descent").
This file adds the missing cross-level statement: the *product* of the two children is a
linear form in parent-level periods.

## Proven here (no hypothesis beyond the stated ones; no character-sum input)

* `subgroupSum_mul` : the product formula `S_b * S_c = ∑_{u ∈ H} S_{b + c u}` for all `b c`
  (R348's square recursion is the case `c = -b`).
* `sibling_mul_eq_sum_child` : `S_b * S_{bζ} = ∑_{u ∈ H} S_{b (1 + ζ u)}`.
* `sum_parent_shifted_coset` : **the cross-level identity**
  `∑_{u ∈ H} P_{b (1 + ζ u)} = 2 * (S_b * S_{bζ})`, `P = parentSum`.  It needs `ζ * ζ ∈ H`.
* `twist_sq_eq_parent` : `(S_b - S_{bζ})^2 = P_b^2 - 2 * ∑_{u ∈ H} P_{b (1 + ζ u)}`: the
  squared quadratic-twisted period is a polynomial in *untwisted* parent-level periods.
* `child_quadratic`, `child_quadratic'` : both children are roots of
  `2 X^2 - 2 P_b X + ∑_{u ∈ H} P_{b (1 + ζ u)}`.  This is the Gauss construction of the
  period tower by successive quadratic equations: the level-`m` family is determined, up to
  one sign per parent, by the level-`2m` family.
* `sibling_meanSq_eq_parent` : `S_b S_{-b} + S_{bζ} S_{-bζ} = ∑_{u ∈ H} P_{b (1 - u)}`: the
  mean square of the two children of a parent (the conditional second moment of the Haar
  martingale on the coset tree) is a parent-level linear form.
* `norm_child_le_parent_barrier` (over `ℂ`): the one-sided tower estimate
  `‖S_b‖ ≤ (‖P_b‖ + √(‖P_b‖^2 + 2 ‖∑_{u ∈ H} P_{b (1 + ζ u)}‖)) / 2`.

## The obstruction (reusable; this is the no-go half)

* `max_abs_eq_half_parallelogram` : for real `a b`, `max |a| |b| = (|a + b| + |a - b|) / 2`.
* `barrier_tight` : for real `a b`,
  `(|a + b| + √((a + b)^2 - 2 * (2 * (a * b)))) / 2 = max |a| |b|`.

Together with `sum_parent_shifted_coset` this says that for real periods (the case
`-1 ∈ H`) the estimate `norm_child_le_parent_barrier` is an *equality* for the larger child:
it has zero loss, and its only non-parent-sup input, the shifted-coset sum
`∑_{u ∈ H} P_{b (1 + ζ u)}`, is identically twice the sibling product.  Hence any bound
`|∑_{u ∈ H} P_{b (1 + ζ u)}| ≤ 2 κ` is the same statement as `|S_b S_{bζ}| ≤ κ`, and with the
target sizes `sup |P| ≤ √(2 m L)`, `κ ≤ m L` the estimate returns
`sup |S| ≤ ((√2 + √6) / 2) √(m L)`: the constant inflates by `(√2 + √6)/2 ≈ 1.93` per
level (`barrier_inflation`), so the recursion cannot be iterated down the tower.  The tower
transports the square-root wall from one level to the next without loss and without gain.

## Not proven here

No bound on any period is proved.  Nothing in this file touches the production targets;
it is an exact identity package plus an obstruction lemma.

Probe: `scripts/probes/s16_l11_tower_recursion.py` checks every identity above in exact
integer arithmetic in the group ring `ℤ[F_p]` (no floating point).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArkLib.ProximityGap.Frontier.S16L11TowerQuadraticRecursion

open Finset

/-! ## §1 Definitions (local restatement, as in `_R348PeriodSquareRecursion`) -/

/-- `subgroupSum ψ H b = ∑_{w ∈ H} ψ (b * w)`, the subgroup period at frequency `b`. -/
def subgroupSum {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) (H : Finset F) (b : F) : R :=
  ∑ w ∈ H, ψ (b * w)

/-- `H` is a finite subgroup of the multiplicative monoid of `F`. -/
structure IsMulSubgroup {F : Type*} [CommRing F] (H : Finset F) : Prop where
  one_mem : (1 : F) ∈ H
  mul_mem : ∀ u ∈ H, ∀ v ∈ H, u * v ∈ H
  exists_inv : ∀ u ∈ H, ∃ v ∈ H, u * v = 1

/-- The parent period of the tower step `ζ`: the sum of the two children. -/
def parentSum {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) (H : Finset F) (ζ b : F) : R :=
  subgroupSum ψ H b + subgroupSum ψ H (b * ζ)

/-- The quadratic-twisted parent period: the difference of the two children. -/
def twistSum {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) (H : Finset F) (ζ b : F) : R :=
  subgroupSum ψ H b - subgroupSum ψ H (b * ζ)

/-- Left multiplication by a fixed `w ∈ H` permutes `H`. -/
theorem sum_reindex_mulLeft {F R : Type*} [CommRing F] [AddCommMonoid R]
    {H : Finset F} (hH : IsMulSubgroup H) {w : F} (hw : w ∈ H) (f : F → R) :
    ∑ v ∈ H, f (w * v) = ∑ u ∈ H, f u := by
  obtain ⟨wi, hwi, hwwi⟩ := hH.exists_inv w hw
  exact Finset.sum_bij' (fun v _ => w * v) (fun u _ => wi * u)
    (fun v hv => hH.mul_mem w hw v hv)
    (fun u hu => hH.mul_mem wi hwi u hu)
    (fun v hv => by show wi * (w * v) = v; rw [← mul_assoc, mul_comm wi w, hwwi, one_mul])
    (fun u hu => by show w * (wi * u) = u; rw [← mul_assoc, hwwi, one_mul])
    (fun v hv => rfl)

/-- The parent period is the subgroup period of `H ∪ ζH` when the two cosets are disjoint and
multiplication by `ζ` is injective on `H`. -/
theorem parentSum_eq_union {F R : Type*} [CommRing F] [DecidableEq F] [CommRing R]
    (ψ : AddChar F R) (H : Finset F) (ζ b : F)
    (hinj : Set.InjOn (fun x : F => ζ * x) (H : Set F))
    (hdisj : Disjoint H (H.image fun x => ζ * x)) :
    subgroupSum ψ (H ∪ H.image fun x => ζ * x) b = parentSum ψ H ζ b := by
  unfold parentSum subgroupSum
  rw [Finset.sum_union hdisj, Finset.sum_image hinj]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc]

/-! ## §2 The product formula and the cross-level identity -/

/-- **Product formula.** `S_b * S_c = ∑_{u ∈ H} S_{b + c u}`. -/
theorem subgroupSum_mul {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) {H : Finset F} (hH : IsMulSubgroup H) (b c : F) :
    subgroupSum ψ H b * subgroupSum ψ H c = ∑ u ∈ H, subgroupSum ψ H (b + c * u) := by
  unfold subgroupSum
  rw [Finset.sum_mul_sum]
  have h1 : ∀ w ∈ H, ∑ y ∈ H, ψ (b * w) * ψ (c * y) = ∑ u ∈ H, ψ ((b + c * u) * w) := by
    intro w hw
    rw [← sum_reindex_mulLeft hH hw (fun y => ψ (b * w) * ψ (c * y))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

/-- The sibling product as a sum of child-level periods over the shifted coset `1 + ζH`. -/
theorem sibling_mul_eq_sum_child {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) {H : Finset F} (hH : IsMulSubgroup H) (ζ b : F) :
    subgroupSum ψ H b * subgroupSum ψ H (b * ζ)
      = ∑ u ∈ H, subgroupSum ψ H (b * (1 + ζ * u)) := by
  rw [subgroupSum_mul ψ hH b (b * ζ)]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  ring

/-- The same product, expanded in the other order: a sum over the shifted coset `ζ + H`. -/
theorem sibling_mul_eq_sum_child' {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) {H : Finset F} (hH : IsMulSubgroup H) (ζ b : F) :
    subgroupSum ψ H (b * ζ) * subgroupSum ψ H b
      = ∑ u ∈ H, subgroupSum ψ H (b * (ζ + u)) := by
  rw [subgroupSum_mul ψ hH (b * ζ) b]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  ring

/-- **Cross-level identity.** If `ζ * ζ ∈ H`, the sum of the parent periods over the shifted
coset `b (1 + ζH)` is twice the product of the two children of `b`. -/
theorem sum_parent_shifted_coset {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) {H : Finset F} (hH : IsMulSubgroup H) {ζ : F} (hζ : ζ * ζ ∈ H)
    (b : F) :
    ∑ u ∈ H, parentSum ψ H ζ (b * (1 + ζ * u))
      = 2 * (subgroupSum ψ H b * subgroupSum ψ H (b * ζ)) := by
  unfold parentSum
  rw [Finset.sum_add_distrib, ← sibling_mul_eq_sum_child ψ hH ζ b]
  have h2 : ∑ u ∈ H, subgroupSum ψ H (b * (1 + ζ * u) * ζ)
      = subgroupSum ψ H (b * ζ) * subgroupSum ψ H b := by
    rw [sibling_mul_eq_sum_child' ψ hH ζ b,
      ← sum_reindex_mulLeft hH hζ (fun w => subgroupSum ψ H (b * (ζ + w)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    ring
  rw [h2]
  ring

/-- **Discriminant identity.** The squared quadratic-twisted period is a polynomial in
untwisted parent-level periods. -/
theorem twist_sq_eq_parent {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) {H : Finset F} (hH : IsMulSubgroup H) {ζ : F} (hζ : ζ * ζ ∈ H)
    (b : F) :
    twistSum ψ H ζ b ^ 2
      = parentSum ψ H ζ b ^ 2 - 2 * ∑ u ∈ H, parentSum ψ H ζ (b * (1 + ζ * u)) := by
  rw [sum_parent_shifted_coset ψ hH hζ b]
  unfold twistSum parentSum
  ring

/-- The first child is a root of `2 X^2 - 2 P_b X + ∑_{u ∈ H} P_{b (1 + ζ u)}`. -/
theorem child_quadratic {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) {H : Finset F} (hH : IsMulSubgroup H) {ζ : F} (hζ : ζ * ζ ∈ H)
    (b : F) :
    2 * subgroupSum ψ H b ^ 2 - 2 * parentSum ψ H ζ b * subgroupSum ψ H b
      + ∑ u ∈ H, parentSum ψ H ζ (b * (1 + ζ * u)) = 0 := by
  rw [sum_parent_shifted_coset ψ hH hζ b]
  unfold parentSum
  ring

/-- The second child is a root of the same quadratic. -/
theorem child_quadratic' {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) {H : Finset F} (hH : IsMulSubgroup H) {ζ : F} (hζ : ζ * ζ ∈ H)
    (b : F) :
    2 * subgroupSum ψ H (b * ζ) ^ 2 - 2 * parentSum ψ H ζ b * subgroupSum ψ H (b * ζ)
      + ∑ u ∈ H, parentSum ψ H ζ (b * (1 + ζ * u)) = 0 := by
  rw [sum_parent_shifted_coset ψ hH hζ b]
  unfold parentSum
  ring

/-- **Conditional second moment.** The mean square of the two children of a parent is a
parent-level linear form over the shifted set `b (1 - H)`. -/
theorem sibling_meanSq_eq_parent {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) {H : Finset F} (hH : IsMulSubgroup H) (ζ b : F) :
    subgroupSum ψ H b * subgroupSum ψ H (-b)
        + subgroupSum ψ H (b * ζ) * subgroupSum ψ H (-(b * ζ))
      = ∑ u ∈ H, parentSum ψ H ζ (b * (1 - u)) := by
  unfold parentSum
  rw [Finset.sum_add_distrib, subgroupSum_mul ψ hH b (-b),
    subgroupSum_mul ψ hH (b * ζ) (-(b * ζ))]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    ring
  · refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    ring

/-! ## §3 The one-sided tower estimate over `ℂ` -/

/-- **One-sided tower estimate.** A child period is bounded by parent-level data: the parent
period at `b` and the parent periods on the shifted coset `b (1 + ζH)`. -/
theorem norm_child_le_parent_barrier {F : Type*} [CommRing F]
    (ψ : AddChar F ℂ) {H : Finset F} (hH : IsMulSubgroup H) {ζ : F} (hζ : ζ * ζ ∈ H)
    (b : F) :
    ‖subgroupSum ψ H b‖
      ≤ (‖parentSum ψ H ζ b‖
          + Real.sqrt (‖parentSum ψ H ζ b‖ ^ 2
              + 2 * ‖∑ u ∈ H, parentSum ψ H ζ (b * (1 + ζ * u))‖)) / 2 := by
  set P := parentSum ψ H ζ b with hP
  set D := twistSum ψ H ζ b with hD
  set Q := ∑ u ∈ H, parentSum ψ H ζ (b * (1 + ζ * u)) with hQ
  have hsq : D ^ 2 = P ^ 2 - 2 * Q := twist_sq_eq_parent ψ hH hζ b
  have hDn : ‖D‖ ^ 2 ≤ ‖P‖ ^ 2 + 2 * ‖Q‖ := by
    have h1 : ‖D‖ ^ 2 = ‖P ^ 2 - 2 * Q‖ := by rw [← norm_pow, hsq]
    have h2 : ‖P ^ 2 - 2 * Q‖ ≤ ‖P ^ 2‖ + ‖2 * Q‖ := norm_sub_le _ _
    have h3 : ‖(2 : ℂ) * Q‖ = 2 * ‖Q‖ := by
      rw [norm_mul]; norm_num
    rw [h1]
    calc ‖P ^ 2 - 2 * Q‖ ≤ ‖P ^ 2‖ + ‖2 * Q‖ := h2
      _ = ‖P‖ ^ 2 + 2 * ‖Q‖ := by rw [norm_pow, h3]
  have hD' : ‖D‖ ≤ Real.sqrt (‖P‖ ^ 2 + 2 * ‖Q‖) :=
    Real.le_sqrt_of_sq_le hDn
  have hsum : (2 : ℂ) * subgroupSum ψ H b = P + D := by
    rw [hP, hD]; unfold parentSum twistSum; ring
  have h2n : 2 * ‖subgroupSum ψ H b‖ ≤ ‖P‖ + ‖D‖ := by
    have : ‖(2 : ℂ) * subgroupSum ψ H b‖ = 2 * ‖subgroupSum ψ H b‖ := by
      rw [norm_mul]; norm_num
    rw [← this, hsum]
    exact norm_add_le _ _
  linarith

/-! ## §4 The obstruction: for real periods the estimate is an identity -/

/-- For real `a b`, `max |a| |b| = (|a + b| + |a - b|) / 2`. -/
theorem max_abs_eq_half_parallelogram (a b : ℝ) :
    max |a| |b| = (|a + b| + |a - b|) / 2 := by
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
  rcases abs_cases (a + b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
  rcases abs_cases (a - b) with ⟨hab', _⟩ | ⟨hab', _⟩ <;>
  rcases max_cases |a| |b| with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
  rw [hm, hab, hab'] <;> rw [ha, hb] at * <;> linarith

/-- **Tightness of the tower estimate.** With `P = a + b` and the shifted-coset sum equal to
`2 * (a * b)` (which is what `sum_parent_shifted_coset` gives), the right-hand side of
`norm_child_le_parent_barrier`, with the sign of the shifted-coset sum kept, is exactly the
larger of the two children.  The estimate has no loss and no gain. -/
theorem barrier_tight (a b : ℝ) :
    (|a + b| + Real.sqrt ((a + b) ^ 2 - 2 * (2 * (a * b)))) / 2 = max |a| |b| := by
  have h : (a + b) ^ 2 - 2 * (2 * (a * b)) = (a - b) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs, max_abs_eq_half_parallelogram]

/-- The sibling product is controlled by the larger child: `|a b| ≤ (max |a| |b|)^2`.  So a
bound on the shifted-coset sum is implied by the bound it is meant to prove. -/
theorem abs_mul_le_max_sq (a b : ℝ) : |a * b| ≤ max |a| |b| ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _)
    (le_trans (abs_nonneg _) (le_max_left _ _))

/-- **Per-level inflation.** Feeding the target sizes `|P| ≤ √(2 X)` and `|a b| ≤ X` into the
tower estimate returns `max |a| |b| ≤ ((√2 + √6) / 2) √X`, and `(√2 + √6)/2 > 1.9`: the
constant in front of the square-root scale is not reproduced, so the estimate cannot be
iterated down the tower. -/
theorem barrier_inflation {a b X : ℝ} (hX : 0 ≤ X)
    (hP : |a + b| ≤ Real.sqrt (2 * X)) (hQ : |a * b| ≤ X) :
    max |a| |b| ≤ (Real.sqrt 2 + Real.sqrt 6) / 2 * Real.sqrt X := by
  rw [max_abs_eq_half_parallelogram]
  have hsq : (a - b) ^ 2 ≤ 6 * X := by
    have h1 : (a + b) ^ 2 ≤ 2 * X := by
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * X)
      calc (a + b) ^ 2 = |a + b| ^ 2 := (sq_abs _).symm
        _ ≤ Real.sqrt (2 * X) ^ 2 := by
            exact pow_le_pow_left₀ (abs_nonneg _) hP 2
        _ = 2 * X := this
    have h2 : -(a * b) ≤ X := le_trans (neg_le_abs _) hQ
    nlinarith
  have hD : |a - b| ≤ Real.sqrt (6 * X) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]; exact hsq
  have e2 : Real.sqrt (2 * X) = Real.sqrt 2 * Real.sqrt X :=
    Real.sqrt_mul (by norm_num) X
  have e6 : Real.sqrt (6 * X) = Real.sqrt 6 * Real.sqrt X :=
    Real.sqrt_mul (by norm_num) X
  rw [e2] at hP
  rw [e6] at hD
  linarith

/-- `(√2 + √6) / 2 > 19 / 10`: the per-level inflation factor of `barrier_inflation`. -/
theorem inflation_factor_gt : (19 : ℝ) / 10 < (Real.sqrt 2 + Real.sqrt 6) / 2 := by
  have h2 : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [show (1.41 : ℝ) = Real.sqrt (1.41 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h6 : (2.44 : ℝ) < Real.sqrt 6 := by
    rw [show (2.44 : ℝ) = Real.sqrt (2.44 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

#print axioms subgroupSum_mul
#print axioms sum_parent_shifted_coset
#print axioms twist_sq_eq_parent
#print axioms child_quadratic
#print axioms child_quadratic'
#print axioms sibling_meanSq_eq_parent
#print axioms parentSum_eq_union
#print axioms norm_child_le_parent_barrier
#print axioms barrier_tight
#print axioms barrier_inflation
#print axioms inflation_factor_gt

end ArkLib.ProximityGap.Frontier.S16L11TowerQuadraticRecursion
