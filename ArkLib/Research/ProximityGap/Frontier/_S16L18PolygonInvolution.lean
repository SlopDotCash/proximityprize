/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 18)
-/
import ArkLib.Data.CodingTheory.HigherOrderMDSOrderThreeFail

/-!
# Lane 18 — pairs in involution and order-3 higher-MDS failures of Reed–Solomon frames

Three pairs `{a₁,b₁}, {a₂,b₂}, {a₃,b₃}` of field elements are *in involution* when the quadratics
`(Z - aᵢ)(Z - bᵢ)` are linearly dependent, i.e. when the three secants of the conic
`x ↦ (1 : x : x²)` through the pairs are concurrent (arXiv 2612.07795, Definition 2.4 and
Lemma 2.5).  For a dimension-three Reed–Solomon code this is exactly an MDS(3) violation.

## What is proved here (all characteristic-free, axiom-clean)

* `involutionDet` and `involutionDet_eq_det` — the closed form
  `(a₁-b₂)(a₂-b₃)(a₃-b₁) - (a₁-b₃)(a₂-b₁)(a₃-b₂)` of the `3 × 3` determinant
  (2612.07795, Lemma 2.6).
* Four explicit vanishing families, valid in every commutative ring:
  `involutionDet_commonProd` (**P**: equal products, chords of one parallel class),
  `involutionDet_antipodal` (**D**: three diameters),
  `involutionDet_mirror` (**M**: a diameter and two chords exchanged by the reflection in it),
  `involutionDet_doubling` (**T**: `{c, cSU}, {cS, cU²}, {cS², -cU}`; on the unit circle, the
  chords joining the points at angles `0, 2α+β`, `α, 2α+2β`, `2α, 2α+2β+γ` with `α+β+γ = π`).
  Prior art: the members of **D**, **M**, **T** whose concurrency point lies *inside* the circle
  are exactly the "trivial solutions" (arcs `U,X,V,Y,W,Z` in cyclic order, `U+V+W = 1/2`,
  `(X,Y,Z)` a permutation of `(U,V,W)`) of B. Poonen and M. Rubinstein, *The number of
  intersection points made by the diagonals of a regular polygon*, SIAM J. Discrete Math. 11
  (1998) 135–156, arXiv:math/9508209, Theorem 4(1): **D** is the arc pattern `U,W,V,U,W,V`,
  **M** is `U,U,V,W,W,V`, **T** is `U,U,V,V,W,W` (their Figure 3, "a surprising trivial solution
  for the 16-gon", is a member of **T**).  For `n = 2^ν` their nontrivial families and sporadic
  solutions need `6 ∣ n` and do not occur.  **P** (parallel classes) is classical.  Their paper
  treats interior points only: the members of **M** and **T** meeting *outside* the circle (e.g.
  the 16-gon chords `{1, ζ}, {ζ², ζ¹³}, {ζ³, ζ⁷}`) and the completeness statement below for
  exterior points and parallel triples are not covered there.
  For the group of `2^ν`-th roots of unity in characteristic `0` these four families are **all**
  the triples of pairwise disjoint pairs in involution (including concurrency outside the circle
  and parallel triples): exact probe `scripts/probes/s16_l18_polygon_concurrency.py`, and
  kernel-checked for `ν ≥ 4` as `triple_in_coset` in `_S16L18InvolutionLemmaThree.lean`.
* `reedSolomonFrame_not_isHigherMDS_three_of_involution` — three pairwise disjoint pairs of
  evaluation points in involution make the dimension-three Reed–Solomon frame fail order-3
  higher MDS.  This subsumes the in-tree `…_of_commonPairSum` criterion.
* Corollaries: `…_of_commonPairProd` (three disjoint pairs with a common product: every
  multiplicative subgroup with three disjoint pairs `{x, c/x}`, including subgroups of odd order,
  which have no antipodal pairs), and `…_of_doubling` (family **T**).
* `lift_sub`, `dickson_fold`, `involutionDet_lift`, `involutionDet_lift_of_involution`,
  `involutionDet_lift_antipodal` — the Dickson pencil `L_θ = {y + θ/y}` of foldable domains
  (the hyperbola lift of 2612.07795): closed form of the determinant on the lift, and the
  persistence of family **D** for every `θ`.
* `fold_three_codewords` — a domain-free form of the in-tree coset counterexample: any fold map
  `g` produces three polynomials of degree `≤ deg V + deg g` agreeing with one word on two fibres
  of `g` plus the zeros of `V` each.
* `weaklyPartitionConnected3_iff` — the three-vertex case of the weak-partition-connectivity
  condition of the agreement-hypergraph literature (Guo–Zhang, Alrabiah–Guruswami–Li) is, in the
  notation of the SYZ arc (`SYZ36.koszul_in_budget`, `SYZ37.koszul_out_of_budget_rate_half`),
  "the Koszul syzygy is out of budget for each of the three vertices, and the unknown count does
  not exceed the equation count".

## What is not proved here

Nothing in this file bounds a list size or a proximity threshold.  The classification of all
triples in involution on `μ_{2^ν}` and the bound "at most three chords through a non-dihedral
point" (the involution lemma IL₃ of `surveys/2026-11-29-list-inverse-theorem.md`) are not proved
in this file; they are kernel-checked in the companion file `_S16L18InvolutionLemmaThree.lean`.
-/

set_option autoImplicit false

open Finset Module ArkLib.HigherOrderMDS

namespace ArkLib.ProximityGap.Frontier.S16L18

/-! ## 1. The involution determinant and four vanishing families -/

section Identities

variable {R : Type*} [CommRing R]

/-- The involution determinant of three pairs (2612.07795, Lemma 2.6). -/
def involutionDet (a₁ b₁ a₂ b₂ a₃ b₃ : R) : R :=
  (a₁ - b₂) * (a₂ - b₃) * (a₃ - b₁) - (a₁ - b₃) * (a₂ - b₁) * (a₃ - b₂)

/-- Lemma 2.6 of 2612.07795: the closed form is the determinant of the coefficient matrix of the
three quadratics `(Z - aᵢ)(Z - bᵢ)`. -/
theorem involutionDet_eq_det (a₁ b₁ a₂ b₂ a₃ b₃ : R) :
    involutionDet a₁ b₁ a₂ b₂ a₃ b₃ =
      Matrix.det !![1, a₁ + b₁, a₁ * b₁; 1, a₂ + b₂, a₂ * b₂; 1, a₃ + b₃, a₃ * b₃] := by
  rw [Matrix.det_fin_three]
  simp [involutionDet]
  ring

/-- **Family P.**  Three pairs with a common product are in involution (the pairs exchanged by
`x ↦ c/x`; for points of a circle: three parallel chords). -/
theorem involutionDet_commonProd {a₁ b₁ a₂ b₂ a₃ b₃ c : R}
    (h₁ : a₁ * b₁ = c) (h₂ : a₂ * b₂ = c) (h₃ : a₃ * b₃ = c) :
    involutionDet a₁ b₁ a₂ b₂ a₃ b₃ = 0 := by
  unfold involutionDet
  linear_combination ((a₃ + b₃) - (a₂ + b₂)) * h₁ + ((a₁ + b₁) - (a₃ + b₃)) * h₂
    + ((a₂ + b₂) - (a₁ + b₁)) * h₃

/-- **Family D.**  Three antipodal pairs are in involution (the pairs exchanged by `x ↦ -x`). -/
theorem involutionDet_antipodal (a₁ a₂ a₃ : R) :
    involutionDet a₁ (-a₁) a₂ (-a₂) a₃ (-a₃) = 0 := by
  unfold involutionDet; ring

/-- **Family M.**  An antipodal pair `{d, -d}` together with two pairs exchanged by the reflection
`x ↦ d²/x` (written without inverses: `a₂ a₃ = d²`, `b₂ b₃ = d²`) is in involution. -/
theorem involutionDet_mirror {d a₂ b₂ a₃ b₃ : R}
    (ha : a₂ * a₃ = d ^ 2) (hb : b₂ * b₃ = d ^ 2) :
    involutionDet d (-d) a₂ b₂ a₃ b₃ = 0 := by
  unfold involutionDet
  linear_combination (b₃ - b₂) * ha + (a₃ - a₂) * hb

/-- **Family T.**  For all `c, S, U` the pairs `{c, cSU}`, `{cS, cU²}`, `{cS², -cU}` are in
involution.  Both products equal `c³ S (1 - U²)(S² - U²)`: the difference of squares is used once
on each side.  In a group of roots of unity containing `-1` this is a two-parameter family (up to
rotation) of concurrent chords that is not stabilised by any reflection or rotation. -/
theorem involutionDet_doubling (c S U : R) :
    involutionDet c (c * S * U) (c * S) (c * U ^ 2) (c * S ^ 2) (-(c * U)) = 0 := by
  unfold involutionDet; ring

/-- A concrete member of family **T** on `μ₁₆ ⊂ 𝔽₉₇` (`8` has order `16`): the pairs
`{8⁰, 8¹}, {8², 8¹³}, {8³, 8⁷} = {1, 8}, {64, 18}, {27, 12}` are in involution, although their
products `8, 85, 33` are distinct (not family P) and none of their sums `9, 82, 39` vanishes (no
diameter, so not families D or M).  The same exponent pattern is concurrent in characteristic `0`
(the three chords of the regular 16-gon meet at a point outside the circle on no symmetry axis). -/
theorem involutionDet_example_mod97 :
    involutionDet (1 : ZMod 97) 8 64 18 27 12 = 0 ∧ (8 : ZMod 97) ^ 8 = -1 ∧
      ((1 : ZMod 97) * 8 ≠ 64 * 18 ∧ (64 : ZMod 97) * 18 ≠ 27 * 12 ∧ (1 : ZMod 97) * 8 ≠ 27 * 12) ∧
      ((1 : ZMod 97) + 8 ≠ 0 ∧ (64 : ZMod 97) + 18 ≠ 0 ∧ (27 : ZMod 97) + 12 ≠ 0) := by
  unfold involutionDet
  decide

end Identities

/-! ## 2. Pairs in involution make the Reed–Solomon frame fail order-3 higher MDS -/

section Frame

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Common orthogonal vector ⟹ order-3 failure.**  If a nonzero `w = (w₀, w₁, w₂)` is orthogonal
to the three normals `(ab, -(a+b), 1)` of three pairwise disjoint pairs of evaluation points, it
lies in all three pair-spans of the dimension-three Reed–Solomon frame, whose generic intersection
is `0`. -/
theorem reedSolomonFrame_not_isHigherMDS_three_of_common_orthogonal
    {D : ι → K} (hD : Function.Injective D) {i₁ j₁ i₂ j₂ i₃ j₃ : ι}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (h₃ : i₃ ≠ j₃)
    (d₁₂ : Disjoint ({i₁, j₁} : Finset ι) {i₂, j₂})
    (d₁₃ : Disjoint ({i₁, j₁} : Finset ι) {i₃, j₃})
    (d₂₃ : Disjoint ({i₂, j₂} : Finset ι) {i₃, j₃})
    {w : Fin 3 → K} (hw : w ≠ 0)
    (o₁ : w 0 * (D i₁ * D j₁) - w 1 * (D i₁ + D j₁) + w 2 = 0)
    (o₂ : w 0 * (D i₂ * D j₂) - w 1 * (D i₂ + D j₂) + w 2 = 0)
    (o₃ : w 0 * (D i₃ * D j₃) - w 1 * (D i₃ + D j₃) + w 2 = 0) :
    ¬ IsHigherMDS K 3 (reedSolomonFrame D 3) := by
  set v := reedSolomonFrame D 3 with hvdef
  have hmds : IsMDSFrame K v := reedSolomonFrame_isMDS hD (by norm_num)
  -- a pair whose normal is orthogonal to `w` contains `w` in its span
  have mem_pair : ∀ (a b : ι), a ≠ b →
      w 0 * (D a * D b) - w 1 * (D a + D b) + w 2 = 0 →
      ∀ S : Finset ι, a ∈ S → b ∈ S → w ∈ frameSpan K v S := by
    intro a b hab ho S haS hbS
    have hDab : D a - D b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hD h))
    have hmem_a : v a ∈ frameSpan K v S :=
      Submodule.subset_span ⟨a, Finset.mem_coe.mpr haS, rfl⟩
    have hmem_b : v b ∈ frameSpan K v S :=
      Submodule.subset_span ⟨b, Finset.mem_coe.mpr hbS, rfl⟩
    have hscaled : (D a - D b) • w
        = (w 1 - D b * w 0) • v a + (D a * w 0 - w 1) • v b := by
      funext j
      fin_cases j
      · show (D a - D b) * w 0
            = (w 1 - D b * w 0) * D a ^ 0 + (D a * w 0 - w 1) * D b ^ 0
        ring
      · show (D a - D b) * w 1
            = (w 1 - D b * w 0) * D a ^ 1 + (D a * w 0 - w 1) * D b ^ 1
        ring
      · show (D a - D b) * w 2
            = (w 1 - D b * w 0) * D a ^ 2 + (D a * w 0 - w 1) * D b ^ 2
        linear_combination (D a - D b) * ho
    have hmem : (D a - D b) • w ∈ frameSpan K v S := by
      rw [hscaled]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem_a) (Submodule.smul_mem _ _ hmem_b)
    have hwsmul : w = (D a - D b)⁻¹ • ((D a - D b) • w) := by
      rw [smul_smul, inv_mul_cancel₀ hDab, one_smul]
    rw [hwsmul]
    exact Submodule.smul_mem _ _ hmem
  set J : Fin 3 → Finset ι := ![{i₁, j₁}, {i₂, j₂}, {i₃, j₃}] with hJdef
  have hcard : ∀ i, (J i).card = 2 := by
    intro i
    fin_cases i
    · exact Finset.card_pair h₁
    · exact Finset.card_pair h₂
    · exact Finset.card_pair h₃
  have hdisj : ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact d₁₂
        | exact d₁₃
        | exact d₂₃
        | exact d₁₂.symm
        | exact d₁₃.symm
        | exact d₂₃.symm
  have mem_w : ∀ i, w ∈ frameSpan K v (J i) := by
    intro i
    fin_cases i
    · exact mem_pair i₁ j₁ h₁ o₁ _ (by simp [hJdef]) (by simp [hJdef])
    · exact mem_pair i₂ j₂ h₂ o₂ _ (by simp [hJdef]) (by simp [hJdef])
    · exact mem_pair i₃ j₃ h₃ o₃ _ (by simp [hJdef]) (by simp [hJdef])
  apply not_higherMDS_of_not_generic (J := J)
  · intro i; rw [hcard i]; exact (by norm_num : (2 : ℕ) ≤ 3).trans_eq (by simp)
  · exact hdisj
  · intro hgen
    have hwmem : w ∈ ⨅ i, frameSpan K v (J i) := Submodule.mem_iInf _ |>.mpr mem_w
    have hbot : (⨅ i, frameSpan K v (J i)) ≠ ⊥ := fun h => by
      rw [h, Submodule.mem_bot] at hwmem; exact hw hwmem
    have hpos : 1 ≤ finrank K ↥(⨅ i, frameSpan K v (J i)) :=
      Submodule.one_le_finrank_iff.mpr hbot
    have hV : finrank K (Fin 3 → K) = 3 := by simp
    have hc : ∀ i, (J i).card ≤ finrank K (Fin 3 → K) := fun i => by rw [hV, hcard i]; norm_num
    rw [IsGenericInter, Fin.sum_univ_three, codim_frameSpan hmds (hc 0),
      codim_frameSpan hmds (hc 1), codim_frameSpan hmds (hc 2), codim, hV, hcard 0, hcard 1,
      hcard 2] at hgen
    omega

/-- **Pairs in involution ⟹ order-3 higher-MDS failure** (the "if" half of 2612.07795,
Lemma 2.5, in the in-tree frame language).  Three pairwise disjoint pairs of evaluation points
whose involution determinant vanishes make the dimension-three Reed–Solomon frame fail order-3
higher MDS, over every field. -/
theorem reedSolomonFrame_not_isHigherMDS_three_of_involution
    {D : ι → K} (hD : Function.Injective D) {i₁ j₁ i₂ j₂ i₃ j₃ : ι}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (h₃ : i₃ ≠ j₃)
    (d₁₂ : Disjoint ({i₁, j₁} : Finset ι) {i₂, j₂})
    (d₁₃ : Disjoint ({i₁, j₁} : Finset ι) {i₃, j₃})
    (d₂₃ : Disjoint ({i₂, j₂} : Finset ι) {i₃, j₃})
    (hinv : involutionDet (D i₁) (D j₁) (D i₂) (D j₂) (D i₃) (D j₃) = 0) :
    ¬ IsHigherMDS K 3 (reedSolomonFrame D 3) := by
  -- the cross product of the first two normals `(ab, -(a+b), 1)` is orthogonal to both, and
  -- orthogonal to the third exactly when the involution determinant vanishes
  have hw : (![(D i₂ + D j₂) - (D i₁ + D j₁), D i₂ * D j₂ - D i₁ * D j₁,
      (D i₁ + D j₁) * (D i₂ * D j₂) - (D i₁ * D j₁) * (D i₂ + D j₂)] : Fin 3 → K) ≠ 0 := by
    intro h
    have h0 : (D i₂ + D j₂) - (D i₁ + D j₁) = 0 := by simpa using congrFun h 0
    have h1 : D i₂ * D j₂ - D i₁ * D j₁ = 0 := by simpa using congrFun h 1
    have hprod : (D i₁ - D i₂) * (D i₁ - D j₂) = 0 := by
      linear_combination (-(D i₁)) * h0 + h1
    have hnot : i₁ ∉ ({i₂, j₂} : Finset ι) := Finset.disjoint_left.mp d₁₂ (by simp)
    rcases mul_eq_zero.mp hprod with hx | hx
    · exact hnot (by simp [hD (sub_eq_zero.mp hx)])
    · exact hnot (by simp [hD (sub_eq_zero.mp hx)])
  refine reedSolomonFrame_not_isHigherMDS_three_of_common_orthogonal hD h₁ h₂ h₃ d₁₂ d₁₃ d₂₃ hw
    ?_ ?_ ?_
  · show ((D i₂ + D j₂) - (D i₁ + D j₁)) * (D i₁ * D j₁)
        - (D i₂ * D j₂ - D i₁ * D j₁) * (D i₁ + D j₁)
        + ((D i₁ + D j₁) * (D i₂ * D j₂) - (D i₁ * D j₁) * (D i₂ + D j₂)) = 0
    ring
  · show ((D i₂ + D j₂) - (D i₁ + D j₁)) * (D i₂ * D j₂)
        - (D i₂ * D j₂ - D i₁ * D j₁) * (D i₂ + D j₂)
        + ((D i₁ + D j₁) * (D i₂ * D j₂) - (D i₁ * D j₁) * (D i₂ + D j₂)) = 0
    ring
  · show ((D i₂ + D j₂) - (D i₁ + D j₁)) * (D i₃ * D j₃)
        - (D i₂ * D j₂ - D i₁ * D j₁) * (D i₃ + D j₃)
        + ((D i₁ + D j₁) * (D i₂ * D j₂) - (D i₁ * D j₁) * (D i₂ + D j₂)) = 0
    unfold involutionDet at hinv
    linear_combination hinv

/-- **Multiplicative collision ⟹ order-3 failure.**  Three pairwise disjoint pairs of evaluation
points with a common *product* (the pairs `{x, c/x}` of a multiplicative group) make the
dimension-three Reed–Solomon frame fail order-3 higher MDS.  Unlike the antipodal criterion this
applies to subgroups of odd order. -/
theorem reedSolomonFrame_not_isHigherMDS_three_of_commonPairProd
    {D : ι → K} (hD : Function.Injective D) {i₁ j₁ i₂ j₂ i₃ j₃ : ι}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (h₃ : i₃ ≠ j₃)
    (d₁₂ : Disjoint ({i₁, j₁} : Finset ι) {i₂, j₂})
    (d₁₃ : Disjoint ({i₁, j₁} : Finset ι) {i₃, j₃})
    (d₂₃ : Disjoint ({i₂, j₂} : Finset ι) {i₃, j₃})
    {c : K} (p₁ : D i₁ * D j₁ = c) (p₂ : D i₂ * D j₂ = c) (p₃ : D i₃ * D j₃ = c) :
    ¬ IsHigherMDS K 3 (reedSolomonFrame D 3) :=
  reedSolomonFrame_not_isHigherMDS_three_of_involution hD h₁ h₂ h₃ d₁₂ d₁₃ d₂₃
    (involutionDet_commonProd p₁ p₂ p₃)

/-- **Family T ⟹ order-3 failure, in every characteristic.**  If the evaluation points contain
`c, cSU, cS, cU², cS², -cU` at six distinct indices, the dimension-three Reed–Solomon frame is not
order-3 higher MDS.  For a multiplicative subgroup containing `-1` (every smooth domain `μ_n`,
`n` even) every choice of `S, U` in the group with six distinct values gives such a failure, and
none of the three pairs need be antipodal or share a product. -/
theorem reedSolomonFrame_not_isHigherMDS_three_of_doubling
    {D : ι → K} (hD : Function.Injective D) {i₁ j₁ i₂ j₂ i₃ j₃ : ι}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (h₃ : i₃ ≠ j₃)
    (d₁₂ : Disjoint ({i₁, j₁} : Finset ι) {i₂, j₂})
    (d₁₃ : Disjoint ({i₁, j₁} : Finset ι) {i₃, j₃})
    (d₂₃ : Disjoint ({i₂, j₂} : Finset ι) {i₃, j₃})
    {c S U : K} (e₁ : D i₁ = c) (f₁ : D j₁ = c * S * U) (e₂ : D i₂ = c * S)
    (f₂ : D j₂ = c * U ^ 2) (e₃ : D i₃ = c * S ^ 2) (f₃ : D j₃ = -(c * U)) :
    ¬ IsHigherMDS K 3 (reedSolomonFrame D 3) :=
  reedSolomonFrame_not_isHigherMDS_three_of_involution hD h₁ h₂ h₃ d₁₂ d₁₃ d₂₃
    (by rw [e₁, f₁, e₂, f₂, e₃, f₃]; exact involutionDet_doubling c S U)

end Frame

/-! ## 3. The Dickson pencil of domains `L_θ = {y + θ / y}` (the hyperbola lift of 2612.07795)

`μ_n` is the fibre `θ = 0` of the pencil.  Every member is two-to-one foldable (`dickson_fold`),
every member keeps the antipodal failures (`involutionDet_lift_antipodal`), and on the lift each
chord difference acquires the factor `1 - θ / (a b)` (`lift_sub`), which is what separates the
families P, M, T (singular only at `θ = 0` and at most one further `θ`) from D. -/

section Lift

variable {K : Type*} [Field K]

/-- On the lift a difference of two points factors through the difference on the base. -/
theorem lift_sub {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (θ : K) :
    (a + θ / a) - (b + θ / b) = (a - b) * (1 - θ / (a * b)) := by
  field_simp
  ring

/-- The lift commutes with negation, so `L_θ = -L_θ` whenever the base set is symmetric. -/
theorem lift_neg (y θ : K) : -y + θ / -y = -(y + θ / y) := by
  rw [div_neg]; ring

/-- **Folding.**  `x ↦ x² - 2θ` (the Dickson polynomial `D₂(x, θ)`) maps `L_θ` onto `L_{θ²}`
over `y ↦ y²`: the lifted domains form a two-to-one folding tower exactly like `μ_{2^ν}`. -/
theorem dickson_fold {y : K} (hy : y ≠ 0) (θ : K) :
    (y + θ / y) ^ 2 - 2 * θ = y ^ 2 + θ ^ 2 / y ^ 2 := by
  field_simp
  ring

/-- **The involution determinant on the lift.**  With `L = (a₁-b₂)(a₂-b₃)(a₃-b₁)` and
`R = (a₁-b₃)(a₂-b₁)(a₃-b₂)` the determinant of the lifted pairs is
`L ∏ (1 - θ/(uv)) - R ∏ (1 - θ/(uv))`, the products over the three cross pairs of each side. -/
theorem involutionDet_lift {a₁ b₁ a₂ b₂ a₃ b₃ : K} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₃ : b₃ ≠ 0) (θ : K) :
    involutionDet (a₁ + θ / a₁) (b₁ + θ / b₁) (a₂ + θ / a₂) (b₂ + θ / b₂) (a₃ + θ / a₃)
        (b₃ + θ / b₃)
      = (a₁ - b₂) * (a₂ - b₃) * (a₃ - b₁)
            * ((1 - θ / (a₁ * b₂)) * (1 - θ / (a₂ * b₃)) * (1 - θ / (a₃ * b₁)))
          - (a₁ - b₃) * (a₂ - b₁) * (a₃ - b₂)
            * ((1 - θ / (a₁ * b₃)) * (1 - θ / (a₂ * b₁)) * (1 - θ / (a₃ * b₂))) := by
  unfold involutionDet
  rw [lift_sub ha₁ hb₂, lift_sub ha₂ hb₃, lift_sub ha₃ hb₁, lift_sub ha₁ hb₃, lift_sub ha₂ hb₁,
    lift_sub ha₃ hb₂]
  ring

/-- For pairs in involution on the base the lifted determinant is `L` times the difference of the
two cross-pair products: the lift stays singular at `θ` iff those two cubics in `θ` agree. -/
theorem involutionDet_lift_of_involution {a₁ b₁ a₂ b₂ a₃ b₃ : K} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₃ : b₃ ≠ 0) (θ : K)
    (h : involutionDet a₁ b₁ a₂ b₂ a₃ b₃ = 0) :
    involutionDet (a₁ + θ / a₁) (b₁ + θ / b₁) (a₂ + θ / a₂) (b₂ + θ / b₂) (a₃ + θ / a₃)
        (b₃ + θ / b₃)
      = (a₁ - b₂) * (a₂ - b₃) * (a₃ - b₁)
          * ((1 - θ / (a₁ * b₂)) * (1 - θ / (a₂ * b₃)) * (1 - θ / (a₃ * b₁))
            - (1 - θ / (a₁ * b₃)) * (1 - θ / (a₂ * b₁)) * (1 - θ / (a₃ * b₂))) := by
  rw [involutionDet_lift ha₁ hb₁ ha₂ hb₂ ha₃ hb₃]
  unfold involutionDet at h
  linear_combination
    ((1 - θ / (a₁ * b₃)) * (1 - θ / (a₂ * b₁)) * (1 - θ / (a₃ * b₂))) * h

/-- **Family D survives every lift.**  Three antipodal pairs stay in involution on `L_θ` for
every `θ`: this failure belongs to the folding symmetry `x ↦ -x`, not to the group law. -/
theorem involutionDet_lift_antipodal (a₁ a₂ a₃ θ : K) :
    involutionDet (a₁ + θ / a₁) (-a₁ + θ / -a₁) (a₂ + θ / a₂) (-a₂ + θ / -a₂) (a₃ + θ / a₃)
      (-a₃ + θ / -a₃) = 0 := by
  rw [lift_neg, lift_neg, lift_neg]
  exact involutionDet_antipodal _ _ _

end Lift

/-! ## 4. Dictionary arithmetic: weak partition connectivity = Koszul out of budget -/

/-- Weak partition connectivity, for dimension `k`, of the agreement hypergraph of **three**
codewords `A, B, C` around a received word (Guo–Zhang 2304.01403, Alrabiah–Guruswami–Li
2304.09445): vertices are the codewords, each position is the hyperedge of the codewords agreeing
with the word there.  With `mXY` the number of positions where both `X` and `Y` agree and `t` the
number where all three agree, the partition into three singletons contributes
`(mAB - t) + (mAC - t) + (mBC - t) + 2 t` and a partition `{X}, {Y, Z}` contributes
`mXY + mXZ - t`; the condition asks these to be at least `2 k` and `k`.  Written additively to
avoid truncated subtraction. -/
def WeaklyPartitionConnected3 (k mAB mAC mBC t : ℕ) : Prop :=
  2 * k + t ≤ mAB + mAC + mBC ∧ k + t ≤ mAB + mAC ∧ k + t ≤ mAB + mBC ∧ k + t ≤ mAC + mBC

/-- **Dictionary.**  For a band triple (`t ≤ mXY ≤ k - 1`) the three-codeword agreement
hypergraph is weakly partition connected iff (i) for each of the three vertices the Koszul syzygy
is *out* of the SYZ36 budget (`¬ (mXY + mXZ - t ≤ k - 1)`, the negation of the hypothesis of
`SYZ36.koszul_in_budget`; at rate `1/2` this is `SYZ37.koszul_out_of_budget_rate_half`), and
(ii) the number `∑ (k - mXY)` of cofactor unknowns of the reduced syzygy system does not exceed
the number `k - t` of coefficient equations.  So the generic-nonsingularity theorem of the
hypergraph literature applies exactly to the configurations the SYZ arc calls "interior band", and
its conclusion is `SYZ38.SylvesterInjective` for generic evaluation points. -/
theorem weaklyPartitionConnected3_iff (k mAB mAC mBC t : ℕ)
    (htAB : t ≤ mAB) (htAC : t ≤ mAC) (htBC : t ≤ mBC)
    (hAB : mAB ≤ k - 1) (hAC : mAC ≤ k - 1) (hBC : mBC ≤ k - 1) (hk : 1 ≤ k) :
    WeaklyPartitionConnected3 k mAB mAC mBC t ↔
      (¬ (mAB + mAC - t ≤ k - 1) ∧ ¬ (mAB + mBC - t ≤ k - 1) ∧ ¬ (mAC + mBC - t ≤ k - 1)) ∧
        (k - mAB) + (k - mAC) + (k - mBC) ≤ k - t := by
  unfold WeaklyPartitionConnected3
  omega

/-- In the tight case of the generalized Singleton bound (`mAB + mAC + mBC - t = 2k`, i.e. total
agreement `n + 2k` on a fully covered word) the reduced degrees `a, b, c` of the three locators
sum to `2 (budget + 1)` with `budget = k - 1 - t`, so by the degree-sum law `δ₁ + δ₂ = a + b + c`
(SYZ44/SYZ61–65) an in-budget syzygy exists iff the two generator degrees differ: for three
codewords, **MDS(3) at a tight configuration is exactly perfect Hilbert–Burch balance**. -/
theorem tight_mds3_iff_balanced (δ₁ δ₂ S budget : ℕ) (hsum : δ₁ + δ₂ = S) (hle : δ₁ ≤ δ₂)
    (htight : S = 2 * (budget + 1)) :
    budget < δ₁ ↔ δ₁ = δ₂ := by
  omega

/-! ## 5. Folding alone forces three close codewords (domain-free form of the coset family) -/

section Fold

open Polynomial

variable {K : Type*} [Field K]

/-- **Three codewords from one fold map.**  Let `g` be any nonconstant polynomial (the fold map),
`V ≠ 0` any polynomial and `c₁, c₂, c₃` three distinct values.  Then there are a word `w` and two
distinct nonzero polynomials `pB, pC` of degree exactly `deg V + deg g` such that

* `w` agrees with the zero polynomial off the fibre `g = c₃`,
* `w` agrees with `pB` on the fibres `g = c₃`, `g = c₁` and on the zeros of `V`,
* `w` agrees with `pC` on the fibres `g = c₃`, `g = c₂` and on the zeros of `V`.

Consequence (not formalized, pure counting): if an evaluation domain of size `4d` is the union of
four `d`-point fibres of a degree-`d` polynomial `g` (every smooth multiplicative coset with
`g = X^d`, every Dickson domain `L_θ` with `g = D_d(X, θ)`, every FRI-foldable domain) and `V` is
the locator of `d - 1` points of the fourth fibre, the three codewords `0, pB, pC` of
`RS[domain, 2d]` agree with `w` on `3d`, `3d - 1`, `3d - 1` points: three codewords at relative
distance `≤ 1/4 + 1/n` from one word, total agreement `9d - 2 > n + 2k = 8d` for `d ≥ 3`.  So the
rate-`1/2` failure of the generalized Singleton bound for list size two (in-tree, for cosets of
`μ_d` in `μ_{4d}`: `_SW1_F1_UniformSylvesterRefuted`) uses nothing about the group law: it is forced
by foldability. -/
theorem fold_three_codewords (g V : K[X]) (hg : 0 < g.natDegree) (hV : V ≠ 0)
    {c₁ c₂ c₃ : K} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) :
    ∃ (w : K → K) (pB pC : K[X]),
      pB ≠ 0 ∧ pC ≠ 0 ∧ pB ≠ pC ∧
      pB.natDegree = V.natDegree + g.natDegree ∧ pC.natDegree = V.natDegree + g.natDegree ∧
      (∀ x, g.eval x ≠ c₃ → w x = (0 : K[X]).eval x) ∧
      (∀ x, g.eval x = c₃ ∨ g.eval x = c₁ ∨ V.eval x = 0 → w x = pB.eval x) ∧
      (∀ x, g.eval x = c₃ ∨ g.eval x = c₂ ∨ V.eval x = 0 → w x = pC.eval x) := by
  classical
  have h32 : c₃ - c₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have h31 : c₃ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  set α : K := (c₃ - c₁) / (c₃ - c₂) with hα
  have hα0 : α ≠ 0 := div_ne_zero h31 h32
  have hα1 : 1 - α ≠ 0 := by
    intro h
    have : c₃ - c₂ = c₃ - c₁ := by
      have h' : α = 1 := by linear_combination -h
      rw [hα, div_eq_one_iff_eq h32] at h'
      exact h'.symm
    exact h12 (by linear_combination this)
  have hdeg : ∀ c : K, (g - C c).natDegree = g.natDegree := fun c => natDegree_sub_C
  have hne : ∀ c : K, g - C c ≠ 0 := by
    intro c h
    have := hdeg c
    rw [h, natDegree_zero] at this
    omega
  have hCV : C α * V ≠ 0 := mul_ne_zero (C_ne_zero.mpr hα0) hV
  refine ⟨fun x => if g.eval x = c₃ then (V * (g - C c₁)).eval x else 0,
    V * (g - C c₁), C α * V * (g - C c₂), mul_ne_zero hV (hne c₁), mul_ne_zero hCV (hne c₂),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq
    have hcancel : g - C c₁ = C α * (g - C c₂) := by
      apply mul_left_cancel₀ hV
      rw [hEq]; ring
    have hlin : g * C (1 - α) = C (c₁ - α * c₂) := by
      simp only [C_sub, C_mul, C_1]
      linear_combination hcancel
    have h1 : (g * C (1 - α)).natDegree = g.natDegree := natDegree_mul_C hα1
    rw [hlin, natDegree_C] at h1
    omega
  · rw [natDegree_mul hV (hne c₁), hdeg]
  · rw [natDegree_mul hCV (hne c₂), hdeg, natDegree_C_mul hα0]
  · intro x hx
    simp [hx]
  · intro x hx
    by_cases h3 : g.eval x = c₃
    · simp [h3]
    · simp only [h3, ite_false, false_or] at hx ⊢
      rcases hx with hx | hx
      · simp [hx]
      · simp [hx]
  · intro x hx
    by_cases h3 : g.eval x = c₃
    · simp only [h3, ite_true, eval_mul, eval_sub, eval_C]
      rw [hα]
      field_simp
    · simp only [h3, ite_false, false_or] at hx ⊢
      rcases hx with hx | hx
      · simp [hx]
      · simp [hx]

end Fold

end ArkLib.ProximityGap.Frontier.S16L18

#print axioms ArkLib.ProximityGap.Frontier.S16L18.involutionDet_eq_det
#print axioms ArkLib.ProximityGap.Frontier.S16L18.involutionDet_commonProd
#print axioms ArkLib.ProximityGap.Frontier.S16L18.involutionDet_mirror
#print axioms ArkLib.ProximityGap.Frontier.S16L18.involutionDet_doubling
#print axioms ArkLib.ProximityGap.Frontier.S16L18.involutionDet_example_mod97
#print axioms ArkLib.ProximityGap.Frontier.S16L18.reedSolomonFrame_not_isHigherMDS_three_of_common_orthogonal
#print axioms ArkLib.ProximityGap.Frontier.S16L18.reedSolomonFrame_not_isHigherMDS_three_of_involution
#print axioms ArkLib.ProximityGap.Frontier.S16L18.reedSolomonFrame_not_isHigherMDS_three_of_commonPairProd
#print axioms ArkLib.ProximityGap.Frontier.S16L18.reedSolomonFrame_not_isHigherMDS_three_of_doubling
#print axioms ArkLib.ProximityGap.Frontier.S16L18.dickson_fold
#print axioms ArkLib.ProximityGap.Frontier.S16L18.involutionDet_lift
#print axioms ArkLib.ProximityGap.Frontier.S16L18.involutionDet_lift_of_involution
#print axioms ArkLib.ProximityGap.Frontier.S16L18.involutionDet_lift_antipodal
#print axioms ArkLib.ProximityGap.Frontier.S16L18.weaklyPartitionConnected3_iff
#print axioms ArkLib.ProximityGap.Frontier.S16L18.tight_mds3_iff_balanced
#print axioms ArkLib.ProximityGap.Frontier.S16L18.fold_three_codewords
