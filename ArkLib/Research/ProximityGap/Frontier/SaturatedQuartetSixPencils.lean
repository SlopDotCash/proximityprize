/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HalfSuccessorSplitWronskian
import ArkLib.Research.ProximityGap.Frontier.EighthSaturatedOppositeDirections

/-! # Planar quartets force six (twisted) two-full pencils

Four polynomial pairs `W 0, …, W 3` of degree at most `d` with all four triangle determinants
nonzero (no three collinear) and one received pair on an `n`-point domain. Let `S i j` be the
sites lying in exactly the two cores `i` and `j`. Each triangle determinant vanishes on the
classes of its triangle, so it is a polynomial `R ℓ` times their locators. The four-term identity
`Δ₁₂₃ = Δ₀₂₃ - Δ₀₁₃ + Δ₀₁₂` then says that every class lies in a fibre of a pencil whose other two
fibres are full (the locators of the other classes at its two heads), twisted by the `R ℓ`, with
a cofactor shared by the opposite class.

When the total core incidence is `n + 4d` (*saturation*) every site lies in one or two cores, each
triangle determinant spends its whole root budget on its double sites and the twists are
constants. At `671,088,640` errors on the second named prime at rate `1/8` the written quartet
reduction of `eighth-rich-head-safety.md` leaves open exactly the quartets with total core
incidence at least `n + 4d - 4`; for them the twists have total degree at most `40`.

Main statements (all over every field):

* `four_term`, `six_pencils`, `six_pencils_poly`: the abstract identities, for constant and for
  polynomial twists.
* `quartet_six_pencils`: the physical statement for every noncollinear quartet, with
  `deg R ℓ + (double sites of face ℓ) ≤ 2d`.
* `near_saturated_class_bound`, `near_saturated_quartet_six_pencils`, `core_total_le`: total
  core incidence `n + 4d - s` gives twists of total degree at most `10 s`.
* `five_eighths_exceptional_quartet`: the production instance (`n = 2^30`, `d = 2^27 - 1`,
  incidence `≥ 1,610,612,728`), twists of total degree at most `40`.
* `saturated_layout`, `saturated_quartet_six_pencils`: at saturation, constant twists, opposite
  classes of equal size, `|S 0 1| + |S 0 2| + |S 0 3| = 2d`.
* `splitPencil_of_full_class`, `saturated_quartet_splitPencil`: a saturated quartet with a class
  of size `d` yields a `HalfSuccessorSplitWronskian.SplitPencil` of degree `d`.

No exclusion of saturated or near-saturated quartets is claimed here: the pencils produced have
benefit `|S i j|` at degree `2d - |S i j|`, which is not excluded by any proved pencil bound.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SaturatedQuartetSixPencils

open Finset Polynomial
open ArkLib.ProximityGap.Frontier.HalfPredecessorRateQuarterDeterminantMultiplicity
open ArkLib.ProximityGap.Frontier.HalfSuccessorSplitWronskian

section Abstract

variable {F : Type} [Field F] {I : Type*}

/-- The four triangle determinants of four planar points satisfy one linear relation. -/
theorem four_term (W : Fin 4 → F[X] × F[X]) :
    threeLineDeterminant (W 1) (W 2) (W 3) =
      threeLineDeterminant (W 0) (W 2) (W 3) - threeLineDeterminant (W 0) (W 1) (W 3) +
        threeLineDeterminant (W 0) (W 1) (W 2) := by
  simp only [threeLineDeterminant]; ring

/-- Locators of disjoint sets of an injective domain are coprime. -/
theorem coprime_nodal (D : I ↪ F) {S T : Finset I} (h : Disjoint S T) :
    IsCoprime (nodalPoly D S) (nodalPoly D T) := by
  unfold nodalPoly
  refine IsCoprime.prod_left fun x hx => IsCoprime.prod_right fun y hy => ?_
  refine Polynomial.pairwise_coprime_X_sub_C D.injective ?_
  rintro rfl
  exact Finset.disjoint_left.mp h hx hy

/-- If `b P = a Q` with `a, b` coprime and `a ≠ 0`, then `P = a G` and `Q = b G`. -/
theorem common_cofactor {a b P Q : F[X]} (hab : IsCoprime a b) (ha : a ≠ 0)
    (h : b * P = a * Q) : ∃ G, P = a * G ∧ Q = b * G := by
  obtain ⟨G, hG⟩ := hab.dvd_of_dvd_mul_left ⟨Q, h⟩
  refine ⟨G, hG, ?_⟩
  have e : a * (b * G) = a * Q := by rw [← h, hG]; ring
  exact (mul_left_cancel₀ ha e).symm

/-- The three regroupings of the four-term identity, written with the locators of the six
pair classes. -/
theorem pencil_identities (D : I ↪ F) (W : Fin 4 → F[X] × F[X])
    (S01 S02 S03 S12 S13 S23 : Finset I) (k0 k1 k2 k3 : F)
    (h3 : threeLineDeterminant (W 0) (W 1) (W 2) =
      C k3 * (nodalPoly D S01 * nodalPoly D S02 * nodalPoly D S12))
    (h2 : threeLineDeterminant (W 0) (W 1) (W 3) =
      C k2 * (nodalPoly D S01 * nodalPoly D S03 * nodalPoly D S13))
    (h1 : threeLineDeterminant (W 0) (W 2) (W 3) =
      C k1 * (nodalPoly D S02 * nodalPoly D S03 * nodalPoly D S23))
    (h0 : threeLineDeterminant (W 1) (W 2) (W 3) =
      C k0 * (nodalPoly D S12 * nodalPoly D S13 * nodalPoly D S23)) :
    nodalPoly D S23 * (C k0 * (nodalPoly D S12 * nodalPoly D S13) -
        C k1 * (nodalPoly D S02 * nodalPoly D S03)) =
      nodalPoly D S01 * (C k3 * (nodalPoly D S02 * nodalPoly D S12) -
        C k2 * (nodalPoly D S03 * nodalPoly D S13)) ∧
    nodalPoly D S13 * (C k0 * (nodalPoly D S12 * nodalPoly D S23) +
        C k2 * (nodalPoly D S01 * nodalPoly D S03)) =
      nodalPoly D S02 * (C k1 * (nodalPoly D S03 * nodalPoly D S23) +
        C k3 * (nodalPoly D S01 * nodalPoly D S12)) ∧
    nodalPoly D S12 * (C k0 * (nodalPoly D S13 * nodalPoly D S23) -
        C k3 * (nodalPoly D S01 * nodalPoly D S02)) =
      nodalPoly D S03 * (C k1 * (nodalPoly D S02 * nodalPoly D S23) -
        C k2 * (nodalPoly D S01 * nodalPoly D S13)) := by
  have h := four_term W
  rw [h0, h1, h2, h3] at h
  refine ⟨?_, ?_, ?_⟩ <;> linear_combination h

/-- **Six two-full pencils.** If every triangle determinant factors through the locators of
its three pair classes, then each class `S i j` lies in a fibre of the pencil spanned by the
locators of the other classes at `i` and at `j`; opposite classes share the cofactor. -/
theorem six_pencils (D : I ↪ F) (W : Fin 4 → F[X] × F[X])
    (S01 S02 S03 S12 S13 S23 : Finset I) (k0 k1 k2 k3 : F)
    (d0123 : Disjoint S01 S23) (d0213 : Disjoint S02 S13) (d0312 : Disjoint S03 S12)
    (h3 : threeLineDeterminant (W 0) (W 1) (W 2) =
      C k3 * (nodalPoly D S01 * nodalPoly D S02 * nodalPoly D S12))
    (h2 : threeLineDeterminant (W 0) (W 1) (W 3) =
      C k2 * (nodalPoly D S01 * nodalPoly D S03 * nodalPoly D S13))
    (h1 : threeLineDeterminant (W 0) (W 2) (W 3) =
      C k1 * (nodalPoly D S02 * nodalPoly D S03 * nodalPoly D S23))
    (h0 : threeLineDeterminant (W 1) (W 2) (W 3) =
      C k0 * (nodalPoly D S12 * nodalPoly D S13 * nodalPoly D S23)) :
    ∃ G₁ G₂ G₃ : F[X],
      C k0 * (nodalPoly D S12 * nodalPoly D S13) - C k1 * (nodalPoly D S02 * nodalPoly D S03) =
        nodalPoly D S01 * G₁ ∧
      C k3 * (nodalPoly D S02 * nodalPoly D S12) - C k2 * (nodalPoly D S03 * nodalPoly D S13) =
        nodalPoly D S23 * G₁ ∧
      C k0 * (nodalPoly D S12 * nodalPoly D S23) + C k2 * (nodalPoly D S01 * nodalPoly D S03) =
        nodalPoly D S02 * G₂ ∧
      C k1 * (nodalPoly D S03 * nodalPoly D S23) + C k3 * (nodalPoly D S01 * nodalPoly D S12) =
        nodalPoly D S13 * G₂ ∧
      C k0 * (nodalPoly D S13 * nodalPoly D S23) - C k3 * (nodalPoly D S01 * nodalPoly D S02) =
        nodalPoly D S03 * G₃ ∧
      C k1 * (nodalPoly D S02 * nodalPoly D S23) - C k2 * (nodalPoly D S01 * nodalPoly D S13) =
        nodalPoly D S12 * G₃ := by
  obtain ⟨e1, e2, e3⟩ := pencil_identities D W S01 S02 S03 S12 S13 S23 k0 k1 k2 k3 h3 h2 h1 h0
  obtain ⟨G₁, hG₁, hG₁'⟩ := common_cofactor (coprime_nodal D d0123) (nodalPoly_ne_zero D S01) e1
  obtain ⟨G₂, hG₂, hG₂'⟩ := common_cofactor (coprime_nodal D d0213) (nodalPoly_ne_zero D S02) e2
  obtain ⟨G₃, hG₃, hG₃'⟩ := common_cofactor (coprime_nodal D d0312) (nodalPoly_ne_zero D S03) e3
  exact ⟨G₁, G₂, G₃, hG₁, hG₁', hG₂, hG₂', hG₃, hG₃'⟩

/-- The polynomial-coefficient version of `six_pencils`: if each triangle determinant is a
polynomial `R j` times the locators of its three pair classes, the six twisted pencil
divisibilities hold with the same common cofactors. -/
theorem six_pencils_poly (D : I ↪ F) (W : Fin 4 → F[X] × F[X])
    (S01 S02 S03 S12 S13 S23 : Finset I) (R0 R1 R2 R3 : F[X])
    (d0123 : Disjoint S01 S23) (d0213 : Disjoint S02 S13) (d0312 : Disjoint S03 S12)
    (h3 : threeLineDeterminant (W 0) (W 1) (W 2) =
      R3 * (nodalPoly D S01 * nodalPoly D S02 * nodalPoly D S12))
    (h2 : threeLineDeterminant (W 0) (W 1) (W 3) =
      R2 * (nodalPoly D S01 * nodalPoly D S03 * nodalPoly D S13))
    (h1 : threeLineDeterminant (W 0) (W 2) (W 3) =
      R1 * (nodalPoly D S02 * nodalPoly D S03 * nodalPoly D S23))
    (h0 : threeLineDeterminant (W 1) (W 2) (W 3) =
      R0 * (nodalPoly D S12 * nodalPoly D S13 * nodalPoly D S23)) :
    ∃ G₁ G₂ G₃ : F[X],
      R0 * (nodalPoly D S12 * nodalPoly D S13) - R1 * (nodalPoly D S02 * nodalPoly D S03) =
        nodalPoly D S01 * G₁ ∧
      R3 * (nodalPoly D S02 * nodalPoly D S12) - R2 * (nodalPoly D S03 * nodalPoly D S13) =
        nodalPoly D S23 * G₁ ∧
      R0 * (nodalPoly D S12 * nodalPoly D S23) + R2 * (nodalPoly D S01 * nodalPoly D S03) =
        nodalPoly D S02 * G₂ ∧
      R1 * (nodalPoly D S03 * nodalPoly D S23) + R3 * (nodalPoly D S01 * nodalPoly D S12) =
        nodalPoly D S13 * G₂ ∧
      R0 * (nodalPoly D S13 * nodalPoly D S23) - R3 * (nodalPoly D S01 * nodalPoly D S02) =
        nodalPoly D S03 * G₃ ∧
      R1 * (nodalPoly D S02 * nodalPoly D S23) - R2 * (nodalPoly D S01 * nodalPoly D S13) =
        nodalPoly D S12 * G₃ := by
  have h := four_term W
  rw [h0, h1, h2, h3] at h
  have e1 : nodalPoly D S23 * (R0 * (nodalPoly D S12 * nodalPoly D S13) -
        R1 * (nodalPoly D S02 * nodalPoly D S03)) =
      nodalPoly D S01 * (R3 * (nodalPoly D S02 * nodalPoly D S12) -
        R2 * (nodalPoly D S03 * nodalPoly D S13)) := by linear_combination h
  have e2 : nodalPoly D S13 * (R0 * (nodalPoly D S12 * nodalPoly D S23) +
        R2 * (nodalPoly D S01 * nodalPoly D S03)) =
      nodalPoly D S02 * (R1 * (nodalPoly D S03 * nodalPoly D S23) +
        R3 * (nodalPoly D S01 * nodalPoly D S12)) := by linear_combination h
  have e3 : nodalPoly D S12 * (R0 * (nodalPoly D S13 * nodalPoly D S23) -
        R3 * (nodalPoly D S01 * nodalPoly D S02)) =
      nodalPoly D S03 * (R1 * (nodalPoly D S02 * nodalPoly D S23) -
        R2 * (nodalPoly D S01 * nodalPoly D S13)) := by linear_combination h
  obtain ⟨G₁, hG₁, hG₁'⟩ := common_cofactor (coprime_nodal D d0123) (nodalPoly_ne_zero D S01) e1
  obtain ⟨G₂, hG₂, hG₂'⟩ := common_cofactor (coprime_nodal D d0213) (nodalPoly_ne_zero D S02) e2
  obtain ⟨G₃, hG₃, hG₃'⟩ := common_cofactor (coprime_nodal D d0312) (nodalPoly_ne_zero D S03) e3
  exact ⟨G₁, G₂, G₃, hG₁, hG₁', hG₂, hG₂', hG₃, hG₃'⟩

/-- A polynomial vanishing on `D(S)` is divisible by the locator of `S`. -/
theorem nodal_dvd_of_eval_zero (D : I ↪ F) {S : Finset I} {f : F[X]}
    (h : ∀ x ∈ S, f.eval (D x) = 0) : nodalPoly D S ∣ f := by
  unfold nodalPoly
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro x _ y _ hxy
    exact Polynomial.pairwise_coprime_X_sub_C D.injective hxy
  · intro x hx
    exact Polynomial.dvd_iff_isRoot.mpr (h x hx)

theorem eval_nodal_self (D : I ↪ F) {S : Finset I} {x : I} (hx : x ∈ S) :
    (nodalPoly D S).eval (D x) = 0 := by
  unfold nodalPoly
  rw [eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

theorem eval_nodal_eq_zero (D : I ↪ F) {S : Finset I} {x : I}
    (h : (nodalPoly D S).eval (D x) = 0) : x ∈ S := by
  unfold nodalPoly at h
  rw [eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨y, hy, hxy⟩ := h
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hxy
  rwa [D.injective hxy]

/-- **Full classes give split pencils.** A two-full pencil of degree `m` whose third fibre
contains `m` points of the domain is a split pencil of degree `m`. -/
noncomputable def splitPencil_of_full_class (D : I ↪ F) {S₀ S₁ S₂ : Finset I} {k0 k1 : F}
    {G : F[X]} {m : ℕ} (hk0 : k0 ≠ 0) (hk1 : k1 ≠ 0) (hm : 0 < m)
    (c₀ : S₀.card = m) (c₁ : S₁.card = m) (c₂ : S₂.card = m)
    (d₀₁ : Disjoint S₀ S₁) (d₁₂ : Disjoint S₁ S₂) (d₂₀ : Disjoint S₂ S₀)
    (h : C k0 * nodalPoly D S₀ - C k1 * nodalPoly D S₁ = nodalPoly D S₂ * G) :
    SplitPencil D m := by
  classical
  have hne : C k0 * nodalPoly D S₀ - C k1 * nodalPoly D S₁ ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ : S₀.Nonempty := Finset.card_pos.mp (c₀ ▸ hm)
    have hev := congrArg (Polynomial.eval (D x)) hz
    simp only [eval_sub, eval_mul, eval_C, eval_nodal_self D hx, mul_zero, zero_sub, eval_zero,
      neg_eq_zero, mul_eq_zero, hk1, false_or] at hev
    exact Finset.disjoint_left.mp d₀₁ hx (eval_nodal_eq_zero D hev)
  have hdeg : (C k0 * nodalPoly D S₀ - C k1 * nodalPoly D S₁).natDegree ≤ S₂.card := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_C_mul_le _ _ |>.trans (by simp [natDegree_nodalPoly, c₀, c₂])
    · exact natDegree_C_mul_le _ _ |>.trans (by simp [natDegree_nodalPoly, c₁, c₂])
  have hzero : ∀ x ∈ S₂, (C k0 * nodalPoly D S₀ - C k1 * nodalPoly D S₁).eval (D x) = 0 := by
    intro x hx
    rw [h, eval_mul, eval_nodal_self D hx, zero_mul]
  have hc := eq_const_mul_nodalPoly hne hdeg hzero
  let c := Classical.choose hc
  have hcspec := Classical.choose_spec hc
  exact
    { S₀ := S₀, S₁ := S₁, S₂ := S₂, card₀ := c₀, card₁ := c₁, card₂ := c₂,
      disj₀₁ := d₀₁, disj₁₂ := d₁₂, disj₂₀ := d₂₀,
      c₀ := k0, c₁ := -k1, c₂ := -c, hc₀ := hk0, hc₁ := neg_ne_zero.mpr hk1,
      hc₂ := neg_ne_zero.mpr hcspec.1,
      pencil_eq := by rw [map_neg, map_neg]; linear_combination hcspec.2 }

end Abstract

section Physical

open ArkLib.ProximityGap.Frontier.EighthSaturatedOppositeDirections

variable {F : Type} [Field F] {I : Type} [Fintype I] [DecidableEq I]

/-- Indicator of the pair `{i, j}` of heads. -/
def pairMask (i j : Fin 4) : Fin 4 → Bool := fun l => decide (l = i ∨ l = j)

theorem charge_eq_three_sum (m : Fin 4 → Bool) (j : Fin 4) :
    charge m j = (if m (face j 0) then 1 else 0) + (if m (face j 1) then 1 else 0) +
      (if m (face j 2) then 1 else 0) - 1 := by
  revert m j; decide

private theorem local_layout' : ∀ b : Fin 4 → Bool,
    2 * count b + (if count b = 1 ∨ count b = 2 then 0 else 1) ≤ 2 + ∑ j, charge b j := by
  decide

private theorem local_face3 : ∀ m : Fin 4 → Bool, (count m = 1 ∨ count m = 2) →
    (charge m 3 = 1 ↔ (m = pairMask 0 1 ∨ m = pairMask 0 2 ∨ m = pairMask 1 2)) := by
  decide

private theorem local_face2 : ∀ m : Fin 4 → Bool, (count m = 1 ∨ count m = 2) →
    (charge m 2 = 1 ↔ (m = pairMask 0 1 ∨ m = pairMask 0 3 ∨ m = pairMask 1 3)) := by
  decide

private theorem local_face1 : ∀ m : Fin 4 → Bool, (count m = 1 ∨ count m = 2) →
    (charge m 1 = 1 ↔ (m = pairMask 0 2 ∨ m = pairMask 0 3 ∨ m = pairMask 2 3)) := by
  decide

private theorem local_face0 : ∀ m : Fin 4 → Bool, (count m = 1 ∨ count m = 2) →
    (charge m 0 = 1 ↔ (m = pairMask 1 2 ∨ m = pairMask 1 3 ∨ m = pairMask 2 3)) := by
  decide

private theorem local_charge_le : ∀ m : Fin 4 → Bool, (count m = 1 ∨ count m = 2) →
    ∀ j, charge m j ≤ 1 := by
  decide

private theorem local_pair : ∀ (m : Fin 4 → Bool) (j : Fin 4), charge m j = 1 →
    (m (face j 0) = true ∧ m (face j 1) = true) ∨ (m (face j 0) = true ∧ m (face j 2) = true) ∨
      (m (face j 1) = true ∧ m (face j 2) = true) := by
  decide

omit [DecidableEq I] in
/-- **Saturated layout for arbitrary parameters.** If the total core incidence of four heads on
an `n`-point domain is `n + 4d` and each face charge is at most `2d`, then every site lies in one
or two cores and every face charge is exactly `2d`. -/
theorem saturated_layout (b : I → Fin 4 → Bool) (n d : ℕ) (hn : Fintype.card I = n)
    (htot : (∑ x, count (b x)) = n + 4 * d)
    (hfaces : ∀ j, (∑ x, charge (b x) j) ≤ 2 * d) :
    (∀ x, count (b x) = 1 ∨ count (b x) = 2) ∧ ∀ j, (∑ x, charge (b x) j) = 2 * d := by
  classical
  let exceptional (x : I) : ℕ := if count (b x) = 1 ∨ count (b x) = 2 then 0 else 1
  have total := sum_le_sum (s := (univ : Finset I)) (fun x _ => local_layout' (b x))
  change (∑ x, (2 * count (b x) + exceptional x)) ≤ ∑ x, (2 + ∑ j, charge (b x) j) at total
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_comm (s := univ) (t := univ)
    (f := fun x j => charge (b x) j)] at total
  simp only [sum_const, card_univ, smul_eq_mul, hn] at total
  have split : (∑ j, ∑ x, charge (b x) j) =
      (∑ x, charge (b x) 0) + (∑ x, charge (b x) 1) +
      (∑ x, charge (b x) 2) + (∑ x, charge (b x) 3) := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [split] at total
  have h₀ := hfaces 0
  have h₁ := hfaces 1
  have h₂ := hfaces 2
  have h₃ := hfaces 3
  have zero : (∑ x, exceptional x) = 0 := by omega
  have f0 : (∑ x, charge (b x) 0) = 2 * d := by omega
  have f1 : (∑ x, charge (b x) 1) = 2 * d := by omega
  have f2 : (∑ x, charge (b x) 2) = 2 * d := by omega
  have f3 : (∑ x, charge (b x) 3) = 2 * d := by omega
  refine ⟨fun x => ?_, fun j => ?_⟩
  · by_contra neg
    have one : exceptional x = 1 := by simp [exceptional, neg]
    have single := single_le_sum (f := exceptional) (fun i _ => Nat.zero_le (exceptional i))
      (mem_univ x)
    omega
  · fin_cases j
    exacts [f0, f1, f2, f3]

omit [Fintype I] [DecidableEq I] in
/-- The three-face charge of a physical site is its core count in that face minus one. -/
theorem charge_eq_coreCount (dom : I ↪ F) (u v : I → F) (W : Fin 4 → F[X] × F[X])
    (b : I → Fin 4 → Bool)
    (mask : ∀ x i, b x i = true ↔ AgreesAt (u x) (v x) (dom x) (W i)) (x : I) (j : Fin 4) :
    charge (b x) j =
      coreCount (u x) (v x) (dom x) (W (face j 0)) (W (face j 1)) (W (face j 2)) - 1 := by
  classical
  rw [charge_eq_three_sum]
  unfold coreCount
  have e : ∀ i, (if b x i = true then 1 else 0 : ℕ) =
      (if AgreesAt (u x) (v x) (dom x) (W i) then 1 else 0) := by
    intro i
    by_cases h : b x i = true
    · simp only [h, (mask x i).mp h, ite_true]
    · have h' : ¬ AgreesAt (u x) (v x) (dom x) (W i) := fun h' => h ((mask x i).mpr h')
      simp [h, h']
  rw [e (face j 0), e (face j 1), e (face j 2)]

/-- **Physical six-pencil theorem.** Four heads of degree at most `d`, no three collinear, whose
cores against one received pair have total size `n + 4d` on an `n`-point domain. Let `S i j` be
the sites lying in exactly the cores `i` and `j`. Then opposite classes have equal sizes, the
classes at one head total `2d`, and for nonzero constants `k` the six two-full pencil
divisibilities of `six_pencils` hold. -/
theorem saturated_quartet_six_pencils (dom : I ↪ F) (u v : I → F) (W : Fin 4 → F[X] × F[X])
    (b : I → Fin 4 → Bool) (mask : ∀ x i, b x i = true ↔ AgreesAt (u x) (v x) (dom x) (W i))
    (n d : ℕ) (hn : Fintype.card I = n)
    (degrees : ∀ i, (W i).1.natDegree ≤ d ∧ (W i).2.natDegree ≤ d)
    (triangles : ∀ j, threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2)) ≠ 0)
    (saturated : (∑ x, count (b x)) = n + 4 * d) :
    let S : Fin 4 → Fin 4 → Finset I := fun i j => univ.filter fun x => b x = pairMask i j
    (S 0 1).card = (S 2 3).card ∧ (S 0 2).card = (S 1 3).card ∧ (S 0 3).card = (S 1 2).card ∧
    (S 0 1).card + (S 0 2).card + (S 0 3).card = 2 * d ∧
    ∃ k : Fin 4 → F, (∀ j, k j ≠ 0) ∧ ∃ G₁ G₂ G₃ : F[X],
      C (k 0) * (nodalPoly dom (S 1 2) * nodalPoly dom (S 1 3)) -
          C (k 1) * (nodalPoly dom (S 0 2) * nodalPoly dom (S 0 3)) = nodalPoly dom (S 0 1) * G₁ ∧
      C (k 3) * (nodalPoly dom (S 0 2) * nodalPoly dom (S 1 2)) -
          C (k 2) * (nodalPoly dom (S 0 3) * nodalPoly dom (S 1 3)) = nodalPoly dom (S 2 3) * G₁ ∧
      C (k 0) * (nodalPoly dom (S 1 2) * nodalPoly dom (S 2 3)) +
          C (k 2) * (nodalPoly dom (S 0 1) * nodalPoly dom (S 0 3)) = nodalPoly dom (S 0 2) * G₂ ∧
      C (k 1) * (nodalPoly dom (S 0 3) * nodalPoly dom (S 2 3)) +
          C (k 3) * (nodalPoly dom (S 0 1) * nodalPoly dom (S 1 2)) = nodalPoly dom (S 1 3) * G₂ ∧
      C (k 0) * (nodalPoly dom (S 1 3) * nodalPoly dom (S 2 3)) -
          C (k 3) * (nodalPoly dom (S 0 1) * nodalPoly dom (S 0 2)) = nodalPoly dom (S 0 3) * G₃ ∧
      C (k 1) * (nodalPoly dom (S 0 2) * nodalPoly dom (S 2 3)) -
          C (k 2) * (nodalPoly dom (S 0 1) * nodalPoly dom (S 1 3)) =
            nodalPoly dom (S 1 2) * G₃ := by
  classical
  intro S
  -- face budgets from the determinant multiplicities
  have hfaces : ∀ j, (∑ x, charge (b x) j) ≤ 2 * d := by
    intro j
    have tri := sum_coreCount_sub_one_le_natDegree dom u v (W (face j 0)) (W (face j 1))
      (W (face j 2)) univ (triangles j)
    have deg := natDegree_threeLineDeterminant_le_two_mul_sub_two (k := d + 1)
      (Nat.lt_succ_of_le (degrees (face j 0)).1) (Nat.lt_succ_of_le (degrees (face j 0)).2)
      (Nat.lt_succ_of_le (degrees (face j 1)).1) (Nat.lt_succ_of_le (degrees (face j 1)).2)
      (Nat.lt_succ_of_le (degrees (face j 2)).1) (Nat.lt_succ_of_le (degrees (face j 2)).2)
    have heq : (∑ x, charge (b x) j) =
        ∑ x ∈ univ, (coreCount (u x) (v x) (dom x) (W (face j 0)) (W (face j 1))
          (W (face j 2)) - 1) :=
      sum_congr rfl fun x _ => charge_eq_coreCount dom u v W b mask x j
    rw [heq]
    exact tri.trans (deg.trans (by omega))
  obtain ⟨regular, hexact⟩ := saturated_layout b n d hn saturated hfaces
  -- the double sites of each face
  set dbl : Fin 4 → Finset I := fun j => univ.filter fun x => charge (b x) j = 1 with hdbl
  have hdblcard : ∀ j, (dbl j).card = 2 * d := by
    intro j
    rw [← hexact j, hdbl]
    have : ∀ x, charge (b x) j = if charge (b x) j = 1 then 1 else 0 := by
      intro x
      have hle := local_charge_le (b x) (regular x) j
      split_ifs with h
      · exact h
      · omega
    rw [Finset.card_filter]
    exact (sum_congr rfl fun x _ => (this x).symm)
  have hvanish : ∀ j, ∀ x ∈ dbl j,
      (threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2))).eval (dom x) = 0 := by
    intro j x hx
    have hc : charge (b x) j = 1 := (Finset.mem_filter.mp hx).2
    have hcores := local_pair (b x) j hc
    have hroot := one_le_rootMultiplicity_threeLineDeterminant_of_two_agree
      (u0 := u x) (u1 := v x) (x := dom x) (triangles j) (by
        rcases hcores with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(mask x _).mp h1, (mask x _).mp h2⟩
        · exact Or.inr (Or.inl ⟨(mask x _).mp h1, (mask x _).mp h2⟩)
        · exact Or.inr (Or.inr ⟨(mask x _).mp h1, (mask x _).mp h2⟩))
    exact (Polynomial.rootMultiplicity_pos (triangles j)).mp (by omega)
  have hfactor : ∀ j, ∃ c : F, c ≠ 0 ∧
      threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2)) =
        C c * nodalPoly dom (dbl j) := by
    intro j
    have deg := natDegree_threeLineDeterminant_le_two_mul_sub_two (k := d + 1)
      (Nat.lt_succ_of_le (degrees (face j 0)).1) (Nat.lt_succ_of_le (degrees (face j 0)).2)
      (Nat.lt_succ_of_le (degrees (face j 1)).1) (Nat.lt_succ_of_le (degrees (face j 1)).2)
      (Nat.lt_succ_of_le (degrees (face j 2)).1) (Nat.lt_succ_of_le (degrees (face j 2)).2)
    exact eq_const_mul_nodalPoly (triangles j) (by rw [hdblcard j]; omega) (hvanish j)
  -- the face double sets split into pair classes
  have hmem : ∀ x i j, x ∈ S i j ↔ b x = pairMask i j := by
    intro x i j; simp [S]
  have hdisj : ∀ i j i' j', pairMask i j ≠ pairMask i' j' → Disjoint (S i j) (S i' j') := by
    intro i j i' j' hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne (((hmem x i j).mp h1).symm.trans ((hmem x i' j').mp h2))
  have d01_02 : Disjoint (S 0 1) (S 0 2) := hdisj 0 1 0 2 (by decide)
  have d01_03 : Disjoint (S 0 1) (S 0 3) := hdisj 0 1 0 3 (by decide)
  have d01_12 : Disjoint (S 0 1) (S 1 2) := hdisj 0 1 1 2 (by decide)
  have d01_13 : Disjoint (S 0 1) (S 1 3) := hdisj 0 1 1 3 (by decide)
  have d01_23 : Disjoint (S 0 1) (S 2 3) := hdisj 0 1 2 3 (by decide)
  have d02_03 : Disjoint (S 0 2) (S 0 3) := hdisj 0 2 0 3 (by decide)
  have d02_12 : Disjoint (S 0 2) (S 1 2) := hdisj 0 2 1 2 (by decide)
  have d02_13 : Disjoint (S 0 2) (S 1 3) := hdisj 0 2 1 3 (by decide)
  have d02_23 : Disjoint (S 0 2) (S 2 3) := hdisj 0 2 2 3 (by decide)
  have d03_12 : Disjoint (S 0 3) (S 1 2) := hdisj 0 3 1 2 (by decide)
  have d03_13 : Disjoint (S 0 3) (S 1 3) := hdisj 0 3 1 3 (by decide)
  have d03_23 : Disjoint (S 0 3) (S 2 3) := hdisj 0 3 2 3 (by decide)
  have d12_13 : Disjoint (S 1 2) (S 1 3) := hdisj 1 2 1 3 (by decide)
  have d12_23 : Disjoint (S 1 2) (S 2 3) := hdisj 1 2 2 3 (by decide)
  have d13_23 : Disjoint (S 1 3) (S 2 3) := hdisj 1 3 2 3 (by decide)
  have e3 : dbl 3 = S 0 1 ∪ S 0 2 ∪ S 1 2 := by
    ext x
    simp only [hdbl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmem,
      or_assoc]
    exact local_face3 (b x) (regular x)
  have e2 : dbl 2 = S 0 1 ∪ S 0 3 ∪ S 1 3 := by
    ext x
    simp only [hdbl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmem,
      or_assoc]
    exact local_face2 (b x) (regular x)
  have e1 : dbl 1 = S 0 2 ∪ S 0 3 ∪ S 2 3 := by
    ext x
    simp only [hdbl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmem,
      or_assoc]
    exact local_face1 (b x) (regular x)
  have e0 : dbl 0 = S 1 2 ∪ S 1 3 ∪ S 2 3 := by
    ext x
    simp only [hdbl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmem,
      or_assoc]
    exact local_face0 (b x) (regular x)
  have n3 : nodalPoly dom (dbl 3) =
      nodalPoly dom (S 0 1) * nodalPoly dom (S 0 2) * nodalPoly dom (S 1 2) := by
    rw [e3, nodalPoly_union (Finset.disjoint_union_left.mpr ⟨d01_12, d02_12⟩),
      nodalPoly_union d01_02]
  have n2 : nodalPoly dom (dbl 2) =
      nodalPoly dom (S 0 1) * nodalPoly dom (S 0 3) * nodalPoly dom (S 1 3) := by
    rw [e2, nodalPoly_union (Finset.disjoint_union_left.mpr ⟨d01_13, d03_13⟩),
      nodalPoly_union d01_03]
  have n1 : nodalPoly dom (dbl 1) =
      nodalPoly dom (S 0 2) * nodalPoly dom (S 0 3) * nodalPoly dom (S 2 3) := by
    rw [e1, nodalPoly_union (Finset.disjoint_union_left.mpr ⟨d02_23, d03_23⟩),
      nodalPoly_union d02_03]
  have n0 : nodalPoly dom (dbl 0) =
      nodalPoly dom (S 1 2) * nodalPoly dom (S 1 3) * nodalPoly dom (S 2 3) := by
    rw [e0, nodalPoly_union (Finset.disjoint_union_left.mpr ⟨d12_23, d13_23⟩),
      nodalPoly_union d12_13]
  -- cardinalities
  have c3 : (S 0 1).card + (S 0 2).card + (S 1 2).card = 2 * d := by
    rw [← hdblcard 3, e3, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨d01_12, d02_12⟩), Finset.card_union_of_disjoint d01_02]
  have c2 : (S 0 1).card + (S 0 3).card + (S 1 3).card = 2 * d := by
    rw [← hdblcard 2, e2, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨d01_13, d03_13⟩), Finset.card_union_of_disjoint d01_03]
  have c1 : (S 0 2).card + (S 0 3).card + (S 2 3).card = 2 * d := by
    rw [← hdblcard 1, e1, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨d02_23, d03_23⟩), Finset.card_union_of_disjoint d02_03]
  have c0 : (S 1 2).card + (S 1 3).card + (S 2 3).card = 2 * d := by
    rw [← hdblcard 0, e0, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨d12_23, d13_23⟩), Finset.card_union_of_disjoint d12_13]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  obtain ⟨κ0, hκ0, hf0⟩ := hfactor 0
  obtain ⟨κ1, hκ1, hf1⟩ := hfactor 1
  obtain ⟨κ2, hκ2, hf2⟩ := hfactor 2
  obtain ⟨κ3, hκ3, hf3⟩ := hfactor 3
  rw [n0] at hf0
  rw [n1] at hf1
  rw [n2] at hf2
  rw [n3] at hf3
  refine ⟨![κ0, κ1, κ2, κ3], fun j => by fin_cases j <;> simp [hκ0, hκ1, hκ2, hκ3], ?_⟩
  exact six_pencils dom W (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) κ0 κ1 κ2 κ3
    d01_23 d02_13 d03_12 hf3 hf2 hf1 hf0

/-- **A full class yields a split pencil.** If one pair class of a saturated quartet has the
maximal size `d`, the domain carries a split pencil of degree `d`. -/
theorem saturated_quartet_splitPencil (dom : I ↪ F) (u v : I → F) (W : Fin 4 → F[X] × F[X])
    (b : I → Fin 4 → Bool) (mask : ∀ x i, b x i = true ↔ AgreesAt (u x) (v x) (dom x) (W i))
    (n d : ℕ) (hn : Fintype.card I = n) (hd : 0 < d)
    (degrees : ∀ i, (W i).1.natDegree ≤ d ∧ (W i).2.natDegree ≤ d)
    (triangles : ∀ j, threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2)) ≠ 0)
    (saturated : (∑ x, count (b x)) = n + 4 * d)
    (full : (univ.filter fun x => b x = pairMask 0 1).card = d) :
    Nonempty (SplitPencil dom d) := by
  classical
  have h := saturated_quartet_six_pencils dom u v W b mask n d hn degrees triangles saturated
  dsimp only at h
  obtain ⟨_, h0213, h0312, hsum, k, hk, G₁, _, _, hp, -⟩ := h
  have hmem : ∀ x i j, x ∈ (univ.filter fun x => b x = pairMask i j) ↔ b x = pairMask i j := by
    intro x i j; simp
  have hdisj : ∀ i j i' j', pairMask i j ≠ pairMask i' j' →
      Disjoint (univ.filter fun x => b x = pairMask i j)
        (univ.filter fun x => b x = pairMask i' j') := by
    intro i j i' j' hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne (((hmem x i j).mp h1).symm.trans ((hmem x i' j').mp h2))
  have d1213 := hdisj 1 2 1 3 (by decide)
  have d0203 := hdisj 0 2 0 3 (by decide)
  refine ⟨splitPencil_of_full_class dom
    (S₀ := (univ.filter fun x => b x = pairMask 1 2) ∪ (univ.filter fun x => b x = pairMask 1 3))
    (S₁ := (univ.filter fun x => b x = pairMask 0 2) ∪ (univ.filter fun x => b x = pairMask 0 3))
    (S₂ := univ.filter fun x => b x = pairMask 0 1) (G := G₁) (hk 0) (hk 1) hd ?_ ?_ full
    ?_ ?_ ?_ ?_⟩
  · rw [Finset.card_union_of_disjoint d1213]; omega
  · rw [Finset.card_union_of_disjoint d0203]; omega
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj 1 2 0 2 (by decide), hdisj 1 2 0 3 (by decide)⟩,
       Finset.disjoint_union_right.mpr ⟨hdisj 1 3 0 2 (by decide), hdisj 1 3 0 3 (by decide)⟩⟩
  · exact Finset.disjoint_union_left.mpr ⟨hdisj 0 2 0 1 (by decide), hdisj 0 3 0 1 (by decide)⟩
  · exact Finset.disjoint_union_right.mpr ⟨hdisj 0 1 1 2 (by decide), hdisj 0 1 1 3 (by decide)⟩
  · rw [nodalPoly_union d1213, nodalPoly_union d0203]
    exact hp

/-- A triangle determinant vanishes wherever two of its three heads agree with the received
pair. -/
theorem tri_eval_eq_zero {u0 u1 x : F} {c1 c2 c3 : F[X] × F[X]}
    (h : (AgreesAt u0 u1 x c1 ∧ AgreesAt u0 u1 x c2) ∨ (AgreesAt u0 u1 x c1 ∧ AgreesAt u0 u1 x c3) ∨
      (AgreesAt u0 u1 x c2 ∧ AgreesAt u0 u1 x c3)) :
    (threeLineDeterminant c1 c2 c3).eval x = 0 := by
  rcases h with ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ | ⟨⟨h10, h11⟩, ⟨h30, h31⟩⟩ | ⟨⟨h20, h21⟩, ⟨h30, h31⟩⟩
  · simp only [threeLineDeterminant, eval_sub, eval_mul]
    rw [h10, h11, h20, h21]; ring
  · simp only [threeLineDeterminant, eval_sub, eval_mul]
    rw [h10, h11, h30, h31]; ring
  · simp only [threeLineDeterminant, eval_sub, eval_mul]
    rw [h20, h21, h30, h31]; ring

omit [Fintype I] in
/-- Each triangle determinant is a polynomial times the locators of the simple double sites of
its triangle, and the two degrees add up to at most `2d`. -/
theorem face_factor (dom : I ↪ F) (u v : I → F) {c1 c2 c3 : F[X] × F[X]} {d : ℕ}
    (hΔ : threeLineDeterminant c1 c2 c3 ≠ 0)
    (hdeg : (threeLineDeterminant c1 c2 c3).natDegree ≤ 2 * d)
    {A B E : Finset I} (dAB : Disjoint A B) (dAE : Disjoint A E) (dBE : Disjoint B E)
    (hA : ∀ x ∈ A, AgreesAt (u x) (v x) (dom x) c1 ∧ AgreesAt (u x) (v x) (dom x) c2)
    (hB : ∀ x ∈ B, AgreesAt (u x) (v x) (dom x) c1 ∧ AgreesAt (u x) (v x) (dom x) c3)
    (hE : ∀ x ∈ E, AgreesAt (u x) (v x) (dom x) c2 ∧ AgreesAt (u x) (v x) (dom x) c3) :
    ∃ R : F[X], R ≠ 0 ∧
      threeLineDeterminant c1 c2 c3 = R * (nodalPoly dom A * nodalPoly dom B * nodalPoly dom E) ∧
      R.natDegree + (A.card + B.card + E.card) ≤ 2 * d := by
  have dABE : Disjoint (A ∪ B) E := Finset.disjoint_union_left.mpr ⟨dAE, dBE⟩
  have hN : nodalPoly dom (A ∪ B ∪ E) =
      nodalPoly dom A * nodalPoly dom B * nodalPoly dom E := by
    rw [nodalPoly_union dABE, nodalPoly_union dAB]
  have hvan : ∀ x ∈ A ∪ B ∪ E, (threeLineDeterminant c1 c2 c3).eval (dom x) = 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact tri_eval_eq_zero (Or.inl (hA x hx))
      · exact tri_eval_eq_zero (Or.inr (Or.inl (hB x hx)))
    · exact tri_eval_eq_zero (Or.inr (Or.inr (hE x hx)))
  obtain ⟨R, hR⟩ := nodal_dvd_of_eval_zero dom hvan
  have hRne : R ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [hR, mul_zero])
  refine ⟨R, hRne, by rw [hR, hN, mul_comm], ?_⟩
  have hcard : (A ∪ B ∪ E).card = A.card + B.card + E.card := by
    rw [Finset.card_union_of_disjoint dABE, Finset.card_union_of_disjoint dAB]
  have hmul := Polynomial.natDegree_mul (nodalPoly_ne_zero dom (A ∪ B ∪ E)) hRne
  rw [← hR, natDegree_nodalPoly, hcard] at hmul
  omega

/-- **Six twisted two-full pencils for every noncollinear quartet.** Four heads of degree at
most `d` with all four triangle determinants nonzero, and one received pair. With
`S i j` the sites lying in exactly the cores `i` and `j`, each triangle determinant is
`R j` times the locators of its three classes, `deg R j + (face double sites) ≤ 2d`, and the six
divisibilities of `six_pencils_poly` hold. At saturation every `R j` is a constant
(`saturated_quartet_six_pencils`); in general the twists `R j` measure the defect. -/
theorem quartet_six_pencils (dom : I ↪ F) (u v : I → F) (W : Fin 4 → F[X] × F[X])
    (b : I → Fin 4 → Bool) (mask : ∀ x i, b x i = true ↔ AgreesAt (u x) (v x) (dom x) (W i))
    (d : ℕ) (degrees : ∀ i, (W i).1.natDegree ≤ d ∧ (W i).2.natDegree ≤ d)
    (triangles : ∀ j, threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2)) ≠ 0) :
    let S : Fin 4 → Fin 4 → Finset I := fun i j => univ.filter fun x => b x = pairMask i j
    ∃ R : Fin 4 → F[X], (∀ j, R j ≠ 0) ∧
      (R 3).natDegree + ((S 0 1).card + (S 0 2).card + (S 1 2).card) ≤ 2 * d ∧
      (R 2).natDegree + ((S 0 1).card + (S 0 3).card + (S 1 3).card) ≤ 2 * d ∧
      (R 1).natDegree + ((S 0 2).card + (S 0 3).card + (S 2 3).card) ≤ 2 * d ∧
      (R 0).natDegree + ((S 1 2).card + (S 1 3).card + (S 2 3).card) ≤ 2 * d ∧
      ∃ G₁ G₂ G₃ : F[X],
      R 0 * (nodalPoly dom (S 1 2) * nodalPoly dom (S 1 3)) -
          R 1 * (nodalPoly dom (S 0 2) * nodalPoly dom (S 0 3)) = nodalPoly dom (S 0 1) * G₁ ∧
      R 3 * (nodalPoly dom (S 0 2) * nodalPoly dom (S 1 2)) -
          R 2 * (nodalPoly dom (S 0 3) * nodalPoly dom (S 1 3)) = nodalPoly dom (S 2 3) * G₁ ∧
      R 0 * (nodalPoly dom (S 1 2) * nodalPoly dom (S 2 3)) +
          R 2 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 0 3)) = nodalPoly dom (S 0 2) * G₂ ∧
      R 1 * (nodalPoly dom (S 0 3) * nodalPoly dom (S 2 3)) +
          R 3 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 1 2)) = nodalPoly dom (S 1 3) * G₂ ∧
      R 0 * (nodalPoly dom (S 1 3) * nodalPoly dom (S 2 3)) -
          R 3 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 0 2)) = nodalPoly dom (S 0 3) * G₃ ∧
      R 1 * (nodalPoly dom (S 0 2) * nodalPoly dom (S 2 3)) -
          R 2 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 1 3)) =
            nodalPoly dom (S 1 2) * G₃ := by
  classical
  intro S
  have hmem : ∀ x i j, x ∈ S i j ↔ b x = pairMask i j := by
    intro x i j; simp [S]
  have hdisj : ∀ i j i' j', pairMask i j ≠ pairMask i' j' → Disjoint (S i j) (S i' j') := by
    intro i j i' j' hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne (((hmem x i j).mp h1).symm.trans ((hmem x i' j').mp h2))
  have agree : ∀ i j x, x ∈ S i j →
      AgreesAt (u x) (v x) (dom x) (W i) ∧ AgreesAt (u x) (v x) (dom x) (W j) := by
    intro i j x hx
    have hb := (hmem x i j).mp hx
    refine ⟨(mask x i).mp ?_, (mask x j).mp ?_⟩
    · rw [hb]; simp [pairMask]
    · rw [hb]; simp [pairMask]
  have degΔ : ∀ j, (threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2))).natDegree
      ≤ 2 * d := by
    intro j
    have deg := natDegree_threeLineDeterminant_le_two_mul_sub_two (k := d + 1)
      (Nat.lt_succ_of_le (degrees (face j 0)).1) (Nat.lt_succ_of_le (degrees (face j 0)).2)
      (Nat.lt_succ_of_le (degrees (face j 1)).1) (Nat.lt_succ_of_le (degrees (face j 1)).2)
      (Nat.lt_succ_of_le (degrees (face j 2)).1) (Nat.lt_succ_of_le (degrees (face j 2)).2)
    omega
  obtain ⟨R3, hR3, hf3, hd3⟩ := face_factor dom u v (c1 := W 0) (c2 := W 1) (c3 := W 2)
    (triangles 3) (degΔ 3) (hdisj 0 1 0 2 (by decide)) (hdisj 0 1 1 2 (by decide))
    (hdisj 0 2 1 2 (by decide)) (agree 0 1) (agree 0 2) (agree 1 2)
  obtain ⟨R2, hR2, hf2, hd2⟩ := face_factor dom u v (c1 := W 0) (c2 := W 1) (c3 := W 3)
    (triangles 2) (degΔ 2) (hdisj 0 1 0 3 (by decide)) (hdisj 0 1 1 3 (by decide))
    (hdisj 0 3 1 3 (by decide)) (agree 0 1) (agree 0 3) (agree 1 3)
  obtain ⟨R1, hR1, hf1, hd1⟩ := face_factor dom u v (c1 := W 0) (c2 := W 2) (c3 := W 3)
    (triangles 1) (degΔ 1) (hdisj 0 2 0 3 (by decide)) (hdisj 0 2 2 3 (by decide))
    (hdisj 0 3 2 3 (by decide)) (agree 0 2) (agree 0 3) (agree 2 3)
  obtain ⟨R0, hR0, hf0, hd0⟩ := face_factor dom u v (c1 := W 1) (c2 := W 2) (c3 := W 3)
    (triangles 0) (degΔ 0) (hdisj 1 2 1 3 (by decide)) (hdisj 1 2 2 3 (by decide))
    (hdisj 1 3 2 3 (by decide)) (agree 1 2) (agree 1 3) (agree 2 3)
  refine ⟨![R0, R1, R2, R3], fun j => by fin_cases j <;> simp [hR0, hR1, hR2, hR3],
    hd3, hd2, hd1, hd0, ?_⟩
  exact six_pencils_poly dom W (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) R0 R1 R2 R3
    (hdisj 0 1 2 3 (by decide)) (hdisj 0 2 1 3 (by decide)) (hdisj 0 3 1 2 (by decide))
    hf3 hf2 hf1 hf0

private theorem local_twist : ∀ m : Fin 4 → Bool,
    10 * count m ≤ 10 + 2 * (if count m = 2 then 1 else 0) + 4 * ∑ j, charge m j := by
  decide

private theorem local_pairs : ∀ m : Fin 4 → Bool,
    (if count m = 2 then 1 else 0 : ℕ) =
      (if m = pairMask 0 1 then 1 else 0) + (if m = pairMask 0 2 then 1 else 0) +
      (if m = pairMask 0 3 then 1 else 0) + (if m = pairMask 1 2 then 1 else 0) +
      (if m = pairMask 1 3 then 1 else 0) + (if m = pairMask 2 3 then 1 else 0) := by
  decide

omit [DecidableEq I] in
/-- **Twist budget near saturation.** If the total core incidence is `n + 4d - s`, the six
pair classes contain at least `4d - 5s` sites, so the four twists of `quartet_six_pencils`
have total degree at most `10 s`. -/
theorem near_saturated_class_bound (b : I → Fin 4 → Bool) (n d s : ℕ)
    (hn : Fintype.card I = n)
    (htot : (∑ x, count (b x)) + s = n + 4 * d)
    (hfaces : ∀ j, (∑ x, charge (b x) j) ≤ 2 * d) :
    8 * d ≤ 2 * ((univ.filter fun x => b x = pairMask 0 1).card +
      (univ.filter fun x => b x = pairMask 0 2).card +
      (univ.filter fun x => b x = pairMask 0 3).card +
      (univ.filter fun x => b x = pairMask 1 2).card +
      (univ.filter fun x => b x = pairMask 1 3).card +
      (univ.filter fun x => b x = pairMask 2 3).card) + 10 * s := by
  classical
  have total := sum_le_sum (s := (univ : Finset I)) (fun x _ => local_twist (b x))
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_comm (s := univ) (t := univ) (f := fun x j => charge (b x) j)] at total
  simp only [sum_const, card_univ, smul_eq_mul, hn] at total
  have split : (∑ j, ∑ x, charge (b x) j) =
      (∑ x, charge (b x) 0) + (∑ x, charge (b x) 1) +
      (∑ x, charge (b x) 2) + (∑ x, charge (b x) 3) := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [split] at total
  have pairs : (∑ x, (if count (b x) = 2 then 1 else 0 : ℕ)) =
      (univ.filter fun x => b x = pairMask 0 1).card +
      (univ.filter fun x => b x = pairMask 0 2).card +
      (univ.filter fun x => b x = pairMask 0 3).card +
      (univ.filter fun x => b x = pairMask 1 2).card +
      (univ.filter fun x => b x = pairMask 1 3).card +
      (univ.filter fun x => b x = pairMask 2 3).card := by
    simp only [Finset.card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun x _ => local_pairs (b x)
  have h₀ := hfaces 0
  have h₁ := hfaces 1
  have h₂ := hfaces 2
  have h₃ := hfaces 3
  omega

omit [DecidableEq I] in
/-- The face budgets `∑ charge ≤ 2d` of a noncollinear quartet of degree at most `d`. -/
theorem face_budgets_general (dom : I ↪ F) (u v : I → F) (W : Fin 4 → F[X] × F[X])
    (b : I → Fin 4 → Bool) (mask : ∀ x i, b x i = true ↔ AgreesAt (u x) (v x) (dom x) (W i))
    (d : ℕ) (degrees : ∀ i, (W i).1.natDegree ≤ d ∧ (W i).2.natDegree ≤ d)
    (triangles : ∀ j, threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2)) ≠ 0) :
    ∀ j, (∑ x, charge (b x) j) ≤ 2 * d := by
  classical
  intro j
  have tri := sum_coreCount_sub_one_le_natDegree dom u v (W (face j 0)) (W (face j 1))
    (W (face j 2)) univ (triangles j)
  have deg := natDegree_threeLineDeterminant_le_two_mul_sub_two (k := d + 1)
    (Nat.lt_succ_of_le (degrees (face j 0)).1) (Nat.lt_succ_of_le (degrees (face j 0)).2)
    (Nat.lt_succ_of_le (degrees (face j 1)).1) (Nat.lt_succ_of_le (degrees (face j 1)).2)
    (Nat.lt_succ_of_le (degrees (face j 2)).1) (Nat.lt_succ_of_le (degrees (face j 2)).2)
  have heq : (∑ x, charge (b x) j) =
      ∑ x ∈ univ, (coreCount (u x) (v x) (dom x) (W (face j 0)) (W (face j 1))
        (W (face j 2)) - 1) :=
    sum_congr rfl fun x _ => charge_eq_coreCount dom u v W b mask x j
  rw [heq]
  exact tri.trans (deg.trans (by omega))

/-- **Near-saturated quartets.** If four noncollinear heads of degree at most `d` have total
core incidence `n + 4d - s` against one received pair on an `n`-point domain, then the six
twisted two-full pencils of `quartet_six_pencils` exist with twists of total degree at most
`10 s`. At the second named prime at rate `1/8` and `671,088,640` errors the written quartet
reduction leaves exactly such quartets with `s ≤ 4`, so their twists have total degree at most
`40`. -/
theorem near_saturated_quartet_six_pencils (dom : I ↪ F) (u v : I → F)
    (W : Fin 4 → F[X] × F[X])
    (b : I → Fin 4 → Bool) (mask : ∀ x i, b x i = true ↔ AgreesAt (u x) (v x) (dom x) (W i))
    (n d s : ℕ) (hn : Fintype.card I = n)
    (degrees : ∀ i, (W i).1.natDegree ≤ d ∧ (W i).2.natDegree ≤ d)
    (triangles : ∀ j, threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2)) ≠ 0)
    (htot : (∑ x, count (b x)) + s = n + 4 * d) :
    let S : Fin 4 → Fin 4 → Finset I := fun i j => univ.filter fun x => b x = pairMask i j
    ∃ R : Fin 4 → F[X], (∀ j, R j ≠ 0) ∧
      (R 0).natDegree + (R 1).natDegree + (R 2).natDegree + (R 3).natDegree ≤ 10 * s ∧
      ∃ G₁ G₂ G₃ : F[X],
      R 0 * (nodalPoly dom (S 1 2) * nodalPoly dom (S 1 3)) -
          R 1 * (nodalPoly dom (S 0 2) * nodalPoly dom (S 0 3)) = nodalPoly dom (S 0 1) * G₁ ∧
      R 3 * (nodalPoly dom (S 0 2) * nodalPoly dom (S 1 2)) -
          R 2 * (nodalPoly dom (S 0 3) * nodalPoly dom (S 1 3)) = nodalPoly dom (S 2 3) * G₁ ∧
      R 0 * (nodalPoly dom (S 1 2) * nodalPoly dom (S 2 3)) +
          R 2 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 0 3)) = nodalPoly dom (S 0 2) * G₂ ∧
      R 1 * (nodalPoly dom (S 0 3) * nodalPoly dom (S 2 3)) +
          R 3 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 1 2)) = nodalPoly dom (S 1 3) * G₂ ∧
      R 0 * (nodalPoly dom (S 1 3) * nodalPoly dom (S 2 3)) -
          R 3 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 0 2)) = nodalPoly dom (S 0 3) * G₃ ∧
      R 1 * (nodalPoly dom (S 0 2) * nodalPoly dom (S 2 3)) -
          R 2 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 1 3)) =
            nodalPoly dom (S 1 2) * G₃ := by
  intro S
  have hq := quartet_six_pencils dom u v W b mask d degrees triangles
  dsimp only at hq
  obtain ⟨R, hR, hd3, hd2, hd1, hd0, rest⟩ := hq
  have hbound := near_saturated_class_bound b n d s hn htot
    (face_budgets_general dom u v W b mask d degrees triangles)
  exact ⟨R, hR, by omega, rest⟩

omit [DecidableEq I] in
/-- The total core incidence of a noncollinear quartet of degree at most `d` on an `n`-point
domain is at most `n + 4d`. -/
theorem core_total_le (dom : I ↪ F) (u v : I → F) (W : Fin 4 → F[X] × F[X])
    (b : I → Fin 4 → Bool) (mask : ∀ x i, b x i = true ↔ AgreesAt (u x) (v x) (dom x) (W i))
    (n d : ℕ) (hn : Fintype.card I = n)
    (degrees : ∀ i, (W i).1.natDegree ≤ d ∧ (W i).2.natDegree ≤ d)
    (triangles : ∀ j, threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2)) ≠ 0) :
    (∑ x, count (b x)) ≤ n + 4 * d := by
  classical
  have hfaces := face_budgets_general dom u v W b mask d degrees triangles
  have total := sum_le_sum (s := (univ : Finset I)) (fun x _ => local_layout' (b x))
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_comm (s := univ) (t := univ)
    (f := fun x j => charge (b x) j)] at total
  simp only [sum_const, card_univ, smul_eq_mul, hn] at total
  have split : (∑ j, ∑ x, charge (b x) j) =
      (∑ x, charge (b x) 0) + (∑ x, charge (b x) 1) +
      (∑ x, charge (b x) 2) + (∑ x, charge (b x) 3) := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [split] at total
  have h₀ := hfaces 0
  have h₁ := hfaces 1
  have h₂ := hfaces 2
  have h₃ := hfaces 3
  omega

/-- **The exceptional quartets at five eighths.** On a domain of `2^30` points, four heads of
degree at most `2^27 - 1` with no three collinear and total core incidence at least
`1,610,612,728 = n + 4d - 4` (the exceptional profiles `(1,1,1,q)`, `q ≤ 5`, of the written
quartet reduction at `671,088,640` errors) satisfy the six twisted two-full pencil
divisibilities with twists of total degree at most `40`. -/
theorem five_eighths_exceptional_quartet (dom : I ↪ F) (u v : I → F)
    (W : Fin 4 → F[X] × F[X])
    (b : I → Fin 4 → Bool) (mask : ∀ x i, b x i = true ↔ AgreesAt (u x) (v x) (dom x) (W i))
    (hn : Fintype.card I = 1073741824)
    (degrees : ∀ i, (W i).1.natDegree ≤ 134217727 ∧ (W i).2.natDegree ≤ 134217727)
    (triangles : ∀ j, threeLineDeterminant (W (face j 0)) (W (face j 1)) (W (face j 2)) ≠ 0)
    (htot : 1610612728 ≤ ∑ x, count (b x)) :
    let S : Fin 4 → Fin 4 → Finset I := fun i j => univ.filter fun x => b x = pairMask i j
    ∃ R : Fin 4 → F[X], (∀ j, R j ≠ 0) ∧
      (R 0).natDegree + (R 1).natDegree + (R 2).natDegree + (R 3).natDegree ≤ 40 ∧
      ∃ G₁ G₂ G₃ : F[X],
      R 0 * (nodalPoly dom (S 1 2) * nodalPoly dom (S 1 3)) -
          R 1 * (nodalPoly dom (S 0 2) * nodalPoly dom (S 0 3)) = nodalPoly dom (S 0 1) * G₁ ∧
      R 3 * (nodalPoly dom (S 0 2) * nodalPoly dom (S 1 2)) -
          R 2 * (nodalPoly dom (S 0 3) * nodalPoly dom (S 1 3)) = nodalPoly dom (S 2 3) * G₁ ∧
      R 0 * (nodalPoly dom (S 1 2) * nodalPoly dom (S 2 3)) +
          R 2 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 0 3)) = nodalPoly dom (S 0 2) * G₂ ∧
      R 1 * (nodalPoly dom (S 0 3) * nodalPoly dom (S 2 3)) +
          R 3 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 1 2)) = nodalPoly dom (S 1 3) * G₂ ∧
      R 0 * (nodalPoly dom (S 1 3) * nodalPoly dom (S 2 3)) -
          R 3 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 0 2)) = nodalPoly dom (S 0 3) * G₃ ∧
      R 1 * (nodalPoly dom (S 0 2) * nodalPoly dom (S 2 3)) -
          R 2 * (nodalPoly dom (S 0 1) * nodalPoly dom (S 1 3)) =
            nodalPoly dom (S 1 2) * G₃ := by
  intro S
  have hle := core_total_le dom u v W b mask 1073741824 134217727 hn degrees triangles
  have h := near_saturated_quartet_six_pencils dom u v W b mask 1073741824 134217727
    (1073741824 + 4 * 134217727 - ∑ x, count (b x)) hn degrees triangles (by omega)
  dsimp only at h
  obtain ⟨R, hR, hdeg, rest⟩ := h
  exact ⟨R, hR, by omega, rest⟩

end Physical

#print axioms six_pencils
#print axioms splitPencil_of_full_class
#print axioms saturated_quartet_six_pencils
#print axioms saturated_quartet_splitPencil
#print axioms quartet_six_pencils
#print axioms near_saturated_quartet_six_pencils
#print axioms five_eighths_exceptional_quartet

end ArkLib.ProximityGap.Frontier.SaturatedQuartetSixPencils
