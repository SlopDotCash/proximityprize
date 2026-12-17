/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FixedHasseBasis
import ArkLib.Research.ProximityGap.Frontier.VeroneseCheapRowPolarCap

/-! # Fixed Hasse jets through the polar population bound

This ports the fixed-jet determinant argument in `core-multiplicity-mca.md` through
site aggregation, vanishing maximal minors, extraction of a homogeneous polynomial,
and the existing sparse polar cap. The proof follows the ordinary-row assembly in
`VeroneseCheapRowPolarCap`, with its interpolation rows replaced by actual Hasse rows.

`uniform_polynomial_heads_polar_cap` is the end-to-end statement: for `h` distinct
polynomial heads and jets of orders at most `r`, it proves the documented correction
`V (Cfix - d)`, with `P = h * choose (r + 2) 2` and `V = h * r * (r + 1) * (r + 2)/ 3`.
The exact integer discard bound also improves the previous real Markov relaxation.

The algebraic jet arguments work in every characteristic. The polar step retains
`char K = 0` or `char K > m*(m-1)` in its explicit cast form, geometric irreducibility,
actual tangent equations, and the supplied height and lost-agreement budgets.
No Gauss-graph height estimate or new MCA threshold is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Polynomial MvPolynomial Finset Module Matrix
namespace ArkLib.ProximityGap.Frontier.FixedHassePolarCap
open FixedHasseTranslation TangentVeronesePacking VeroneseCheapRowPolarCap
open PlanePolarCap PlaneCurveReflexivity GeometricIrreducibilitySmoothPoint
local notation:9000 R "[X]" => Polynomial R

/-- Exact integer version of the expensive-row discard bound. -/
theorem integer_discard {α : Type*} (T : Finset α) (cost : α → ℕ) {k D B : ℕ}
    (hk : 0 < k) (hD : 0 < D) (hbud : ∑ i ∈ T, cost i ≤ B) :
    (T.filter (fun i => D ≤ k * cost i)).card ≤ B / ((D - 1)/ k+ 1) := by
  classical
  let E := T.filter (fun i => D ≤ k * cost i)
  have hmin (i : α) (hi : i ∈ E) : (D - 1)/ k+ 1 ≤ cost i := by
    have h := (mem_filter.mp hi).2
    have ht : D - 1 < cost i * k := by rw [mul_comm]; omega
    have := (Nat.div_lt_iff_lt_mul hk).mpr ht
    omega
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  calc
    E.card * ((D - 1)/ k+ 1) = ∑ _i ∈ E, ((D - 1)/ k+ 1) := by simp
    _ ≤ ∑ i ∈ E, cost i := sum_le_sum hmin
    _ ≤ ∑ i ∈ T, cost i := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ B := hbud

/-- The rounded bound never exceeds the unrounded Markov bound. -/
theorem integer_discard_le {k D B : ℕ} (hk : 0 < k) (hD : 0 < D) :
    B / ((D - 1)/ k+ 1) ≤ k * B / D := by
  have hceil : D ≤ ((D - 1)/ k+ 1) * k := by
    have hh := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self ((D - 1)/ k))
    simp only [Nat.succ_eq_add_one] at hh
    omega
  apply (Nat.le_div_iff_mul_le hD).mpr
  calc
    B / ((D - 1)/ k+ 1) * D ≤ B / ((D - 1)/ k+ 1) * (((D - 1)/ k+ 1) * k) :=
      Nat.mul_le_mul_left _ hceil
    _ = (B / ((D - 1)/ k+ 1) * ((D - 1)/ k+ 1)) * k := by ring
    _ ≤ B * k := Nat.mul_le_mul_right k (Nat.div_mul_le_self _ _)
    _ = k * B := mul_comm _ _

/-- Mixed fixed Hasse rows and ordinary candidate tangents on a plane curve. -/
theorem mixed_polar_cap {K I α : Type*} [Field K] [Fintype I]
    {s a p m b d t D' C₀ R₀ Cfix : ℕ}
    (has : a ≤ s) (hp_lt : p < (s + 2).choose 2)
    (hm : 2 ≤ m) (hbm : b ≤ m) (hms : s * (s - 1) < m)
    (hchar : ∀ k : ℕ, 0 < k → k ≤ m * (m - 1) → (k : K) ≠ 0)
    (dom : I ↪ K) (u v : I → K)
    -- `p` fixed rich-head rows
    (H_fix R_fix V_fix : Fin p → K[X]) (c_fix loss_fix : Fin p → ℕ) (S_fix : Fin p → Finset I)
    (ofix : Fin p → ℕ × ℕ)
    (hfixed_li : LinearIndependent (FractionRing K[X]) (fun r : Fin p =>
      fun j : ↥(monomials s) => mixed s j.val (ofix r)
        (algebraMap K[X] (FractionRing K[X]) (H_fix r))
        (algebraMap K[X] (FractionRing K[X]) (R_fix r))
        (algebraMap K[X] (FractionRing K[X]) (V_fix r))))
    (hfix_size : ∀ r, (S_fix r).card ≤ Cfix)
    (hfix_deg : ∀ r, (H_fix r).natDegree ≤ c_fix r ∧
      (R_fix r).natDegree ≤ d + c_fix r ∧ (V_fix r).natDegree ≤ d + c_fix r)
    (hfix_ag : ∀ r, ∀ z ∈ S_fix r,
      (R_fix r).eval (dom z) = u z * (H_fix r).eval (dom z) ∧
      (V_fix r).eval (dom z) = v z * (H_fix r).eval (dom z))
    (hfix_enough : ∀ r, t ≤ (S_fix r).card + loss_fix r)
    -- Geometrically irreducible curve `f` over `L = FractionRing K[X]`
    (f : (FractionRing K[X])[X][X])
    (hm_eq : (mv2EquivBiv.symm f).totalDegree = m)
    (hb : f.natDegree ≤ b)
    (hf_geom : Irreducible (mapBiv (algebraMap (FractionRing K[X])
      (AlgebraicClosure (FractionRing K[X]))) f))
    -- Candidate tangent family `T` on `f = 0`
    (T : Finset α) (pt : α → FractionRing K[X] × FractionRing K[X])
    (hpt_inj : Set.InjOn pt (T : Set α))
    (hpt_on : ∀ i ∈ T, (f.map (evalRingHom (pt i).1)).eval (pt i).2 = 0)
    (H R V : α → K[X]) (c loss : α → ℕ) (S : α → Finset I)
    (hH_ne : ∀ i ∈ T, H i ≠ 0)
    (hdeg : ∀ i ∈ T, (H i).natDegree ≤ c i ∧ (R i).natDegree ≤ d + c i ∧ (V i).natDegree ≤ d + c i)
    (hag : ∀ i ∈ T, ∀ z ∈ S i,
      (R i).eval (dom z) = u z * (H i).eval (dom z) ∧
      (V i).eval (dom z) = v z * (H i).eval (dom z))
    (henough : ∀ i ∈ T, t ≤ (S i).card + loss i)
    (htan : ∀ i ∈ T,
      algebraMap K[X] (FractionRing K[X]) (H i) *
        MvPolynomial.eval ![(pt i).1, (pt i).2] (pderiv 0 (mv2EquivBiv.symm f)) +
      algebraMap K[X] (FractionRing K[X]) (V i) *
        MvPolynomial.eval ![(pt i).1, (pt i).2] (pderiv 1 (mv2EquivBiv.symm f)) = 0)
    (hR_eq : ∀ i ∈ T,
      algebraMap K[X] (FractionRing K[X]) (R i) =
        (pt i).2 * algebraMap K[X] (FractionRing K[X]) (H i) -
        (pt i).1 * algebraMap K[X] (FractionRing K[X]) (V i))
    (hC₀ : ∑ i ∈ T, c i ≤ C₀)
    (hR₀ : ∑ i ∈ T, loss i ≤ R₀)
    (hD'_pos : 0 < D')
    (hgap : (a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d +
      a * (∑ r : Fin p, loss_fix r) + s * (∑ r : Fin p, c_fix r) +
      Cfix * (∑ r, ((ofix r).1 + (ofix r).2)) + D' ≤
      a * (s + 2).choose 2 * t + (∑ r, ((ofix r).1 + (ofix r).2)) * d) :
    T.card ≤ s * (m * (m - 1) - (m - b) * (m - b - 1)) +
      (a * R₀ + s * C₀) / ((D' - 1) / ((s + 2).choose 2 - p) +  1) := by
  classical
  let L := FractionRing K[X]
  let ι : K[X] →+* L := algebraMap K[X] L
  have hι_inj : Function.Injective ι := IsFractionRing.injective K[X] L
  let B := monomials s
  have hB_card : B.card = (s + 2).choose 2 := card_monomials s
  have hp_le : p ≤ B.card := by omega
  let k := B.card - p
  have hk_pos : 0 < k := by omega
  let cost : α → ℕ := fun i => a * loss i + s * c i
  have hcost_bud : ∑ i ∈ T, cost i ≤ a * R₀ + s * C₀ := by
    simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left a hR₀) (Nat.mul_le_mul_left s hC₀)
  let Texp := T.filter fun i => D' ≤ k * cost i
  let Tcheap := T.filter fun i => ¬ (D' ≤ k * cost i)
  have hcard_split : T.card = Tcheap.card + Texp.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := T) (p := fun i => D' ≤ k * cost i)).symm
  have hTexp_le : Texp.card ≤ (a * R₀ + s * C₀) / ((D' - 1)/ k+ 1) :=
    integer_discard T cost hk_pos hD'_pos hcost_bud
  -- Every maximal minor completing the fixed rows from the cheap family vanishes.
  let fixedL : Fin p → ↥B → L := fun r j =>
    mixed s j.val (ofix r) (ι (H_fix r)) (ι (R_fix r)) (ι (V_fix r))
  have hdet_zero : ∀ g : Fin (B.card - p) → α, (∀ idx, g idx ∈ Tcheap) →
      (Matrix.of (fun (row : Fin B.card) (col : Fin B.card) =>
        stackRows fixedL (fun idx j => TangentVeronesePacking.monomial s j.val
          (ι (H (g idx))) (ι (R (g idx))) (ι (V (g idx))))
          (Fin.cast (Nat.add_sub_of_le hp_le).symm row)
          ((finEquiv B).symm col))).det = 0 := by
    intro g hg
    let Hrow : Fin B.card → K[X] := fun row =>
      stackRows H_fix (fun idx => H (g idx)) (Fin.cast (Nat.add_sub_of_le hp_le).symm row)
    let Rrow : Fin B.card → K[X] := fun row =>
      stackRows R_fix (fun idx => R (g idx)) (Fin.cast (Nat.add_sub_of_le hp_le).symm row)
    let Vrow : Fin B.card → K[X] := fun row =>
      stackRows V_fix (fun idx => V (g idx)) (Fin.cast (Nat.add_sub_of_le hp_le).symm row)
    let crow : Fin B.card → ℕ := fun row =>
      stackRows c_fix (fun idx => c (g idx)) (Fin.cast (Nat.add_sub_of_le hp_le).symm row)
    let lossrow : Fin B.card → ℕ := fun row =>
      stackRows loss_fix (fun idx => loss (g idx)) (Fin.cast (Nat.add_sub_of_le hp_le).symm row)
    let Srow : Fin B.card → Finset I := fun row =>
      stackRows S_fix (fun idx => S (g idx)) (Fin.cast (Nat.add_sub_of_le hp_le).symm row)
    let orow : Fin B.card → ℕ × ℕ := fun row =>
      stackRows ofix (fun _ => (0,0)) (Fin.cast (Nat.add_sub_of_le hp_le).symm row)
    let Mpoly : Matrix (Fin B.card) (Fin B.card) K[X] := Matrix.of fun row col =>
      mixed s ((finEquiv B).symm col).val (orow row) (Hrow row) (Rrow row) (Vrow row)
    have hM_map : Mpoly.map ι = Matrix.of (fun row col =>
        stackRows fixedL (fun idx j => TangentVeronesePacking.monomial s j.val
          (ι (H (g idx))) (ι (R (g idx))) (ι (V (g idx))))
          (Fin.cast (Nat.add_sub_of_le hp_le).symm row)
          ((finEquiv B).symm col)) := by
      apply Matrix.ext; intro row col
      simp only [Matrix.map_apply, Mpoly, Matrix.of_apply, Hrow, Rrow, Vrow, orow]
      generalize Fin.cast (Nat.add_sub_of_le hp_le).symm row = r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · simp [stackRows, fixedL, map_mixed]
      · simp [stackRows, TangentVeronesePacking.monomial]
    rw [← hM_map]
    change (RingHom.mapMatrix ι Mpoly).det = 0
    rw [← RingHom.map_det]
    by_contra hdet_ne
    have hpoly_ne : Mpoly.det ≠ 0 := fun h0 => hdet_ne (by rw [h0, map_zero])
    have hinc := row_incidence s d a dom u v
      (fun i => Hrow (finEquiv B i)) (fun i => Rrow (finEquiv B i))
      (fun i => Vrow (finEquiv B i)) (fun i => crow (finEquiv B i))
      (fun i => orow (finEquiv B i))
      (by
        intro row
        dsimp only [Hrow, Rrow, Vrow, crow]
        generalize Fin.cast (Nat.add_sub_of_le hp_le).symm (finEquiv B row) = r
        refine Fin.addCases (fun i => ?_) (fun j => ?_) r
        · simpa [stackRows] using hfix_deg i
        · simpa [stackRows] using hdeg (g j) (Finset.mem_filter.mp (hg j)).1)
      (by
        have he : (fun i j : ↥B => mixed s j.val (orow (finEquiv B i))
            (Hrow (finEquiv B i)) (Rrow (finEquiv B i)) (Vrow (finEquiv B i))) =
            Mpoly.submatrix (finEquiv B) (finEquiv B) := by
          apply Matrix.ext; intro i j; simp [Mpoly]
        rw [he, Matrix.det_submatrix_equiv_self]
        exact hpoly_ne)
      (fun i => Srow (finEquiv B i))
      (by
        intro row z hz
        dsimp only [Rrow, Hrow, Vrow, Srow] at hz ⊢
        generalize Fin.cast (Nat.add_sub_of_le hp_le).symm (finEquiv B row) = r at hz ⊢
        refine Fin.addCases (fun i => ?_) (fun j => ?_) r hz
        · intro hz'; simpa [stackRows] using hfix_ag i z (by simpa [stackRows] using hz')
        · intro hz'; simpa [stackRows] using hag (g j) (Finset.mem_filter.mp (hg j)).1 z
            (by simpa [stackRows] using hz'))
    have hsum_eq (f : Fin B.card → ℕ) :
        ∑ i : ↥B, f (finEquiv B i) = ∑ i : Fin B.card, f i :=
      Equiv.sum_comp (finEquiv B) f
    rw [hsum_eq (fun i => (Srow i).card),
      hsum_eq (fun i => (orow i).1 + (orow i).2),
      hsum_eq (fun i => (Srow i).card * ((orow i).1 + (orow i).2)),
      hsum_eq (fun i => s * crow i)] at hinc
    have hsum_o : ∑ row : Fin B.card, ((orow row).1 + (orow row).2) =
        ∑ r : Fin p, ((ofix r).1 + (ofix r).2) := by
      rw [Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hp_le)).symm
        (fun r => (orow r).1 + (orow r).2)
        (fun r => (stackRows ofix (fun _ => (0,0)) r).1+
          (stackRows ofix (fun _ => (0,0)) r).2) (fun _ => rfl)]
      rw [Fin.sum_univ_add]; simp [stackRows]
    have hcharge : ∑ row : Fin B.card, (Srow row).card * ((orow row).1 + (orow row).2) ≤
        Cfix * ∑ r : Fin p, ((ofix r).1 + (ofix r).2) := by
      rw [Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hp_le)).symm
        (fun r => (Srow r).card * ((orow r).1 + (orow r).2))
        (fun r => (stackRows S_fix (fun idx => S (g idx)) r).card *
          ((stackRows ofix (fun _ => (0,0)) r).1+
           (stackRows ofix (fun _ => (0,0)) r).2)) (fun _ => rfl)]
      rw [Fin.sum_univ_add]
      simp only [stackRows, Fin.append_left, Fin.append_right, mul_zero,
        sum_const_zero, add_zero, mul_sum]
      exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hfix_size i)
    rw [hsum_o] at hinc
    have hsum_enough : B.card * t ≤ (∑ row : Fin B.card, (Srow row).card) +
        ∑ row : Fin B.card, lossrow row := by
      rw [← Finset.sum_add_distrib]
      calc B.card * t = ∑ _row : Fin B.card, t := by simp
        _ ≤ ∑ row : Fin B.card, ((Srow row).card + lossrow row) := Finset.sum_le_sum fun row _ => by
            dsimp only [Srow, lossrow]
            generalize Fin.cast (Nat.add_sub_of_le hp_le).symm row = r
            refine Fin.addCases (fun i => ?_) (fun j => ?_) r
            · simpa [stackRows] using hfix_enough i
            · simpa [stackRows] using henough (g j) (Finset.mem_filter.mp (hg j)).1
    have hsum_c : ∑ row : Fin B.card, crow row =
        (∑ r : Fin p, c_fix r) + ∑ idx : Fin k, c (g idx) := by
      rw [Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hp_le)).symm crow
        (fun r => stackRows c_fix (fun idx => c (g idx)) r) (fun _ => rfl)]
      rw [Fin.sum_univ_add]; simp [stackRows]; rfl
    have hsum_loss : ∑ row : Fin B.card, lossrow row =
        (∑ r : Fin p, loss_fix r) + ∑ idx : Fin k, loss (g idx) := by
      rw [Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hp_le)).symm lossrow
        (fun r => stackRows loss_fix (fun idx => loss (g idx)) r) (fun _ => rfl)]
      rw [Fin.sum_univ_add]; simp [stackRows]; rfl
    have hcheap_sum : ∑ idx : Fin k, cost (g idx) < D' := by
      have hmul_lt : k * ∑ idx : Fin k, cost (g idx) < k * D' := by
        rw [Finset.mul_sum]
        calc ∑ idx : Fin k, k * cost (g idx)
            < ∑ _idx : Fin k, D' := Finset.sum_lt_sum_of_nonempty
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩)
                (fun idx _ => lt_of_not_ge (Finset.mem_filter.mp (hg idx)).2)
          _ = k * D' := by simp [k]
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have hcost_eq : ∑ idx : Fin k, cost (g idx) =
        a * (∑ idx : Fin k, loss (g idx)) + s * (∑ idx : Fin k, c (g idx)) := by
      simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [(monomials s).sum_coe_sort (fun j => a - (j.1 + j.2)),
      (monomials s).sum_coe_sort (fun j => j.1 + j.2), sum_sub_weight_monomials s a has,
      sum_weight_monomials s, ← Finset.mul_sum] at hinc
    have hmul_en := Nat.mul_le_mul_left a hsum_enough
    rw [Nat.mul_add, ← mul_assoc] at hmul_en
    have hBt : a * B.card * t = a * (s + 2).choose 2 * t := by rw [hB_card]
    rw [hsum_c] at hinc
    rw [hsum_loss] at hmul_en
    have hring1 : a * (∑ r : Fin p, loss_fix r + ∑ idx : Fin k, loss (g idx)) =
        a * (∑ r : Fin p, loss_fix r) + a * (∑ idx : Fin k, loss (g idx)) := Nat.mul_add _ _ _
    have hring2 : s * (∑ r : Fin p, c_fix r + ∑ idx : Fin k, c (g idx)) =
        s * (∑ r : Fin p, c_fix r) + s * (∑ idx : Fin k, c (g idx)) := Nat.mul_add _ _ _
    have hring3 : Fintype.card I * (a + 2).choose 3 =
        (a + 2).choose 3 * Fintype.card I := mul_comm _ _
    omega
  -- Extract nonzero degree-`s` dual curve `Q : MvPolynomial (Fin 3) L` vanishing on `Tcheap`.
  obtain ⟨Q, hQ_hom, hQ_ne, _, hQ_van⟩ := exists_dual_curve_of_vanishing_minors B Subset.rfl hp_le
    fixedL hfixed_li Tcheap (fun i => ι (H i)) (fun i => ι (R i)) (fun i => ι (V i)) hdet_zero
  -- Map `Tcheap` injectively into `S_pts : Finset (L × L)` and apply `polar_affine_card_le`!
  let S_pts : Finset (L × L) := Tcheap.image pt
  have hS_card : S_pts.card = Tcheap.card :=
    Finset.card_image_of_injOn (hpt_inj.mono (Finset.filter_subset _ _))
  have hcharL : ∀ j : ℕ, 0 < j → j ≤ m * (m - 1) → (j : L) ≠ 0 := by
    intro j hj1 hj2 h0
    apply hchar j hj1 hj2
    have h1 : ι (Polynomial.C (j : K)) = 0 := by simpa [map_natCast] using h0
    exact Polynomial.C_eq_zero.mp ((map_eq_zero_iff ι hι_inj).mp h1)
  -- Define `H_pt, R_pt, V_pt : L × L → L` via the unique preimage in `Tcheap`.
  let H_pt : L × L → L := fun q =>
    if h : ∃ i ∈ Tcheap, pt i = q then ι (H (Classical.choose h)) else 0
  let R_pt : L × L → L := fun q =>
    if h : ∃ i ∈ Tcheap, pt i = q then ι (R (Classical.choose h)) else 0
  let V_pt : L × L → L := fun q =>
    if h : ∃ i ∈ Tcheap, pt i = q then ι (V (Classical.choose h)) else 0
  have hH_pt (i : α) (hi : i ∈ Tcheap) : H_pt (pt i) = ι (H i) := by
    have hex : ∃ k ∈ Tcheap, pt k = pt i := ⟨i, hi, rfl⟩
    have heq : Classical.choose hex = i :=
      hpt_inj (Finset.mem_filter.mp (Classical.choose_spec hex).1).1
        (Finset.mem_filter.mp hi).1 (Classical.choose_spec hex).2
    simp only [H_pt, hex, ↓reduceDIte, heq]
  have hR_pt (i : α) (hi : i ∈ Tcheap) : R_pt (pt i) = ι (R i) := by
    have hex : ∃ k ∈ Tcheap, pt k = pt i := ⟨i, hi, rfl⟩
    have heq : Classical.choose hex = i :=
      hpt_inj (Finset.mem_filter.mp (Classical.choose_spec hex).1).1
        (Finset.mem_filter.mp hi).1 (Classical.choose_spec hex).2
    simp only [R_pt, hex, ↓reduceDIte, heq]
  have hV_pt (i : α) (hi : i ∈ Tcheap) : V_pt (pt i) = ι (V i) := by
    have hex : ∃ k ∈ Tcheap, pt k = pt i := ⟨i, hi, rfl⟩
    have heq : Classical.choose hex = i :=
      hpt_inj (Finset.mem_filter.mp (Classical.choose_spec hex).1).1
        (Finset.mem_filter.mp hi).1 (Classical.choose_spec hex).2
    simp only [V_pt, hex, ↓reduceDIte, heq]
  have hS_cap : S_pts.card ≤ s * (m * (m - 1) - (m - b) * (m - b - 1)) := by
    refine polar_affine_card_le f hm_eq hm hb hbm hf_geom hcharL Q hQ_hom hQ_ne hms S_pts
      (fun q hq => ?_) H_pt R_pt V_pt
      (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact hpt_on i (Finset.mem_filter.mp hi).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      rw [hH_pt i hi]
      exact (map_ne_zero_iff ι hι_inj).mpr (hH_ne i (Finset.mem_filter.mp hi).1)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      rw [hH_pt i hi, hV_pt i hi]
      exact htan i (Finset.mem_filter.mp hi).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      rw [hH_pt i hi, hR_pt i hi, hV_pt i hi]
      exact hR_eq i (Finset.mem_filter.mp hi).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      rw [hH_pt i hi, hR_pt i hi, hV_pt i hi]
      exact hQ_van i hi
  rw [hS_card] at hS_cap
  have hk_eq : k = (s + 2).choose 2 - p := by dsimp only [k]; rw [hB_card]
  rw [hk_eq] at hTexp_le
  omega


/-- Full fixed polynomial Hasse-jet polar cap. Independence and determinant
vanishing are proved, not hypotheses; the supplied geometric data and degree
and agreement budgets are exactly those of the ordinary polar-cap theorem. -/
theorem polynomial_heads_polar_cap {K I α ι : Type*}
    [Field K] [Fintype I] [Fintype ι]
    {s a p m b d t D' C₀ R₀ Cfix ell : ℕ}
    (has : a ≤ s) (hp_lt : p < (s + 2).choose 2)
    (hm : 2 ≤ m) (hbm : b ≤ m) (hms : s * (s - 1) < m)
    (hchar : ∀ k : ℕ, 0 < k → k ≤ m * (m - 1) → (k : K) ≠ 0)
    (dom : I ↪ K) (u v : I → K)
    (Afix Bfix : ι → K[X])
    (hheads : Function.Injective (fun i => (Afix i, Bfix i)))
    (q : ι → ℕ) (hq : ∑ i, q i ≤ s + 1)
    (head : Fin p → ι) (ofix : Fin p → ℕ × ℕ)
    (hslots : Function.Injective (fun i => (head i, ofix i)))
    (horders : ∀ i, (ofix i).1 + (ofix i).2 < q (head i))
    (Sfix : ι → Finset I)
    (hfix_size : ∀ r, (Sfix r).card ≤ Cfix)
    (hfix_deg : ∀ r, (Afix r).natDegree ≤ d ∧ (Bfix r).natDegree ≤ d)
    (hfix_ag : ∀ r, ∀ z ∈ Sfix r,
      (Afix r).eval (dom z) = u z ∧ (Bfix r).eval (dom z) = v z)
    (hfix_enough : ∀ r, t ≤ (Sfix r).card + ell)
    -- Geometrically irreducible curve `f` over `L = FractionRing K[X]`
    (f : (FractionRing K[X])[X][X])
    (hm_eq : (mv2EquivBiv.symm f).totalDegree = m)
    (hb : f.natDegree ≤ b)
    (hf_geom : Irreducible (mapBiv (algebraMap (FractionRing K[X])
      (AlgebraicClosure (FractionRing K[X]))) f))
    -- Candidate tangent family `T` on `f = 0`
    (T : Finset α) (pt : α → FractionRing K[X] × FractionRing K[X])
    (hpt_inj : Set.InjOn pt (T : Set α))
    (hpt_on : ∀ i ∈ T, (f.map (evalRingHom (pt i).1)).eval (pt i).2 = 0)
    (H R V : α → K[X]) (c loss : α → ℕ) (S : α → Finset I)
    (hH_ne : ∀ i ∈ T, H i ≠ 0)
    (hdeg : ∀ i ∈ T, (H i).natDegree ≤ c i ∧ (R i).natDegree ≤ d + c i ∧ (V i).natDegree ≤ d + c i)
    (hag : ∀ i ∈ T, ∀ z ∈ S i,
      (R i).eval (dom z) = u z * (H i).eval (dom z) ∧
      (V i).eval (dom z) = v z * (H i).eval (dom z))
    (henough : ∀ i ∈ T, t ≤ (S i).card + loss i)
    (htan : ∀ i ∈ T,
      algebraMap K[X] (FractionRing K[X]) (H i) *
        MvPolynomial.eval ![(pt i).1, (pt i).2] (pderiv 0 (mv2EquivBiv.symm f)) +
      algebraMap K[X] (FractionRing K[X]) (V i) *
        MvPolynomial.eval ![(pt i).1, (pt i).2] (pderiv 1 (mv2EquivBiv.symm f)) = 0)
    (hR_eq : ∀ i ∈ T,
      algebraMap K[X] (FractionRing K[X]) (R i) =
        (pt i).2 * algebraMap K[X] (FractionRing K[X]) (H i) -
        (pt i).1 * algebraMap K[X] (FractionRing K[X]) (V i))
    (hC₀ : ∑ i ∈ T, c i ≤ C₀)
    (hR₀ : ∑ i ∈ T, loss i ≤ R₀)
    (hD'_pos : 0 < D')
    (hgap : (a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d +
      a * p * ell +
      Cfix * (∑ r, ((ofix r).1 + (ofix r).2)) + D' ≤
      a * (s + 2).choose 2 * t + (∑ r, ((ofix r).1 + (ofix r).2)) * d) :
    T.card ≤ s * (m * (m - 1) - (m - b) * (m - b - 1)) +
      (a * R₀ + s * C₀) / ((D' - 1) / ((s + 2).choose 2 - p) +  1) := by
  classical
  let ιK := algebraMap K[X] (FractionRing K[X])
  have hinj : Function.Injective ιK := IsFractionRing.injective K[X] _
  have hpoints : Function.Injective (fun i => (ιK (Afix i), ιK (Bfix i))) := by
    intro i j hh
    apply hheads
    exact Prod.ext (hinj (congrArg Prod.fst hh)) (hinj (congrArg Prod.snd hh))
  have hli := FixedHasseBasis.indexed_independent
    (fun i => (ιK (Afix i), ιK (Bfix i))) hpoints q hq head ofix hslots horders
  apply mixed_polar_cap has hp_lt hm hbm hms hchar dom u v
    (fun _ => 1) (fun i => Afix (head i)) (fun i => Bfix (head i))
    (fun _ => 0) (fun _ => ell) (fun i => Sfix (head i)) ofix
    (by simpa only [map_one, mixed, one_pow, one_mul] using hli)
    (fun i => hfix_size (head i))
    (by intro i; simpa using hfix_deg (head i))
    (by intro i z hz; simpa using hfix_ag (head i) z hz)
    (fun i => hfix_enough (head i))
    f hm_eq hb hf_geom T pt hpt_inj hpt_on H R V c loss S hH_ne hdeg hag henough
    htan hR_eq hC₀ hR₀ hD'_pos
  simpa [mul_assoc] using hgap

/-- All two-variable Hasse jets of orders at most `r` at each of `h` distinct
polynomial heads. This discharges the full fixed-jet interpolation step in
`core-multiplicity-mca.md`, with `q = r + 1`, and rounds the discard threshold up. -/
theorem uniform_polynomial_heads_polar_cap {K I α : Type*} [Field K] [Fintype I]
    {s a h r m b d t D' C₀ R₀ Cfix ell : ℕ}
    (has : a ≤ s) (hp_lt : h * (r + 2).choose 2 < (s + 2).choose 2)
    (hm : 2 ≤ m) (hbm : b ≤ m) (hms : s * (s - 1) < m)
    (hchar : ∀ k : ℕ, 0 < k → k ≤ m * (m - 1) → (k : K) ≠ 0)
    (dom : I ↪ K) (u v : I → K)
    (Afix Bfix : Fin h → K[X])
    (hheads : Function.Injective (fun i => (Afix i, Bfix i)))
    (hmult : h * (r + 1) ≤ s + 1)
    (Sfix : Fin h → Finset I)
    (hfix_size : ∀ r, (Sfix r).card ≤ Cfix)
    (hfix_deg : ∀ r, (Afix r).natDegree ≤ d ∧ (Bfix r).natDegree ≤ d)
    (hfix_ag : ∀ r, ∀ z ∈ Sfix r,
      (Afix r).eval (dom z) = u z ∧ (Bfix r).eval (dom z) = v z)
    (hfix_enough : ∀ r, t ≤ (Sfix r).card + ell)
    -- Geometrically irreducible curve `f` over `L = FractionRing K[X]`
    (f : (FractionRing K[X])[X][X])
    (hm_eq : (mv2EquivBiv.symm f).totalDegree = m)
    (hb : f.natDegree ≤ b)
    (hf_geom : Irreducible (mapBiv (algebraMap (FractionRing K[X])
      (AlgebraicClosure (FractionRing K[X]))) f))
    -- Candidate tangent family `T` on `f = 0`
    (T : Finset α) (pt : α → FractionRing K[X] × FractionRing K[X])
    (hpt_inj : Set.InjOn pt (T : Set α))
    (hpt_on : ∀ i ∈ T, (f.map (evalRingHom (pt i).1)).eval (pt i).2 = 0)
    (H R V : α → K[X]) (c loss : α → ℕ) (S : α → Finset I)
    (hH_ne : ∀ i ∈ T, H i ≠ 0)
    (hdeg : ∀ i ∈ T, (H i).natDegree ≤ c i ∧ (R i).natDegree ≤ d + c i ∧ (V i).natDegree ≤ d + c i)
    (hag : ∀ i ∈ T, ∀ z ∈ S i,
      (R i).eval (dom z) = u z * (H i).eval (dom z) ∧
      (V i).eval (dom z) = v z * (H i).eval (dom z))
    (henough : ∀ i ∈ T, t ≤ (S i).card + loss i)
    (htan : ∀ i ∈ T,
      algebraMap K[X] (FractionRing K[X]) (H i) *
        MvPolynomial.eval ![(pt i).1, (pt i).2] (pderiv 0 (mv2EquivBiv.symm f)) +
      algebraMap K[X] (FractionRing K[X]) (V i) *
        MvPolynomial.eval ![(pt i).1, (pt i).2] (pderiv 1 (mv2EquivBiv.symm f)) = 0)
    (hR_eq : ∀ i ∈ T,
      algebraMap K[X] (FractionRing K[X]) (R i) =
        (pt i).2 * algebraMap K[X] (FractionRing K[X]) (H i) -
        (pt i).1 * algebraMap K[X] (FractionRing K[X]) (V i))
    (hC₀ : ∑ i ∈ T, c i ≤ C₀)
    (hR₀ : ∑ i ∈ T, loss i ≤ R₀)
    (hD'_pos : 0 < D')
    (hgap : (a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d +
      a * (h * (r + 2).choose 2) * ell +
      Cfix * (h * (r * (r + 1) * (r + 2)/ 3)) + D' ≤
      a * (s + 2).choose 2 * t + (h * (r * (r + 1) * (r + 2)/ 3)) * d) :
    T.card ≤ s * (m * (m - 1) - (m - b) * (m - b - 1)) +
      (a * R₀ + s * C₀) / ((D' - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) +  1) := by
  classical
  let J := Fin h × ↥(monomials r)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hcard : Fintype.card J = h * (r + 2).choose 2 := by
    simp [J, card_monomials]
  have hsum : (∑ i : Fin (Fintype.card J), ((e i).2.val.1 + (e i).2.val.2)) =
      h * (r * (r + 1) * (r + 2)/ 3) := by
    change (∑ i, (fun j : J => j.2.val.1 + j.2.val.2) (e i)) = _
    rw [Equiv.sum_comp e (fun j : J => j.2.val.1 + j.2.val.2)]
    change (∑ i : Fin h × ↥(monomials r), (i.2.val.1 + i.2.val.2)) = _
    simp only [Fintype.sum_prod_type]
    simp only [(monomials r).sum_coe_sort (fun j => j.1 + j.2), sum_weight_monomials]
    simp
  have hh := polynomial_heads_polar_cap has (by simpa only [hcard] using hp_lt)
    hm hbm hms hchar dom u v Afix Bfix hheads (fun _ => r + 1)
    (by simpa using hmult) (fun i => (e i).1) (fun i => (e i).2.val)
    (by
      intro i j hij
      apply e.injective
      apply Prod.ext
      · exact congrArg (fun x : Fin h × (ℕ × ℕ) => x.1) hij
      · apply Subtype.ext; exact congrArg Prod.snd hij)
    (by intro i; have := (mem_filter.mp (e i).2.property).2; omega)
    Sfix hfix_size hfix_deg hfix_ag hfix_enough
    f hm_eq hb hf_geom T pt hpt_inj hpt_on H R V c loss S hH_ne hdeg hag henough
    htan hR_eq hC₀ hR₀ hD'_pos
    (by simpa only [hcard, hsum] using hgap)
  simpa only [hcard] using hh

/-- The sparse polar count is bounded by the per-plane-degree polar price. -/
theorem sparse_price {m b s : ℕ} (hbm : b ≤ m) :
    s * (m * (m - 1) - (m - b) * (m - b - 1)) ≤ m * (2 * s * b) := by
  have hh : m * (m - 1) - (m - b) * (m - b - 1) ≤ 2 * b * m := by
    apply Nat.sub_le_iff_le_add.mpr
    by_cases hm : m = 0
    · subst m; simp
    have hm1 : m - 1 + 1=m := Nat.sub_add_cancel (by omega)
    have hb1 : m - b + b=m := Nat.sub_add_cancel hbm
    by_cases hz : m - b=0
    · rw [hz]; nlinarith
    have hz1 : m - b - 1 + 1=m - b := Nat.sub_add_cancel (by omega)
    nlinarith
  calc
    _ ≤ s * (2 * b * m) := Nat.mul_le_mul_left s hh
    _ = _ := by ring

/-- Rounding one unit of budget up suffices simultaneously for every degree `m`. -/
theorem scaled_div_le {B D m : ℕ} (hD : 0 < D) :
    m * B / D ≤ m * ((B + D - 1) / D) := by
  have hceil : B ≤ ((B + D - 1) / D) * D := by
    have hr := Nat.mod_lt (B + D - 1) hD
    have he := Nat.mod_add_div (B + D - 1) D
    rw [mul_comm D] at he
    omega
  calc
    _ ≤ (m * (((B + D - 1) / D) * D)) / D := Nat.div_le_div_right (Nat.mul_le_mul_left m hceil)
    _ = _ := by rw [← mul_assoc, Nat.mul_div_cancel _ hD]

/-- After the actual polar-cap theorem, add an independently bounded exceptional
population and obtain the written per-degree price. -/
theorem priced_population {N E m b s a R H D k : ℕ}
    (hbm : b ≤ m)
    (hcap : N ≤ s * (m * (m - 1) - (m - b) * (m - b - 1)) +
      (a * (m * R) + s * (m * H)) / ((D - 1) / k + 1))
    (hex : E ≤ m * (4 * b - 2)) :
    N + E ≤ m * (4 * b - 2 + 2 * s * b+
      ((a * R + s * H) + ((D - 1) / k + 1) - 1) / ((D - 1) / k + 1)) := by
  have hp := sparse_price (s := s) hbm
  have hd := scaled_div_le (B := a * R + s * H) (m := m)
    (Nat.succ_pos ((D - 1) / k))
  have hn : a * (m * R) + s * (m * H)=m * (a * R + s * H) := by ring
  rw [hn] at hcap
  simp only [Nat.succ_eq_add_one] at hd
  calc
    N + E ≤ (m * (2 * s * b) + m * (((a * R + s * H) + ((D - 1) / k + 1) - 1) / ((D - 1) / k + 1)))+
        m * (4 * b - 2) := by omega
    _ = _ := by ring
#print axioms sparse_price
#print axioms scaled_div_le
#print axioms priced_population
#print axioms integer_discard
#print axioms integer_discard_le
#print axioms mixed_polar_cap
#print axioms polynomial_heads_polar_cap
#print axioms uniform_polynomial_heads_polar_cap
end ArkLib.ProximityGap.Frontier.FixedHassePolarCap
