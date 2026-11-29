/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CarbonMCAP1HalfQuarticInterval
import ArkLib.Research.ProximityGap.Frontier.FourHeadPartitionAllocation
import ArkLib.Research.ProximityGap.Frontier.HalfSuccessorListEquivalence

/-! # The first-prime half-rate window reduces to a four-head allocation test

At rate `1/2` on length `n = 2^30` (`k = 2^29`), for every error count
`e = 268,435,457 + j` with `0 ≤ j ≤ 17,605,042` (that is, `268,435,457 ≤ e ≤ 286,040,499`),
on every injective evaluation domain over a finite field of characteristic above `6,404` with
more than `16 n^2` elements, and at every positive interleaving width:

  `n / |F| < ε_MCA((268,435,457 + j)/n)  ↔  HasFourHeadAllocation dom k (805,306,366 - j)`.

`HasFourHeadAllocation dom k T` asks for four distinct scalar polynomials `f_i` of degree at most
`k - 2` (normalized by `f 0 = 0`) and an assignment of every coordinate either to one head's
equality class or to a hole, such that every head's occupied core has at least `T` coordinates
and the allocation capacity (one label per non-unanimous occupied coordinate plus one label per
distinct head value at each hole) exceeds `n`.

* The necessity direction (`allocation_of_cover`, `allocation_of_over_budget`) is new: the
  kernel-checked four-head cover `CarbonMCAP1HalfQuarticInterval.four_collinear_cover_interval`
  is turned into an allocation whose capacity bounds the actual bad-scalar count. Each bad label
  has a fresh coordinate outside its head's joint core; an occupied coordinate supplies at most
  the primitive-direction scalar, and a hole supplies at most one scalar per distinct head value.
* The sufficiency direction is `FourHeadPartitionAllocation.realize`.
* `firstPrime_mcaDeltaStar_ge_iff` specializes to the first named prime `P1`: for
  `0 ≤ j ≤ 17,605,042`, `(268,435,458 + j)/2^30 ≤ δ*_MCA` iff no allocation exists at
  `T = 805,306,366 - j`. Hence on this window the first failing count is
  `268,435,457 + min{j : HasFourHeadAllocation firstDomain 2^29 (805,306,366 - j)}`.
* Two kernel-checked consequences of any allocation (no field hypothesis):
  `holes_bound` (`3 |holes| + 8T ≤ 3n + 6k - 12`, so at most `(4 + 8j)/3` holes at
  `T = 805,306,366 - j`) and `capacity_le_holes` (`capacity ≤ n + 3 |holes|`, so an allocation
  with capacity above `n` has a hole). Together: exactly one hole at `j = 0`
  (`P1HalfFourFiberStratum.holes_of_over_budget`).
-/

set_option autoImplicit false

noncomputable section

namespace ArkLib.ProximityGap.Frontier.P1HalfFourHeadAllocationIff

open Polynomial Finset Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge HalfPredecessorSecantLines
open HalfPredecessorLineCoreGeometry HalfPredecessorRateQuarterDeterminantCollapse
open HalfPredecessorRateQuarterPrimitiveDirection
open HalfPredecessorRateQuarterCollapsedClusterInjection
open _root_.ProximityGap.FourHeadPartitionAllocation
  (occupiedCore capacity ordinary holes background)
open scoped NNReal ENNReal

section Generic

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [Nonempty I] [DecidableEq I]

/-- The four-head allocation test: four distinct scalar polynomials of degree at most `k - 2`
(normalized by `f 0 = 0`) and an assignment of coordinates to equality classes or holes with all
occupied cores of size at least `T` and capacity exceeding the block length. -/
def HasFourHeadAllocation (dom : I ↪ F) (k T : ℕ) : Prop :=
  ∃ (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)),
    f 0 = 0 ∧ Function.Injective f ∧ (∀ i, (f i).natDegree + 2 ≤ k) ∧
    (∀ i, T ≤ (occupiedCore dom f choice i).card) ∧
    Fintype.card I < capacity dom f choice

/-- The allocation test is monotone in the core requirement. -/
theorem HasFourHeadAllocation.mono {dom : I ↪ F} {k T T' : ℕ} (hT : T' ≤ T)
    (h : HasFourHeadAllocation dom k T) : HasFourHeadAllocation dom k T' := by
  obtain ⟨f, choice, h0, hinj, hdeg, hcore, hcap⟩ := h
  exact ⟨f, choice, h0, hinj, hdeg, fun i => hT.trans (hcore i), hcap⟩

omit [Nonempty I] in
private theorem ordinary_holes_disjoint (dom : I ↪ F) (f : Fin 4 → F[X])
    (choice : I → Option (Fin 4)) : Disjoint (ordinary dom f choice) (holes choice) := by
  rw [disjoint_left]
  intro x ho hh
  have h1 := (mem_filter.mp ho).2.1
  rw [(mem_filter.mp hh).2] at h1
  simp at h1

omit [Nonempty I] in
/-- A hole supplies at most four labels, so the capacity is at most `n + 3 |holes|`. -/
theorem capacity_le_holes (dom : I ↪ F) (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)) :
    capacity dom f choice + (univ.filter fun x => (choice x).isSome ∧
        x ∉ ordinary dom f choice).card ≤
      Fintype.card I + 3 * (holes choice).card := by
  classical
  unfold capacity
  have h1 : ∑ x : ↥(holes choice), (univ.image fun i => (f i).eval (dom x.val)).card ≤
      ∑ _x : ↥(holes choice), 4 :=
    sum_le_sum fun x _ => card_image_le.trans (by simp)
  simp only [sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at h1
  let U := univ.filter fun x => (choice x).isSome ∧ x ∉ ordinary dom f choice
  have hdisj1 := ordinary_holes_disjoint dom f choice
  have hdisj2 : Disjoint (ordinary dom f choice ∪ holes choice) U := by
    rw [disjoint_left]
    intro x hx hU
    obtain ⟨_, hsome, hno⟩ := mem_filter.mp hU
    rcases mem_union.mp hx with ho | hh
    · exact hno ho
    · rw [(mem_filter.mp hh).2] at hsome
      simp at hsome
  have hc1 := card_union_of_disjoint hdisj1
  have hc2 := card_union_of_disjoint hdisj2
  have hle := card_le_univ (ordinary dom f choice ∪ holes choice ∪ U)
  change (ordinary dom f choice).card + _ + U.card ≤ _
  omega

omit [Nonempty I] in
/-- Every allocation has capacity at most four labels per coordinate. -/
theorem capacity_le (dom : I ↪ F) (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)) :
    capacity dom f choice ≤ 4 * Fintype.card I := by
  have h := capacity_le_holes dom f choice
  have hh := card_le_univ (holes choice)
  omega

/-- **Allocation extraction from a four-head cover.** Four distinct collinear heads covering every
bad scalar, with a nonconstant primitive direction, give a four-head allocation of the scalar
multipliers whose occupied cores contain the joint cores and whose capacity bounds the number of
bad scalars. -/
theorem allocation_of_cover {k : ℕ} {δ : ℝ≥0} {dom : I ↪ F} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom k δ u)
    (H : Finset (LineParameter F)) (hH : H ⊆ lineParameters fam) (hH4 : H.card = 4)
    (hcov : fam.G ⊆ H.biUnion (pointsOn fam))
    (a b : LineParameter F) (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hdet : ∀ L ∈ H, lineDeterminant a b L = 0)
    (hdir : (primitiveIntercept a b).natDegree ≠ 0 ∨ (primitiveSlope a b).natDegree ≠ 0) :
    ∃ (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)),
      f 0 = 0 ∧ Function.Injective f ∧ (∀ i, (f i).natDegree + 2 ≤ k) ∧
      (∀ i, ∃ L ∈ H, jointCore dom (u 0) (u 1) L.1 L.2 ⊆ occupiedCore dom f choice i) ∧
      fam.G.card ≤ capacity dom f choice := by
  classical
  have hpair_sub : ({a, b} : Finset (LineParameter F)) ⊆ H := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxb
    · exact ha
    · exact mem_singleton.mp hxb ▸ hb
  have hrem_card : (H \ {a, b}).card = 2 := by
    rw [card_sdiff_of_subset hpair_sub, card_pair hab, hH4]
  obtain ⟨c, d_h, hcd, hrem_eq⟩ := card_eq_two.mp hrem_card
  have hc_sdiff : c ∈ H \ {a, b} := hrem_eq ▸ mem_insert_self c {d_h}
  have hd_sdiff : d_h ∈ H \ {a, b} := hrem_eq ▸ mem_insert_of_mem (mem_singleton_self d_h)
  have hcH : c ∈ H := (mem_sdiff.mp hc_sdiff).1
  have hdH : d_h ∈ H := (mem_sdiff.mp hd_sdiff).1
  have hca : c ≠ a := fun h => (mem_sdiff.mp hc_sdiff).2 (by simp [h])
  have hcb : c ≠ b := fun h => (mem_sdiff.mp hc_sdiff).2 (by simp [h])
  have hda : d_h ≠ a := fun h => (mem_sdiff.mp hd_sdiff).2 (by simp [h])
  have hdb : d_h ≠ b := fun h => (mem_sdiff.mp hd_sdiff).2 (by simp [h])
  have hH_list : H = {a, b, c, d_h} := by
    ext x
    constructor
    · intro hx
      by_cases h12 : x ∈ ({a, b} : Finset (LineParameter F))
      · rcases mem_insert.mp h12 with rfl | hxb
        · simp
        · simp [mem_singleton.mp hxb]
      · have hxcd : x ∈ ({c, d_h} : Finset (LineParameter F)) :=
          hrem_eq ▸ mem_sdiff.mpr ⟨hx, h12⟩
        rcases mem_insert.mp hxcd with rfl | hxd
        · simp
        · simp [mem_singleton.mp hxd]
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  let h_head : Fin 4 → LineParameter F := ![a, b, c, d_h]
  have hh_mem (i : Fin 4) : h_head i ∈ H := by fin_cases i <;> simp [h_head, ha, hb, hcH, hdH]
  have hh_inj : Function.Injective h_head := by
    intro i j hij
    rcases i with ⟨_ | _ | _ | _ | _, hi⟩
    · rcases j with ⟨_ | _ | _ | _ | _, hj⟩
      · rfl
      · exact (hab hij).elim
      · exact (hca hij.symm).elim
      · exact (hda hij.symm).elim
      · omega
    · rcases j with ⟨_ | _ | _ | _ | _, hj⟩
      · exact (hab hij.symm).elim
      · rfl
      · exact (hcb hij.symm).elim
      · exact (hdb hij.symm).elim
      · omega
    · rcases j with ⟨_ | _ | _ | _ | _, hj⟩
      · exact (hca hij).elim
      · exact (hcb hij).elim
      · rfl
      · exact (hcd hij).elim
      · omega
    · rcases j with ⟨_ | _ | _ | _ | _, hj⟩
      · exact (hda hij).elim
      · exact (hdb hij).elim
      · exact (hcd hij.symm).elim
      · rfl
      · omega
    · omega
  let A₀ := primitiveIntercept a b
  let R₀ := primitiveSlope a b
  let s_dir := max A₀.natDegree R₀.natDegree
  have hs1 : 1 ≤ s_dir := by dsimp [s_dir, A₀, R₀]; rcases hdir with h | h <;> omega
  obtain ⟨P₁, p1A, p1R⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b b hab
    (hdet b hb)
  obtain ⟨P₂, p2A, p2R⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b c hab
    (hdet c hcH)
  obtain ⟨P₃, p3A, p3R⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b d_h hab
    (hdet d_h hdH)
  let P : Fin 4 → F[X] := ![0, P₁, P₂, P₃]
  have hP_fac (i : Fin 4) :
      (h_head i).1 - a.1 = A₀ * P i ∧ (h_head i).2 - a.2 = R₀ * P i := by
    fin_cases i
    · simp [h_head, P]
    · exact ⟨p1A, p1R⟩
    · exact ⟨p2A, p2R⟩
    · exact ⟨p3A, p3R⟩
  have hP_inj : Function.Injective P := by
    intro i j hij
    apply hh_inj
    apply Prod.ext
    · exact sub_left_injective
        ((hP_fac i).1.trans ((congrArg (A₀ * ·) hij).trans (hP_fac j).1.symm))
    · exact sub_left_injective
        ((hP_fac i).2.trans ((congrArg (R₀ * ·) hij).trans (hP_fac j).2.symm))
  have hdeg_P (i : Fin 4) : s_dir + (P i).natDegree + 1 ≤ k := by
    by_cases hz : P i = 0
    · have hs_le : s_dir + 1 ≤ k := by
        have da := lineParameter_degree_lt fam (hH ha)
        have db := lineParameter_degree_lt fam (hH hb)
        have hdA : A₀.natDegree + 1 ≤ k := by
          have heq := referenceIntercept_eq_content_mul_primitive hab
          have hc0 := referenceContent_ne_zero_of_ne hab
          by_cases hA0 : A₀ = 0
          · have : A₀.natDegree = 0 := by simp [hA0]
            omega
          · have hbnd := (natDegree_sub_le b.1 a.1).trans_lt (max_lt db.1 da.1)
            rw [heq, natDegree_mul hc0 hA0] at hbnd
            omega
        have hdR : R₀.natDegree + 1 ≤ k := by
          have heq := referenceSlope_eq_content_mul_primitive hab
          have hc0 := referenceContent_ne_zero_of_ne hab
          by_cases hR0 : R₀ = 0
          · have : R₀.natDegree = 0 := by simp [hR0]
            omega
          · have hbnd := (natDegree_sub_le b.2 a.2).trans_lt (max_lt db.2 da.2)
            rw [heq, natDegree_mul hc0 hR0] at hbnd
            omega
        dsimp [s_dir]; omega
      simp [hz, hs_le]
    · have di := lineParameter_degree_lt fam (hH (hh_mem i))
      have da := lineParameter_degree_lt fam (hH ha)
      rcases le_total R₀.natDegree A₀.natDegree with hle | hle
      · have hsd : s_dir = A₀.natDegree := max_eq_left hle
        have hA0 : A₀ ≠ 0 := fun h0 => by simp [h0] at hsd; omega
        have hbnd := (natDegree_sub_le (h_head i).1 a.1).trans_lt (max_lt di.1 da.1)
        rw [(hP_fac i).1, natDegree_mul hA0 hz] at hbnd
        omega
      · have hsd : s_dir = R₀.natDegree := max_eq_right hle
        have hR0 : R₀ ≠ 0 := fun h0 => by simp [h0] at hsd; omega
        have hbnd := (natDegree_sub_le (h_head i).2 a.2).trans_lt (max_lt di.2 da.2)
        rw [(hP_fac i).2, natDegree_mul hR0 hz] at hbnd
        omega
  have hev (i : Fin 4) (y : F) :
      (h_head i).1.eval y = a.1.eval y + A₀.eval y * (P i).eval y ∧
        (h_head i).2.eval y = a.2.eval y + R₀.eval y * (P i).eval y := by
    have e1 := congrArg (eval y) (hP_fac i).1
    have e2 := congrArg (eval y) (hP_fac i).2
    simp only [eval_sub, eval_mul] at e1 e2
    exact ⟨by linear_combination e1, by linear_combination e2⟩
  let D (i : Fin 4) := jointCore dom (u 0) (u 1) (h_head i).1 (h_head i).2
  have hsep (i j : Fin 4) (y : F) (h1 : (h_head i).1.eval y = (h_head j).1.eval y)
      (h2 : (h_head i).2.eval y = (h_head j).2.eval y) : (P i).eval y = (P j).eval y := by
    rw [(hev i y).1, (hev j y).1] at h1
    rw [(hev i y).2, (hev j y).2] at h2
    have hA : A₀.eval y * ((P i).eval y - (P j).eval y) = 0 := by linear_combination h1
    have hR : R₀.eval y * ((P i).eval y - (P j).eval y) = 0 := by linear_combination h2
    by_contra hne
    have hne' : (P i).eval y - (P j).eval y ≠ 0 := sub_ne_zero.mpr hne
    rcases primitiveDirection_eval_ne_zero hab y with hA0 | hR0
    · exact hA0 ((mul_eq_zero.mp hA).resolve_right hne')
    · exact hR0 ((mul_eq_zero.mp hR).resolve_right hne')
  have hD_iff (i j : Fin 4) (x : I) (hxj : x ∈ D j) :
      x ∈ D i ↔ (P i).eval (dom x) = (P j).eval (dom x) := by
    have hj := (mem_filter.mp hxj).2
    constructor
    · intro hxi
      have hi := (mem_filter.mp hxi).2
      exact hsep i j (dom x) (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)
    · intro hP
      have e1 : (h_head i).1.eval (dom x) = (h_head j).1.eval (dom x) := by
        rw [(hev i _).1, (hev j _).1, hP]
      have e2 : (h_head i).2.eval (dom x) = (h_head j).2.eval (dom x) := by
        rw [(hev i _).2, (hev j _).2, hP]
      exact mem_filter.mpr ⟨mem_univ _, e1.trans hj.1, e2.trans hj.2⟩
  let choice : I → Option (Fin 4) := fun x =>
    if h : ∃ i, x ∈ D i then some (Classical.choose h) else none
  have hchoice_some (x : I) (h : ∃ i, x ∈ D i) : choice x = some (Classical.choose h) :=
    dif_pos h
  have hchoice_none (x : I) (h : ¬ ∃ i, x ∈ D i) : choice x = none := dif_neg h
  have hcore_sub (i : Fin 4) : D i ⊆ occupiedCore dom P choice i := by
    intro x hx
    have hex : ∃ i, x ∈ D i := ⟨i, hx⟩
    have hc := hchoice_some x hex
    have hspec := Classical.choose_spec hex
    refine mem_filter.mpr ⟨mem_univ _, by rw [hc]; rfl, ?_⟩
    unfold background
    rw [hc, Option.getD_some]
    exact (hD_iff i _ x hspec).mp hx
  have src' (z : F) (hz : z ∈ fam.G) := mem_biUnion.mp (hcov hz)
  choose! src srcH srcZ using src'
  have src_idx (z : F) (hz : z ∈ fam.G) : ∃ idx : Fin 4, src z = h_head idx := by
    have hm := srcH z hz
    rw [hH_list] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  let fresh (z : F) := fullAgreement dom (u 0) (u 1) z (fam.q z) \
    jointCore dom (u 0) (u 1) (src z).1 (src z).2
  have hfresh_pos (z : F) (hz : z ∈ fam.G) : 1 ≤ (fresh z).card := by
    have deg := lineParameter_degree_lt fam (hH (srcH z hz))
    have hne := not_subset_jointCore_of_not_pairJointAgreesOn dom (u 0) (u 1) _ _ _
      deg.1 deg.2 (fam.noJoint z hz)
    obtain ⟨x, hA, hout⟩ := not_subset.mp hne
    exact card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hA, hout⟩⟩
  have swap_fresh : ∑ z ∈ fam.G, (fresh z).card =
      ∑ x : I, (fam.G.filter (fun z => x ∈ fresh z)).card := by
    have h (z : F) : (fresh z).card = ∑ x : I, if x ∈ fresh z then 1 else 0 := by simp
    simp_rw [h, card_filter]
    rw [sum_comm]
  let key (L : LineParameter F) (x : I) :=
    (u 0 x - L.1.eval (dom x)) / (L.2.eval (dom x) - u 1 x)
  have key_eq (z : F) (hz : z ∈ fam.G) (x : I) (hfr : x ∈ fresh z) : key (src z) x = z := by
    obtain ⟨hit, hout⟩ := mem_sdiff.mp hfr
    rw [((mem_pointsOn_iff fam (src z) z).mp (srcZ z hz)).2] at hit
    have hh := (mem_filter.mp hit).2
    simp only [eval_add, eval_mul, eval_C] at hh
    have hd_nz : (src z).2.eval (dom x) - u 1 x ≠ 0 := by
      intro he
      have he' := sub_eq_zero.mp he
      apply hout
      rw [he'] at hh
      exact mem_filter.mpr ⟨mem_univ _, add_right_cancel hh, he'⟩
    exact ((eq_div_iff hd_nz).mpr (by linear_combination hh)).symm
  have site (x : I) : (fam.G.filter (fun z => x ∈ fresh z)).card ≤
      (if x ∈ ordinary dom P choice then 1 else 0) +
      (if x ∈ holes choice then (univ.image fun i => (P i).eval (dom x)).card else 0) := by
    by_cases hocc : ∃ i, x ∈ D i
    · have hnh : x ∉ holes choice := by
        intro hh
        have h2 := (mem_filter.mp hh).2
        rw [hchoice_some x hocc] at h2
        exact Option.some_ne_none _ h2
      rw [if_neg hnh, add_zero]
      by_cases hord : x ∈ ordinary dom P choice
      · rw [if_pos hord]
        obtain ⟨i0, hx0⟩ := hocc
        have hsub_c : fam.G.filter (fun z => x ∈ fresh z) ⊆ {primitiveScalarAt a b (dom x)} := by
          intro z hz
          obtain ⟨hzG, hfr⟩ := mem_filter.mp hz
          obtain ⟨hit, hout⟩ := mem_sdiff.mp hfr
          rw [((mem_pointsOn_iff fam (src z) z).mp (srcZ z hzG)).2] at hit
          have h := gamma_eq_primitiveScalarAt_of_pairEquation a b (src z) (h_head i0) hab
            (hdet _ (srcH z hzG)) (hdet _ (hh_mem i0))
            (transverse_of_mem_fullAgreement_mem_targetCore_not_mem_sourceCore
              dom (u 0) (u 1) (src z) (h_head i0) z hit hx0 hout)
            (pairEquation_of_mem_fullAgreement_of_mem_jointCore
              dom (u 0) (u 1) (src z) (h_head i0) z hit hx0)
          exact mem_singleton.mpr h
        exact (card_le_card hsub_c).trans_eq (card_singleton _)
      · rw [if_neg hord]
        have hc := hchoice_some x hocc
        have hspec := Classical.choose_spec hocc
        have hall (i : Fin 4) : x ∈ D i := by
          have hno : ¬ ∃ i, (P i).eval (dom x) ≠ background dom P choice x := by
            intro hex
            exact hord (mem_filter.mpr ⟨mem_univ _, by rw [hc]; rfl, hex⟩)
          push_neg at hno
          have hi := hno i
          unfold background at hi
          rw [hc, Option.getD_some] at hi
          exact (hD_iff i _ x hspec).mpr hi
        have hempty : fam.G.filter (fun z => x ∈ fresh z) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro z hz hfr
          obtain ⟨idx, hidx⟩ := src_idx z hz
          have hout := (mem_sdiff.mp hfr).2
          rw [hidx] at hout
          exact hout (hall idx)
        rw [hempty, card_empty]
    · have hh : x ∈ holes choice := mem_filter.mpr ⟨mem_univ _, hchoice_none x hocc⟩
      have hno : x ∉ ordinary dom P choice := by
        intro ho
        have h1 := (mem_filter.mp ho).2.1
        rw [hchoice_none x hocc] at h1
        simp at h1
      rw [if_neg hno, if_pos hh, zero_add]
      let κ : F → F := fun v => (u 0 x - (a.1.eval (dom x) + A₀.eval (dom x) * v)) /
          ((a.2.eval (dom x) + R₀.eval (dom x) * v) - u 1 x)
      have hsub : fam.G.filter (fun z => x ∈ fresh z) ⊆
          (univ.image fun i => (P i).eval (dom x)).image κ := by
        intro z hz
        obtain ⟨hzG, hfr⟩ := mem_filter.mp hz
        have eqk := key_eq z hzG x hfr
        obtain ⟨idx, hidx⟩ := src_idx z hzG
        refine mem_image.mpr ⟨(P idx).eval (dom x), mem_image_of_mem _ (mem_univ idx), ?_⟩
        rw [← eqk, hidx]
        simp only [key, κ, (hev idx (dom x)).1, (hev idx (dom x)).2]
      exact (card_le_card hsub).trans card_image_le
  have hlow : fam.G.card ≤ ∑ z ∈ fam.G, (fresh z).card := by
    simpa using sum_le_sum (fun z hz => hfresh_pos z hz)
  have hsum := sum_le_sum (s := (univ : Finset I)) (fun x _ => site x)
  rw [sum_add_distrib] at hsum
  have hord_sum : (∑ x : I, if x ∈ ordinary dom P choice then 1 else 0) =
      (ordinary dom P choice).card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  have hhole_sum : (∑ x : I, if x ∈ holes choice then
      (univ.image fun i => (P i).eval (dom x)).card else 0) =
      ∑ x : ↥(holes choice), (univ.image fun i => (P i).eval (dom x.val)).card := by
    rw [sum_ite_mem, univ_inter, ← sum_coe_sort]
  refine ⟨P, choice, rfl, hP_inj, fun i => by have := hdeg_P i; omega,
    fun i => ⟨h_head i, hh_mem i, hcore_sub i⟩, ?_⟩
  unfold capacity
  rw [hord_sum, hhole_sum] at hsum
  rw [swap_fresh] at hlow
  exact hlow.trans hsum

omit [Nonempty I] in
/-- **Hole conservation.** In any allocation of four distinct polynomials of degree at most `k - 2`
whose occupied cores all have at least `T` coordinates,
`3 |holes| + 8 T ≤ 3 n + 6 k - 12`. -/
theorem holes_bound (dom : I ↪ F) (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)) {k T : ℕ}
    (hinj : Function.Injective f) (hdeg : ∀ i, (f i).natDegree + 2 ≤ k)
    (hcore : ∀ i, T ≤ (occupiedCore dom f choice i).card) :
    3 * (holes choice).card + 8 * T + 12 ≤ 3 * Fintype.card I + 6 * k := by
  classical
  let K := occupiedCore dom f choice
  let m : I → ℕ := fun x => (univ.filter fun i : Fin 4 => x ∈ K i).card
  have hk : 2 ≤ k := by have := hdeg 0; omega
  have hm4 (x : I) : m x ≤ 4 := (card_le_univ _).trans_eq (by simp)
  have hm0 (x : I) (hx : x ∈ holes choice) : m x = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro i _ hxi
    have h1 := (mem_filter.mp hxi).2.1
    rw [(mem_filter.mp hx).2] at h1
    simp at h1
  -- pair intersections lie in the roots of the differences
  have hinter (i j : Fin 4) (hij : i ≠ j) : (K i ∩ K j).card + 2 ≤ k := by
    have hsub : K i ∩ K j ⊆ univ.filter fun x => (f i - f j).eval (dom x) = 0 := by
      intro x hx
      obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
      have e1 := (mem_filter.mp hxi).2.2
      have e2 := (mem_filter.mp hxj).2.2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [eval_sub, e1, e2, sub_self]
    have hne : f i - f j ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
    have hr := ArkLib.CS25.card_domain_roots_le dom (f i - f j) hne
    have hd := natDegree_sub_le (f i) (f j)
    have := card_le_card hsub
    have hi := hdeg i
    have hj := hdeg j
    omega
  have hsum_m : (∑ i : Fin 4, (K i).card) = ∑ x : I, m x :=
    ArkLib.Coverage.sum_card_eq_sum_degree K
  have hsum_sq : (∑ i : Fin 4, ∑ j : Fin 4, (K i ∩ K j).card) = ∑ x : I, m x ^ 2 :=
    ArkLib.ProximityGap.Frontier.FSMBCoreAbsorptionLadder.sum_inter_card_eq_sum_degree_sq K
  have hrow (i : Fin 4) : ∑ j : Fin 4, (K i ∩ K j).card + 6 ≤ (K i).card + 3 * k := by
    rw [← add_sum_erase univ (fun j => (K i ∩ K j).card) (mem_univ i), inter_self]
    have hb : ∑ j ∈ univ.erase i, (K i ∩ K j).card ≤ ∑ _j ∈ univ.erase i, (k - 2) :=
      sum_le_sum fun j hj => by have := hinter i j (ne_of_mem_erase hj).symm; omega
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      smul_eq_mul] at hb
    omega
  have hrows : ∑ i : Fin 4, (∑ j : Fin 4, (K i ∩ K j).card + 6) ≤
      ∑ i : Fin 4, ((K i).card + 3 * k) := sum_le_sum fun i _ => hrow i
  rw [sum_add_distrib, sum_add_distrib, hsum_sq, hsum_m] at hrows
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hrows
  -- per-coordinate quadratic inequality `(m-2)(m-3) ≥ 0`, with slack `6` at holes
  have hlocal (x : I) : 5 * m x + 6 * (if x ∈ holes choice then 1 else 0) ≤ m x ^ 2 + 6 := by
    by_cases hx : x ∈ holes choice
    · rw [hm0 x hx, if_pos hx]
      norm_num
    · rw [if_neg hx]
      have h4 := hm4 x
      have key : ∀ v : ℕ, v ≤ 4 → 5 * v + 6 * 0 ≤ v ^ 2 + 6 := by
        intro v hv
        interval_cases v <;> omega
      exact key (m x) h4
  have hlocal_sum : ∑ x : I, (5 * m x + 6 * (if x ∈ holes choice then 1 else 0)) ≤
      ∑ x : I, (m x ^ 2 + 6) := sum_le_sum fun x _ => hlocal x
  have hholes : (∑ x : I, if x ∈ holes choice then 1 else 0) = (holes choice).card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hholes] at hlocal_sum
  simp only [sum_const, card_univ, smul_eq_mul] at hlocal_sum
  have hcs : 4 * T ≤ ∑ i : Fin 4, (K i).card := by
    have := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hcore i)
    simpa using this
  rw [hsum_m] at hcs
  omega

end Generic

/-! ## The first-prime half-rate window -/

/-- The half-rate radius at `268,435,457 + j` errors on length `2^30`. -/
abbrev radius (j : ℕ) : ℝ≥0 := ((268435457 + j : ℕ) : ℝ≥0) / 1073741824

theorem ceiling_step {I : Type} [Fintype I] (hn : Fintype.card I = 1073741824) {j : ℕ}
    (hj : j ≤ 805306367) :
    ⌈(1 - radius j) * (Fintype.card I : ℝ≥0)⌉₊ = 805306367 - j := by
  rw [hn]
  change ⌈(1 - ((268435457 + j : ℕ) : ℝ≥0) / ((1073741824 : ℕ) : ℝ≥0)) *
    ((1073741824 : ℕ) : ℝ≥0)⌉₊ = 805306367 - j
  rw [tsub_mul, one_mul, div_mul_cancel₀ _ (by norm_num), ← Nat.cast_tsub, Nat.ceil_natCast]
  omega

section Window

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [Nonempty I] [DecidableEq I]

/-- **Necessity across `17,605,043` counts.** An over-budget received pair at
`268,435,457 + j` errors (`j ≤ 17,605,042`) yields a four-head allocation with cores of size at
least `805,306,366 - j`. -/
theorem allocation_of_over_budget {p : ℕ} [CharP F p] (hp : 6404 < p) (dom : I ↪ F)
    (hn : Fintype.card I = 1073741824) {j : ℕ} (hj : j ≤ 17605042)
    (u : WordStack F (Fin 2) I)
    (hG : 1073741824 < (badScalars dom 536870912 (radius j) u).card) :
    HasFourHeadAllocation dom 536870912 (805306366 - j) := by
  classical
  let fam := canonicalBadScalarRichPointFamily dom (radius j) u (by decide : 1 ≤ 536870912)
  have ht := ceiling_step hn (j := j) (by omega)
  obtain ⟨H, hH, hH4, hG_eq, hcores, ⟨a, ha, b, hb, hab, hdet, hdir⟩, _⟩ :=
    CarbonMCAP1HalfQuarticInterval.four_collinear_cover_interval hp fam
      (e := 268435457 + j) (t := 805306367 - j) hn (by omega) (by omega) ht hG
  obtain ⟨f, choice, hf0, hinj, hdeg, hcore, hcap⟩ :=
    allocation_of_cover fam H hH hH4 hG_eq.le a b ha hb hab hdet hdir
  refine ⟨f, choice, hf0, hinj, hdeg, fun i => ?_, ?_⟩
  · obtain ⟨L, hL, hsub⟩ := hcore i
    have h1 := (hcores L hL).2
    have h2 := card_le_card hsub
    omega
  · rw [hn]
    exact hG.trans_le hcap

/-- **Sufficiency on the whole half-rate window.** Any four-head allocation with cores of size at
least `805,306,366 - j` realizes more than `2^30` bad scalars at `268,435,457 + j` errors. -/
theorem over_budget_of_allocation (dom : I ↪ F) (hn : Fintype.card I = 1073741824)
    (hF : 16 * 1073741824 ^ 2 < Fintype.card F) {j : ℕ} (hj : j ≤ 268435454)
    (hall : HasFourHeadAllocation dom 536870912 (805306366 - j)) :
    ∃ u : WordStack F (Fin 2) I, 1073741824 < (badScalars dom 536870912 (radius j) u).card := by
  classical
  obtain ⟨f, choice, _, _, hdeg, hcore, hcap⟩ := hall
  have hcap_le := capacity_le dom f choice
  rw [hn] at hcap_le hcap
  have ht := ceiling_step hn (j := j) (by omega)
  obtain ⟨u, G, hGcard, hG⟩ := FourHeadPartitionAllocation.realize dom f choice 536870912
    (radius j)
    (fun i => (degree_le_natDegree (p := f i)).trans_lt
      (WithBot.coe_lt_coe.mpr (show (f i).natDegree < 536870912 by have := hdeg i; omega)))
    (fun i => (degree_le_natDegree (p := Polynomial.X * f i)).trans_lt
      (WithBot.coe_lt_coe.mpr ((natDegree_mul_le (p := Polynomial.X) (q := f i)).trans_lt
        (by rw [natDegree_X]; have := hdeg i; omega))))
    (fun i => by have := hcore i; omega)
    (fun i => by
      have hc := hcore i
      have hle : (1 - radius j) * (Fintype.card I : ℝ≥0) ≤
          ((⌈(1 - radius j) * (Fintype.card I : ℝ≥0)⌉₊ : ℕ) : ℝ≥0) := Nat.le_ceil _
      rw [ht] at hle
      exact hle.trans (by exact_mod_cast (by omega :
        805306367 - j ≤ (occupiedCore dom f choice i).card + 1)))
    (by omega)
    (by
      have h1 : capacity dom f choice * capacity dom f choice ≤
          (4 * 1073741824) * (4 * 1073741824) := Nat.mul_le_mul hcap_le hcap_le
      omega)
  refine ⟨u, ?_⟩
  have hsub : G ⊆ badScalars dom 536870912 (radius j) u :=
    fun z hz => (mem_badScalars_iff ..).mpr (hG z hz)
  have := card_le_card hsub
  omega

/-- **Exact allocation criterion across `17,605,043` counts.** For `0 ≤ j ≤ 17,605,042`, on every
injective length-`2^30` domain in characteristic above `6,404` with more than `16 n^2` field
elements, the rate-`1/2` code at every positive interleaving width exceeds `n / |F|` at
`268,435,457 + j` errors iff a four-head allocation with cores `≥ 805,306,366 - j` exists. -/
theorem over_budget_iff_allocation {p : ℕ} [CharP F p] (hp : 6404 < p) (dom : I ↪ F)
    (hn : Fintype.card I = 1073741824) (hF : 16 * 1073741824 ^ 2 < Fintype.card F)
    {j : ℕ} (hj : j ≤ 17605042) (width : ℕ) [NeZero width] :
    ((1073741824 : ℝ≥0∞) / Fintype.card F <
      epsMCA (F := F) ((ReedSolomon.code dom 536870912 : Set (I → F)) ^⋈ (Fin width))
        (radius j)) ↔
      HasFourHeadAllocation dom 536870912 (805306366 - j) := by
  classical
  rw [epsMCA_interleaved_eq]
  constructor
  · intro hm
    by_contra no
    apply hm.not_ge
    apply epsMCA_le_of_badCount_le _ _ 1073741824
    intro u
    change (badScalars dom 536870912 (radius j) u).card ≤ 1073741824
    by_contra! hgt
    exact no (allocation_of_over_budget hp dom hn hj u hgt)
  · intro hall
    obtain ⟨u, hu⟩ := over_budget_of_allocation dom hn hF (by omega) hall
    have hmass := MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
      (ReedSolomon.code dom 536870912 : Set (I → F)) (radius j) u
      (badScalars dom 536870912 (radius j) u) (fun z hz => (mem_badScalars_iff ..).mp hz)
    apply lt_of_lt_of_le _ hmass
    apply (ENNReal.div_lt_div_iff_left _ _).2 (by exact_mod_cast hu)
    · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F).ne'
    · exact ENNReal.natCast_ne_top _

end Window

/-! ## Specialization to the first designated prime `P1 = 2^30 (2^128 + 192) + 1` -/

section FirstPrime

open ArkLib.ProximityGap.KKH26 (evalCode)
open _root_.ProximityGap.FourHeadWitness (firstDomain)
open PrizeShapeRateHalfBracket
  (predecessorRadius epsStar_coe_eq_natCast_inv
    latticeBoundary_le_mcaDeltaStar_of_predecessor_good natCast_div_le_inv_of_mul_le)

private abbrev P := PrizeShapePrimeP30.P
private abbrev g := PrizeShapePrimeP30.g
local instance : Fact P.Prime := ⟨PrizeShapePrimeP30.prime_P⟩

/-- On the literal first-prime half-rate code at every positive interleaving width and every
`0 ≤ j ≤ 17,605,042`, the operational threshold satisfies `(268,435,458 + j)/2^30 ≤ δ*` iff no
four-head allocation with cores of size at least `805,306,366 - j` exists on the canonical
domain. -/
theorem firstPrime_mcaDeltaStar_ge_iff {j : ℕ} (hj : j ≤ 17605042) (width : ℕ) [NeZero width] :
    (((268435458 + j : ℕ) : ℝ≥0) / 1073741824 ≤
      mcaDeltaStar (F := ZMod P) ((RateHalfApolarThreshold.code g) ^⋈ (Fin width))
        (epsStar : ℝ≥0∞)) ↔
      ¬ HasFourHeadAllocation firstDomain 536870912 (805306366 - j) := by
  have hc : RateHalfApolarThreshold.code g =
      (ReedSolomon.code firstDomain 536870912 : Set (Fin (2^30) → ZMod P)) :=
    KKH26RegimeSplit.evalCode_eq_reedSolomon g PrizeShapePrimeP30.orderOf_g
      (KKH26RegimeSplit.ne_zero_of_orderOf_eq PrizeShapePrimeP30.orderOf_g) (2^29-1)
  have hfield : 16 * 1073741824 ^ 2 < Fintype.card (ZMod P) := by
    rw [ZMod.card]; decide
  have hn : Fintype.card (Fin (2^30)) = 1073741824 := by simp
  rw [hc, mcaDeltaStar_interleaved_eq]
  constructor
  · intro hge hall
    obtain ⟨u, hu⟩ := over_budget_of_allocation firstDomain hn hfield (by omega) hall
    have hmass := MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
      (ReedSolomon.code firstDomain 536870912 : Set (Fin (2^30) → ZMod P)) (radius j) u
      (badScalars firstDomain 536870912 (radius j) u)
      (fun z hz => (mem_badScalars_iff ..).mp hz)
    have hbad : (epsStar : ℝ≥0∞) <
        epsMCA (F := ZMod P) (ReedSolomon.code firstDomain 536870912 : Set (Fin (2^30) → ZMod P))
          (radius j) := by
      apply lt_of_lt_of_le _ hmass
      rw [ZMod.card, epsStar_coe_eq_natCast_inv]
      exact SeventeenThirtyTwoDeltaStarFloor.inv_natCast_lt_natCast_div
        (by decide) PrizeShapePrimeP30.prime_P.pos
        ((by decide : P < 2 ^ 128 * 1073741825).trans_le (Nat.mul_le_mul_left _ hu))
    have hle := mcaDeltaStar_le_of_bad _ _ hbad
    have hlt : radius j < (((268435458 + j : ℕ) : ℝ≥0) / 1073741824) :=
      (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ≥0) < 1073741824)).mpr
        (by exact_mod_cast (by omega : 268435457 + j < 268435458 + j))
    exact (hle.trans_lt hlt).not_ge hge
  · intro hno
    have hiff := over_budget_iff_allocation (p := P) (by decide : 6404 < P)
      firstDomain hn hfield hj 1
    rw [epsMCA_interleaved_eq] at hiff
    have hle_n : epsMCA (F := ZMod P)
        (ReedSolomon.code firstDomain 536870912 : Set (Fin (2^30) → ZMod P))
        (radius j) ≤ (1073741824 : ℝ≥0∞) / Fintype.card (ZMod P) :=
      not_lt.mp (mt hiff.mp hno)
    rw [ZMod.card] at hle_n
    have hprev : epsMCA (F := ZMod P)
        (ReedSolomon.code firstDomain 536870912 : Set (Fin (2^30) → ZMod P))
        (predecessorRadius (2^30) (268435458 + j)) ≤ (epsStar : ℝ≥0∞) := by
      have hpred : predecessorRadius (2^30) (268435458 + j) = radius j := by
        unfold predecessorRadius radius
        rw [show 268435458 + j - 1 = 268435457 + j by omega]
        norm_num
      rw [hpred, epsStar_coe_eq_natCast_inv]
      exact hle_n.trans (natCast_div_le_inv_of_mul_le (Q := 2 ^ 128) (by decide)
        PrizeShapePrimeP30.prime_P.pos (by decide : 1073741824 * 2 ^ 128 ≤ P))
    have hlow := latticeBoundary_le_mcaDeltaStar_of_predecessor_good (n := 2^30)
      (a := 268435458 + j) (by omega) (by omega)
      (ReedSolomon.code firstDomain 536870912 : Set (Fin (2^30) → ZMod P)) (epsStar : ℝ≥0∞)
      hprev
    have hN : ((2^30 : ℕ) : ℝ≥0) = 1073741824 := by norm_num
    rwa [hN] at hlow

end FirstPrime

#print axioms allocation_of_cover
#print axioms holes_bound
#print axioms capacity_le_holes
#print axioms allocation_of_over_budget
#print axioms over_budget_of_allocation
#print axioms over_budget_iff_allocation
#print axioms firstPrime_mcaDeltaStar_ge_iff

end ArkLib.ProximityGap.Frontier.P1HalfFourHeadAllocationIff
