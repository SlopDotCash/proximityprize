/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.UniformTwoHeadThreshold

/-! # The saturated quarter-rate two-head step at every length `n ≡ 1 (mod 3)`

At rate `1/4` write `n = 4k`, and suppose `n ≡ 1 (mod 3)` (for `n = 2^ν` this means `ν` even).
Put `m = (n - 1)/3` and `J = 3k - m = n - k - ⌊(n-1)/3⌋`, the last first-failure count of
`UniformTwoHeadThreshold`. At the saturated count `e = J` the agreement threshold is
`t = k + m` and the interpolation margin is `3t - 3(k - 1) - n = 2`, below the margin three of
`DoubleQuadraticThreshold`.

This file lifts `QuarterRateTwoRichFloor.saturated_exact_cap` (the case `k = 2^28`) to every
such length, re-proving each numeric step symbolically: the value-degree-two interpolant of
scalar degree `k + 2` has coefficient surplus exactly two (`simple_capacity`), and the remaining
checks are linear in `k` and `m` with `3m + 1 = 4k`. In characteristic above `2k + 4m` the
worst-pair numerator at `e = J` is exactly `2(J + 1)`. So the budgets `2J + 2` and `2J + 3` also
have first failure `J + 1`, and the quarter-rate window extends to every budget
`0 ≤ B ≤ 2J + 3`. At `n = 2^30` that is `894784857`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.UniformQuarterSaturatedStep

open Finset Polynomial Code SecondPrimeQuarticInterpolation
open HalfPredecessorBadEventRichPointBridge HalfPredecessorSecantLines HalfPredecessorLineCoreGeometry
open HalfPredecessorRateEighthFullWiring HalfPredecessorRateQuarterComplementaryCores
open _root_.ProximityGap _root_.ProximityGap.SecondPrimeLinearFactor
open _root_.ProximityGap.MCAThresholdLedger
open scoped NNReal ENNReal

/-! ## Symbolic interpolation capacities -/

private theorem card_monomials_eq_sum (s v d t : ℕ) :
    Fintype.card (Monomials s v d t) = ∑ j ∈ Finset.range (v + 1), (s + 1 - j) * (t - j * d) := by
  simp only [Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => (s + 1 - j) * (t - j * d))]

/-- The value-degree-two interpolant at the saturated count has coefficient surplus exactly two. -/
private theorem simple_capacity {k m : ℕ} (hk : 2 ≤ k) (hm : 3 * m + 1 = 4 * k) :
    4 * k * (k + 2 + 1) < Fintype.card (Monomials (k + 2) 2 (k - 1) (k + m)) := by
  rw [card_monomials_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  obtain ⟨r, hr⟩ : ∃ r, m + 2 = k + r := ⟨m + 2 - k, by omega⟩
  have e0 : k + 2 + 1 - 0 = k + 3 := by omega
  have e1 : k + 2 + 1 - 1 = k + 2 := by omega
  have e2 : k + 2 + 1 - 2 = k + 1 := by omega
  have f0 : k + m - 0 * (k - 1) = k + m := by omega
  have f1 : k + m - 1 * (k - 1) = m + 1 := by omega
  have f2 : k + m - 2 * (k - 1) = r := by omega
  rw [e0, e1, e2, f0, f1, f2]
  have p1 : k * (3 * m + 1) = k * (4 * k) := by rw [hm]
  have p2 : (k + 1) * (m + 2) = (k + 1) * (k + r) := by rw [hr]
  nlinarith [p1, p2, hm]

/-- The doubled interpolant of value degree three and scalar degree sixteen. -/
private theorem double_capacity {k m : ℕ} (hk : 2 ≤ k) (hm : 3 * m + 1 = 4 * k) :
    4 * k * (2 * (16 + 1) + 16) < Fintype.card (Monomials 16 3 (k - 1) (2 * (k + m))) := by
  rw [card_monomials_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

private theorem value_bound {K : Type} [Field K] {h v d t : ℕ} (c : Monomials h v d t → K) :
    (surface c).natDegree ≤ v := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i a
  simp only [coeff_zero]
  by_contra h
  exact hj.not_ge (surface_support c h).1

/-- Packing below a joint core: `L ≥ 1` copies of the missing sites. -/
private theorem packing_floor {L t c q : ℕ} (hL : 1 ≤ L) (hq : q + c ≤ t) :
    L * q + (t - q) ≤ L * (t - c) + c := by
  obtain ⟨r, hr⟩ : ∃ r, t - c = q + r := ⟨t - c - q, by omega⟩
  rw [hr, Nat.mul_add]
  have : r ≤ L * r := Nat.le_mul_of_pos_left r hL
  omega

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field F] [Fintype F] [DecidableEq F]
variable {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}

/-! ## Two heavy secants -/

/-- An overfull family at a count with agreement threshold at least `k + m` forces two distinct
secants above the requested populations. Uniform version of
`QuarterRateDoubleInterpolation.asymmetric_heavy_pair`. -/
theorem uniform_asymmetric_heavy_pair {k m : ℕ} (fam : BadScalarRichPointFamily dom k δ u)
    {n e t L M : ℕ} (hn : Fintype.card I = n) (hn4 : n = 4 * k) (hm : 3 * m + 1 = n)
    (hk : 2 ≤ k) (hsum : e + t = n) (hmin : k + m ≤ t)
    (ht : ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ = t)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ 2 * k + 4 * m → (i : F) ≠ 0)
    (hL : 511 ≤ L) (hLM : L ≤ M) (hcubic : 3 * k + 48 < fam.G.card)
    (hmax : 16 + 3 * M < fam.G.card)
    (hbig : 16 + (e + 1) + 2 * L < fam.G.card) :
    ∃ a ∈ lineParameters fam, ∃ b ∈ lineParameters fam,
      a ≠ b ∧ M < (pointsOn fam a).card ∧ L < (pointsOn fam b).card := by
  classical
  have hm' : 3 * m + 1 = 4 * k := hm.trans hn4
  have extract : SecantExtraction fam 512 := by
    intro S hS hSc U
    apply extraction_of_geometry (m := 478) (t := k + m) fam (by omega) (by decide)
      _ S hS hSc U hn (hmin.trans ht.ge)
    intro c a b l v hc hinc hcover ha hb hl
    omega
  obtain ⟨c₁, hc₁, _, hw₁⟩ := exists_curve (s := k + 2) (v := 2) (d := k - 1) dom (u 0) (u 1)
    (by omega : 0 < k + m) (by rw [hn, hn4]; exact simple_capacity hk hm')
  obtain ⟨c₂, hc₂, hw₂⟩ := exists_curve_double (s := 16) (v := 3) (d := k - 1) dom (u 0) (u 1)
    (by omega : 0 < k + m) (by decide) (by rw [hn, hn4]; exact double_capacity hk hm')
  let Q := surface c₂
  let R := surface c₁
  have hQ : Q ≠ 0 := surface_ne_zero hc₂
  have hR : R ≠ 0 := surface_ne_zero hc₁
  have shape {j i a : ℕ} (hz : ((Q.coeff j).coeff i).coeff a ≠ 0) :
      j ≤ 3 ∧ i + j ≤ 16 ∧ a + j * (k - 1) < 2 * (k + m) := surface_support c₂ hz
  have scalar (j : ℕ) : (Q.coeff j).natDegree ≤ 16 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    ext a
    simp only [coeff_zero]
    by_contra h
    have := (shape h).2.1
    omega
  let φ := RingHom.id F
  let w (z : F) := (fam.q z).map φ
  let pop (f : F[X][X][X]) := fam.G.filter fun z => f.eval₂ (evalRingHom (C (φ z))) (w z) = 0
  have peq (f : F[X][X][X])
      (D : DecidablePred fun z => f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) :
      @Finset.filter F _ D fam.G = pop f := by ext z; simp only [pop, w, mem_filter]
  have roots (z : F) (hz : z ∈ fam.G) : Q.eval₂ (evalRingHom (C (φ z))) (w z) = 0 ∧
      R.eval₂ (evalRingHom (C (φ z))) (w z) = 0 := by
    have degree : (fam.q z).natDegree ≤ k - 1 := by have := fam.degree_lt z hz; omega
    have card := hmin.trans (ht ▸ fam.threshold_le z hz)
    have fits (i : I) (hi : i ∈ fullAgreement dom (u 0) (u 1) z (fam.q z)) := (mem_filter.mp hi).2
    simpa only [Q, R, w, φ, RingHom.id_apply, Polynomial.map_id, surface_eval] using
      And.intro (hw₂ z _ degree _ card fits) (hw₁ z _ degree _ card fits)
  obtain ⟨P, E, hP, prim, hPQ, hval, _, hE, after⟩ :=
    SecondPrimePrimitiveSurface.primitive_surface φ hQ fam.G w 16 scalar
      (fun z hz => (roots z hz).1)
  obtain ⟨U, factors, hs, hnum, hits⟩ := SecondPrimePrimitiveSurface.factor_cover P hP prim
  let V := U.toFinset
  have hV : V.card ≤ 3 :=
    U.toFinset_card_le.trans (hnum.trans (hval.le.trans (value_bound c₂)))
  have cover : fam.G ⊆ E ∪ V.biUnion pop := by
    intro z hz
    by_cases ze : z ∈ E
    · exact mem_union_left _ ze
    · obtain ⟨f, hf, hr⟩ := hits _ _ (after z hz ze)
      exact mem_union_right _
        (mem_biUnion.mpr ⟨f, Multiset.mem_toFinset.mpr hf, mem_filter.mpr ⟨hz, hr⟩⟩)
  have info (f) (hf : f ∈ V) := factors f (Multiset.mem_toFinset.mp hf)
  have tot (f) (hf : f ∈ V) :=
    SecondPrimeSectionResultant.factor_triangle hQ ((info f hf).2.2.trans hPQ)
      (fun _ _ _ h => (shape h).2.1)
  have hsumD : ∑ f ∈ V, f.natDegree ≤ 3 := by
    obtain ⟨T, hT⟩ := exists_add_of_le (Multiset.dedup_le U)
    change (U.toFinset.val.map Polynomial.natDegree).sum ≤ 3
    rw [Multiset.toFinset_val]
    rw [hT, Multiset.map_add, Multiset.sum_add] at hs
    have hv := hval.le.trans (value_bound c₂)
    omega
  have no_cubic (f) (hf : f ∈ V) : f.natDegree ≤ 2 := by
    by_contra! more
    have hy : f.natDegree = 3 := by
      have := (natDegree_le_of_dvd ((info f hf).2.2.trans hPQ) hQ).trans (value_bound c₂)
      omega
    have only : V = {f} := by
      have sum := sum_erase_add (s := V) Polynomial.natDegree hf
      have hs₁ : (V.erase f).card ≤ ∑ a ∈ V.erase f, a.natDegree := by
        simpa using (sum_le_sum (s := V.erase f) fun a ha =>
          (show 1 ≤ a.natDegree from (info a (mem_of_mem_erase ha)).2.1))
      have hz : V.erase f = ∅ := card_eq_zero.mp (by omega)
      simpa [hz] using (insert_erase hf).symm
    have hle := SecondPrimeSectionResultant.cubic_section_cap φ f R (info f hf).1 hy hR
      (value_bound c₁) (m := 16) (s := k + 2) (by decide) (tot f hf)
      (SecondPrimeSectionResultant.factor_triangle hR dvd_rfl
        (fun _ _ _ h => (surface_support c₁ h).2.1))
      (pop f) w (fun z hz => ⟨(mem_filter.mp hz).2, (roots z (mem_filter.mp hz).1).2⟩)
    have hcov := card_le_card cover
    rw [only, singleton_biUnion] at hcov
    have := hcov.trans (card_union_le ..)
    omega
  let large := V.filter fun f => L < (pop f).card
  have head (f : large) : ∃ a ∈ lineParameters fam, pop f ⊆ pointsOn fam a := by
    obtain ⟨hf, hpop⟩ := mem_filter.mp f.property
    have hd := no_cubic f hf
    have fi := info f hf
    have hv := factor_totalDegree_le hQ (fi.2.2.trans hPQ)
      (fun _ _ _ h => by have := (shape h).2.1; omega)
    have linear : f.val.natDegree = 1 := by
      by_contra non
      have hh := SecondPrimeQuadraticFactor.quadratic_population_weighted (m := 511)
        (w := 2 * (k + m) - 1) (d := k - 1)
        fam φ Q f hQ (fi.2.2.trans hPQ) fi.1 (by omega) (fun j i a h => by
          have := shape h
          exact ⟨by omega, by omega⟩) (by omega) (by omega)
        (fun i hi hi' => hchar i hi (by omega)) extract
      rw [peq f] at hh
      omega
    obtain ⟨a, ha, hs⟩ := linear_factor_is_head_of_extraction (m := 511) fam φ f fi.1 linear hv
      extract (by rw [peq f]; omega)
    rw [peq f] at hs
    exact ⟨a, ha, hs⟩
  choose line valid contains using head
  have occ (i : large) : L < (pointsOn fam (line i)).card :=
    (mem_filter.mp i.property).2.trans_le (card_le_card (contains i))
  have some_heavy : ∃ i : large, M < (pointsOn fam (line i)).card := by
    by_contra! cut
    have pop_le (f) (hf : f ∈ V) : (pop f).card ≤ M := by
      by_cases h : f ∈ large
      · exact (card_le_card (contains ⟨f, h⟩)).trans (cut ⟨f, h⟩)
      · exact (not_lt.mp (fun hb => h (mem_filter.mpr ⟨hf, hb⟩))).trans hLM
    have bound : (V.biUnion pop).card ≤ V.card * M :=
      card_biUnion_le.trans ((sum_le_sum pop_le).trans_eq (by simp))
    have count := (card_le_card cover).trans (card_union_le ..)
    have cap := Nat.mul_le_mul_right M hV
    omega
  obtain ⟨i, first⟩ := some_heavy
  let a := line i
  by_contra! bad
  let small := V \ large
  have small_factor (f) (hf : f ∈ small) : (pop f).card ≤ L := by
    exact not_lt.mp (fun h => (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨(mem_sdiff.mp hf).1, h⟩))
  have hsmall : (small.biUnion pop).card ≤ small.card * L :=
    card_biUnion_le.trans ((sum_le_sum small_factor).trans_eq (by simp))
  have eq (j : large) : line j = a := by
    by_contra ne
    exact (bad _ (valid i) _ (valid j) (Ne.symm ne) first).not_gt (occ j)
  have hsub : fam.G ⊆ E ∪ ((pointsOn fam a) ∪ small.biUnion pop) := by
    intro z hz
    rcases mem_union.mp (cover hz) with he | hh
    · exact mem_union_left _ he
    obtain ⟨g, hg, hz⟩ := mem_biUnion.mp hh
    by_cases hl : g ∈ large
    · exact mem_union_right _ (mem_union_left _ (eq ⟨g, hl⟩ ▸ contains ⟨g, hl⟩ hz))
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨g, mem_sdiff.mpr ⟨hg, hl⟩, hz⟩))
  have ac := TwoLargeCoreCount.line_occupancy_le fam (hn.trans hsum.symm) ht (valid i)
  have sc := card_sdiff_of_subset (show large ⊆ V from filter_subset ..)
  have pc : 1 ≤ large.card := card_pos.mpr ⟨i.val, i.property⟩
  have sm : small.card ≤ 2 := by dsimp [small]; omega
  have budget := Nat.mul_le_mul_right L sm
  have hcount := (card_le_card hsub).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  change (pointsOn fam a).card ≤ e + 1 at ac
  omega

/-! ## Two heavy secants are impossible at the saturated count -/

/-- At the saturated count two secants of populations above `J/2 + 1` and `J/3 + 1` admit no
scalar beyond `2(J+1)`. Uniform version of `QuarterRateFreshPairExtension.impossible_asymmetric`;
it uses the margin `3(k+m) - 3(k-1) - n = 2`. -/
theorem uniform_impossible_asymmetric {k m : ℕ} (fam : BadScalarRichPointFamily dom k δ u) {n : ℕ}
    (hn : Fintype.card I = n) (hn4 : n = 4 * k) (hm : 3 * m + 1 = n) (hk : 16 ≤ k)
    (ht : ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ = k + m)
    (large : 2 * (3 * k - m + 1) < fam.G.card)
    {a b : LineParameter F} (ha : a ∈ lineParameters fam) (hb : b ∈ lineParameters fam)
    (hab : a ≠ b) (h₁ : (3 * k - m) / 2 + 1 < (pointsOn fam a).card)
    (h₂ : (3 * k - m) / 3 + 1 < (pointsOn fam b).card) : False := by
  classical
  let D := fun x : LineParameter F => jointCore dom (u 0) (u 1) x.1 x.2
  have size (x : LineParameter F) (hx : x ∈ lineParameters fam) {L : ℕ}
      (h : L ≤ (pointsOn fam x).card) : L * (k + m - (D x).card) + (D x).card ≤ n := by
    have hs := pointsOn_card_mul_max_add_core_le fam hx
    rw [ht, hn] at hs
    exact (Nat.add_le_add_right (Nat.mul_le_mul h (Nat.le_max_right ..)) _).trans hs
  have sz₁ := size a ha (L := (3 * k - m) / 2 + 1 + 1) h₁
  have sz₂ := size b hb (L := (3 * k - m) / 3 + 1 + 1) h₂
  have hA : k + m - 1 ≤ (D a).card := by
    by_contra! hlt
    have := packing_floor (L := (3 * k - m) / 2 + 1 + 1) (t := k + m) (c := (D a).card) (q := 2)
      (by omega) (by omega)
    omega
  have hB : k + m - 2 ≤ (D b).card := by
    by_contra! hlt
    have := packing_floor (L := (3 * k - m) / 3 + 1 + 1) (t := k + m) (c := (D b).card) (q := 3)
      (by omega) (by omega)
    omega
  have hsplit : Fintype.card I = (3 * k - m) + (k + m) := by omega
  have cap (x : LineParameter F) (hx : x ∈ lineParameters fam) :
      (pointsOn fam x).card ≤ 3 * k - m + 1 :=
    TwoLargeCoreCount.line_occupancy_le fam (e := 3 * k - m) hsplit ht hx
  have hole : k + m ≤ (univ \ (D a ∪ D b)).card + 2 * (k - 1) := by
    by_contra! below
    have below' : (univ \ (D a ∪ D b)).card + 2 * (k - 1) < k + m - 1 + 1 := by omega
    have cc := G_subset_two_lines_of_small_core_complement fam (by omega : 1 ≤ k)
      (h := k + m - 1) (by rw [ht]; omega) a b ha hb below'
    have hg := (card_le_card cc).trans (card_union_le ..)
    have one := cap a ha
    have two := cap b hb
    omega
  have hi : (D a ∩ D b).card ≤ k - 1 :=
    jointCore_inter_card_le_degree_pred fam (by omega) ha hb hab
  have un := card_union_add_card_inter (D a) (D b)
  have nU := (card_le_univ (D a ∪ D b)).trans_eq hn
  rw [card_sdiff_of_subset (subset_univ _), card_univ, hn] at hole
  by_cases near : k + m - 1 ≤ (D b).card
  · have common : k - 1 ≤ (D a ∩ D b).card := by omega
    have hl := QuarterRateSaturatedCores.points_on_saturated fam ha hb hab common
    change (pointsOn fam a).card ≤ (univ \ (D a ∪ D b)).card + 1 at hl
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn] at hl
    omega
  · have common : k - 1 ≤ (D b ∩ D a).card + 1 := by rw [inter_comm]; omega
    have hb₂ : (D b).card + 2 ≤ k + m := by omega
    have hl := QuarterRateFreshPairExtension.points_on_one_short fam hb ha hab.symm ht.ge hb₂ common
    change (pointsOn fam b).card ≤ (univ \ (D b ∪ D a)).card + 1 at hl
    rw [union_comm, card_sdiff_of_subset (subset_univ _), card_univ, hn] at hl
    omega

/-! ## The saturated cap, its exact probability, and the two extra budgets -/

/-- **The saturated cap.** At the saturated count `e = J = 3k - m` (agreement threshold
`k + m`), every received pair has at most `2(J + 1)` bad scalars, in characteristic above
`2k + 4m`. At `k = 2^28` this is `QuarterRateTwoRichFloor.saturated_exact_cap`. -/
theorem uniform_saturated_cap {k m : ℕ} (fam : BadScalarRichPointFamily dom k δ u) {n : ℕ}
    (hn : Fintype.card I = n) (hn4 : n = 4 * k) (hm : 3 * m + 1 = n) (hk : 4096 ≤ k)
    (ht : ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ = k + m)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ 2 * k + 4 * m → (i : F) ≠ 0) :
    fam.G.card ≤ 2 * (3 * k - m + 1) := by
  by_contra! large
  obtain ⟨a, ha, b, hb, hab, h₁, h₂⟩ := uniform_asymmetric_heavy_pair fam (e := 3 * k - m)
    (t := k + m) (L := (3 * k - m) / 3 + 1) (M := (3 * k - m) / 2 + 1) hn hn4 hm (by omega)
    (by omega) le_rfl ht hchar (by omega) (by omega) (by omega) (by omega) (by omega)
  exact uniform_impossible_asymmetric fam hn hn4 hm (by omega) ht large ha hb hab h₁ h₂

/-- **The exact saturated probability**: `epsMCA (J/n) = 2(J+1)/|F|` on every injective domain. -/
theorem uniform_saturated_mass (D : I ↪ F) {n k m : ℕ} (hn : Fintype.card I = n)
    (hn4 : n = 4 * k) (hm : 3 * m + 1 = n) (hk : 4096 ≤ k)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ 2 * k + 4 * m → (i : F) ≠ 0) :
    epsMCA (F := F) (ReedSolomon.code D k : Set (I → F))
        (((3 * k - m : ℕ) : ℝ≥0) / Fintype.card I) =
      ((2 * (3 * k - m + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  apply le_antisymm
  · apply epsMCA_le_of_badCount_le
    intro u
    let δ : ℝ≥0 := ((3 * k - m : ℕ) : ℝ≥0) / Fintype.card I
    let fam := canonicalBadScalarRichPointFamily D δ u (by omega : 1 ≤ k)
    have hc : (Fintype.card I : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have ht : ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ = k + m := by
      dsimp only [δ]
      rw [tsub_mul, one_mul, div_mul_cancel₀ _ hc, ← Nat.cast_tsub, Nat.ceil_natCast, hn]
      omega
    exact uniform_saturated_cap fam hn hn4 hm hk ht hchar
  · exact TwoHeadLinearBudget.errors D (by omega) (by omega) (by omega)

/-- **The two saturated budgets.** For `2(J+1) ≤ B = ⌊|F|/Q⌋ ≤ 2(J+1) + 1` the first failing
count is `J + 1` at every positive interleaving width. -/
theorem uniform_saturated_classification (D : I ↪ F) {n k m B Q : ℕ} (hn : Fintype.card I = n)
    (hn4 : n = 4 * k) (hm : 3 * m + 1 = n) (hk : 4096 ≤ k) (hQ : 2 ≤ Q)
    (hB : Fintype.card F / Q = B) (hBl : 2 * (3 * k - m + 1) ≤ B)
    (hBu : B ≤ 2 * (3 * k - m + 1) + 1)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ 2 * k + 4 * m → (i : F) ≠ 0) (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width)
    let r : ℝ≥0 := ((3 * k - m + 1 : ℕ) : ℝ≥0) / Fintype.card I
    mcaDeltaStar (F := F) C (1 / (Q : ℝ≥0∞)) = r ∧
      ∀ δ : ℝ≥0, epsMCA (F := F) C δ ≤ 1 / (Q : ℝ≥0∞) ↔ δ < r := by
  classical
  let C := (ReedSolomon.code D k : Set (I → F))
  have ratio (l : ℕ) : ((l : ℝ≥0∞) / Fintype.card F ≤ 1 / (Q : ℝ≥0∞)) ↔ l ≤ B := by
    rw [← hB]
    exact BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by omega)
  have bad : 1 / (Q : ℝ≥0∞) <
      epsMCA (F := F) C (((3 * k - m + 1 : ℕ) : ℝ≥0) / Fintype.card I) := by
    have cut := TwoHeadLinearBudget.errors D (k := k) (e := 3 * k - m + 1) (by omega) (by omega)
      (by omega)
    apply lt_of_lt_of_le _ cut
    exact lt_of_not_ge (fun h => (by omega : ¬ 2 * (3 * k - m + 1 + 1) ≤ B) ((ratio _).1 h))
  have good : epsMCA (F := F) C (((3 * k - m + 1 - 1 : ℕ) : ℝ≥0) / Fintype.card I) ≤
      1 / (Q : ℝ≥0∞) := by
    have h := uniform_saturated_mass D hn hn4 hm hk hchar
    rw [show 3 * k - m + 1 - 1 = 3 * k - m by omega]
    exact h.le.trans ((ratio _).2 hBl)
  have radius : mcaDeltaStar (F := F) C (1 / (Q : ℝ≥0∞)) =
      ((3 * k - m + 1 : ℕ) : ℝ≥0) / Fintype.card I := by
    let eqv := Fintype.equivFin I
    let domain := eqv.symm.toEmbedding.trans D
    have hre := MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv.symm domain D
      (fun _ => rfl) k
    dsimp only [C]
    rw [MCAReindexThresholdEquiv.mcaDeltaStar_reindex_reedSolomon_eq eqv.symm domain D
      (fun _ => rfl)]
    apply MCAAdjacentFloorExactPin.mcaDeltaStar_eq_latticeRadius_of_predecessor_good_of_bad
      (a := 3 * k - m + 1) (by omega) (by omega)
    · rw [← hre]; exact good
    · rw [← hre]; exact bad
  dsimp only
  rw [mcaDeltaStar_interleaved_eq]
  refine ⟨radius, ?_⟩
  intro δ
  rw [epsMCA_interleaved_eq]
  constructor
  · intro safe
    by_contra! above
    exact bad.not_ge ((epsMCA_mono C above).trans safe)
  · intro below
    by_contra! unsafeAt
    have h := mcaDeltaStar_le_of_bad C (1 / (Q : ℝ≥0∞)) unsafeAt
    rw [radius] at h
    exact below.not_ge h

/-! ## The extended quarter-rate window -/

/-- **The full quarter-rate window at lengths `n ≡ 1 (mod 3)`.** For `32 ∣ n`, `n ≥ 2^16`,
`n ≡ 1 (mod 3)`, `k = n/4`, characteristic above `2k + 4⌊(n-1)/3⌋` (about `11n/6`), `Q ≥ 2` and
every budget `0 ≤ B ≤ W(n,k) + 2 = 2(J + 1) + 1`, the first failing MCA count at tolerance `1/Q`
is `min(B, max((n-k)/2, ⌊B/2⌋))`. At `n = 2^30` the last budget is `894784857`. -/
theorem quarter_extended_window (D : I ↪ F) {n k B Q : ℕ} (hn : Fintype.card I = n)
    (h32 : 32 ∣ n) (large : 65536 ≤ n) (hmod : n % 3 = 1) (rate : n = 4 * k)
    (hchar : 2 * k + 4 * ((n - 1) / 3) < ringChar F) (hQ : 2 ≤ Q)
    (hB : Fintype.card F / Q = B)
    (hBu : B ≤ UniformTwoHeadThreshold.twoHeadLastBudget n k + 2) (m : ℕ) [NeZero m] :
    let C := ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin m))
    let r := ((SmoothTwoHeadProduction.first ((n - k) / 2) B : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := F) C (1 / (Q : ℝ≥0∞)) = r ∧
      ∀ δ, epsMCA (F := F) C δ ≤ 1 / (Q : ℝ≥0∞) ↔ δ < r := by
  have hlast : UniformTwoHeadThreshold.twoHeadLastBudget n k =
      2 * (3 * k - (n - 1) / 3) + 1 := by
    unfold UniformTwoHeadThreshold.twoHeadLastBudget UniformTwoHeadThreshold.twoHeadLastCount
    omega
  by_cases inner : B ≤ UniformTwoHeadThreshold.twoHeadLastBudget n k
  · exact UniformTwoHeadThreshold.rate_uniform_window D hn h32 large (Or.inl rate)
      (by omega) hQ hB inner m
  · have hchar' : ∀ i : ℕ, 0 < i → i ≤ 2 * k + 4 * ((n - 1) / 3) → (i : F) ≠ 0 := by
      intro i hi hi' hz
      have dv := Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff F (ringChar F) i).mp hz)
      omega
    have h := uniform_saturated_classification D (m := (n - 1) / 3) hn rate (by omega)
      (by omega) hQ hB (by omega) (by omega) hchar' m
    have hfirst : SmoothTwoHeadProduction.first ((n - k) / 2) B = 3 * k - (n - 1) / 3 + 1 := by
      unfold SmoothTwoHeadProduction.first
      omega
    dsimp only at h ⊢
    rw [hn] at h
    rw [hfirst]
    exact h

/-- The literal last budget of the extended window at `n = 2^30`. -/
theorem production_extended_endpoint :
    UniformTwoHeadThreshold.twoHeadLastBudget (2 ^ 30) (2 ^ 28) + 2 = 894784857 := by
  decide

/-! ## Smooth domains: the characteristic in the saturated window -/

private theorem sat_even_lift {x m ν w : ℕ} (hx : 1 < x) (ho : ¬2 ∣ x) (hm : m ≠ 0)
    (hev : Even m) (hd : 2 ^ ν ∣ x ^ m - 1) (hw : multiplicity 2 m + w ≤ ν) :
    2 ^ w ∣ x - 1 ∨ 2 ^ w ∣ x + 1 := by
  have hn : x ^ m - 1 ≠ 0 := by
    have := Nat.one_lt_pow hm hx
    omega
  have hbig := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hn).mp hd
  have hLTE := Nat.multiplicity_pow_two_sub_one hx ho hm hev
  have hm1 : x - 1 ≠ 0 := by omega
  have hs1 : x + 1 ≠ 0 := by omega
  have hlow : multiplicity 2 (x - 1) ≤ 1 ∨ multiplicity 2 (x + 1) ≤ 1 := by
    by_contra! h
    have h1 := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hm1).mpr h.1
    have h2 := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hs1).mpr h.2
    change 4 ∣ x - 1 at h1
    change 4 ∣ x + 1 at h2
    omega
  rcases hlow with h | h
  · exact Or.inr ((Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hs1).mpr (by omega))
  · exact Or.inl ((Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hm1).mpr (by omega))

private theorem sat_odd_lift {x m ν : ℕ} (hx : 1 ≤ x) (ho : Odd x) (hm : Odd m)
    (hd : 2 ^ ν ∣ x ^ m - 1) : 2 ^ ν ∣ x - 1 := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simp
  have h1 : (x : ZMod (2 ^ ν)) ^ m = 1 := by
    have hmod : 1 ≡ x ^ m [MOD 2 ^ ν] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr hd
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
    rw [Nat.cast_pow, Nat.cast_one] at h
    exact h
  have hcop : Nat.Coprime x (2 ^ ν) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ho)
  have h2 : (x : ZMod (2 ^ ν)) ^ Nat.totient (2 ^ ν) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    rw [Nat.cast_pow, Nat.cast_one] at h
    exact h
  have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
  have hg : m.gcd (Nat.totient (2 ^ ν)) = 1 := by
    rw [Nat.totient_prime_pow Nat.prime_two hν, show (2 : ℕ) - 1 = 1 from rfl, mul_one]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hm)
  rw [hg, pow_one] at h3
  have hmod : x ≡ 1 [MOD 2 ^ ν] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
    exact h3
  exact (Nat.modEq_iff_dvd' hx).mp hmod.symm

set_option exponentiation.threshold 512 in
/-- **The characteristic in the saturated window.** If `2^ν ∣ p^e - 1` with `ν ≥ 30` and
`2^128 (5·2^ν + 16) ≤ 6 p^e < 2^128 (5·2^ν + 28)` (the field orders of the two saturated
budgets at `n = 2^ν`), then `p ≥ 2^(ν+1) - 1`. Every smaller candidate allowed by the
two-adic congruences is excluded by size alone. -/
theorem saturated_characteristic {p e ν : ℕ} (hp : p.Prime) (he : 0 < e) (hν : 30 ≤ ν)
    (hd : 2 ^ ν ∣ p ^ e - 1) (hl : 2 ^ 128 * (5 * 2 ^ ν + 16) ≤ 6 * p ^ e)
    (hu : 6 * p ^ e < 2 ^ 128 * (5 * 2 ^ ν + 28)) : 2 * 2 ^ ν - 1 ≤ p := by
  have hN : 2 ^ 30 ≤ 2 ^ ν := Nat.pow_le_pow_right (by norm_num) hν
  have s1 : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ν)]
  have s2 : 2 ^ (ν - 1) = 2 * 2 ^ (ν - 2) := by
    rw [← pow_succ', show ν - 2 + 1 = ν - 1 by omega]
  have h127 : 2 ^ (ν + 127) = 2 ^ ν * 2 ^ 127 := pow_add 2 ν 127
  have h128 : 2 ^ (ν + 128) = 2 ^ ν * 2 ^ 128 := pow_add 2 ν 128
  have h129 : 2 ^ (ν + 129) = 2 ^ ν * 2 ^ 129 := pow_add 2 ν 129
  have hw1 : 2 ^ (ν + 127) < p ^ e := by omega
  have hw2 : p ^ e < 2 ^ (ν + 128) := by omega
  have hbase := UniformTwoHeadThreshold.dyadic_characteristic hp he hν hd (by omega) (by omega)
  by_contra! hsmall
  have ho : ¬2 ∣ p := by
    intro h2
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    omega
  have hlo : 2 ^ (ν - 1) ≤ p := by omega
  have hup : p < 2 ^ (ν + 1) := by rw [pow_succ]; omega
  have he5 : e ≤ 5 := by
    by_contra! h6
    have : 2 ^ (ν + 128) ≤ p ^ e := calc
      2 ^ (ν + 128) ≤ 2 ^ ((ν - 1) * 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ (ν - 1)) ^ 6 := pow_mul 2 (ν - 1) 6
      _ ≤ p ^ 6 := Nat.pow_le_pow_left hlo 6
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) h6
    omega
  have pin_lo : (ν - 1) * e < ν + 128 := by
    by_contra! h
    have : 2 ^ (ν + 128) ≤ p ^ e := calc
      2 ^ (ν + 128) ≤ 2 ^ ((ν - 1) * e) := Nat.pow_le_pow_right (by norm_num) h
      _ = (2 ^ (ν - 1)) ^ e := pow_mul 2 (ν - 1) e
      _ ≤ p ^ e := Nat.pow_le_pow_left hlo e
    omega
  have pin_hi : ν + 127 < (ν + 1) * e := by
    by_contra! h
    have : p ^ e < 2 ^ (ν + 127) := calc
      p ^ e < (2 ^ (ν + 1)) ^ e := Nat.pow_lt_pow_left hup (by omega)
      _ = 2 ^ ((ν + 1) * e) := (pow_mul 2 (ν + 1) e).symm
      _ ≤ 2 ^ (ν + 127) := Nat.pow_le_pow_right (by norm_num) h
    omega
  have hodd3 : ∀ {f : ℕ}, Odd f → 2 ^ ν ∣ p ^ f - 1 → p = 2 ^ ν + 1 := by
    intro f hf hdf
    have h := sat_odd_lift (by omega) (Nat.odd_iff.mpr (by omega)) hf hdf
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega : p - 1 ≠ 0) h (by omega)
    omega
  interval_cases e
  · omega
  · -- `e = 2`: `2^(ν-1)` divides `p ∓ 1`.
    have hv : multiplicity 2 2 ≤ 1 := by
      by_contra! hh
      exact (by decide : ¬2 ^ 2 ∣ 2)
        ((Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mpr hh)
    have hlift := sat_even_lift (m := 2) (w := ν - 1) (by omega : 1 < p) ho (by decide) ⟨1, rfl⟩
      hd (by omega)
    have hν1 : 126 ≤ ν := by omega
    have hν2 : ν ≤ 129 := by omega
    obtain ⟨c, hc3, hpv⟩ :
        ∃ c, c ≤ 3 ∧ (p = 2 ^ (ν - 1) * c + 1 ∨ p = 2 ^ (ν - 1) * c - 1) := by
      rcases hlift with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨c, ?_, Or.inl (by omega)⟩
        by_contra! hc4
        have := Nat.mul_le_mul_left (2 ^ (ν - 1)) (by omega : 4 ≤ c)
        omega
      · refine ⟨c, ?_, Or.inr (by omega)⟩
        by_contra! hc4
        have := Nat.mul_le_mul_left (2 ^ (ν - 1)) (by omega : 4 ≤ c)
        omega
    interval_cases ν <;> interval_cases c <;> rcases hpv with rfl | rfl <;>
      first
      | (norm_num at hbase; done)
      | (norm_num at hl; done)
      | norm_num at hu
  · -- `e = 3`
    obtain rfl := hodd3 (Nat.odd_iff.mpr (by norm_num)) hd
    have hν1 : 63 ≤ ν := by omega
    have hν2 : ν ≤ 65 := by omega
    interval_cases ν <;>
      first
      | (norm_num at hl; done)
      | norm_num at hu
  · -- `e = 4`: `2^(ν-2)` divides `p ∓ 1`.
    have hv : multiplicity 2 4 ≤ 2 := by
      by_contra! hh
      exact (by decide : ¬2 ^ 3 ∣ 4)
        ((Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mpr hh)
    have hlift := sat_even_lift (m := 4) (w := ν - 2) (by omega : 1 < p) ho (by decide) ⟨2, rfl⟩
      hd (by omega)
    have hν1 : 42 ≤ ν := by omega
    have hν2 : ν ≤ 43 := by omega
    obtain ⟨c, hc3, hpv⟩ :
        ∃ c, c ≤ 7 ∧ (p = 2 ^ (ν - 2) * c + 1 ∨ p = 2 ^ (ν - 2) * c - 1) := by
      rcases hlift with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨c, ?_, Or.inl (by omega)⟩
        by_contra! hc8
        have := Nat.mul_le_mul_left (2 ^ (ν - 2)) (by omega : 8 ≤ c)
        omega
      · refine ⟨c, ?_, Or.inr (by omega)⟩
        by_contra! hc8
        have := Nat.mul_le_mul_left (2 ^ (ν - 2)) (by omega : 8 ≤ c)
        omega
    interval_cases ν <;> interval_cases c <;> rcases hpv with rfl | rfl <;>
      first
      | (norm_num at hbase; done)
      | (norm_num at hl; done)
      | norm_num at hu
  · -- `e = 5`
    obtain rfl := hodd3 (Nat.odd_iff.mpr (by norm_num)) hd
    have hν1 : 31 ≤ ν := by omega
    have hν2 : ν ≤ 33 := by omega
    interval_cases ν <;>
      first
      | (norm_num at hl; done)
      | norm_num at hu

omit [Nonempty I] [DecidableEq I] in
/-- On a smooth domain of length `2^ν ≥ 2^30`, a field order in the saturated window forces the
characteristic up to `2^(ν+1) - 1`, over every finite field. -/
theorem smooth_saturated_characteristic (D : I ↪ F) [ReedSolomon.Smooth D] {ν : ℕ}
    (hn : Fintype.card I = 2 ^ ν) (hν : 30 ≤ ν)
    (hl : 2 ^ 128 * (5 * 2 ^ ν + 16) ≤ 6 * Fintype.card F)
    (hu : 6 * Fintype.card F < 2 ^ 128 * (5 * 2 ^ ν + 28)) :
    2 * 2 ^ ν - 1 ≤ ringChar F := by
  classical
  obtain ⟨equiv, _⟩ := _root_.ProximityGap.SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let _ : Fintype H := Fintype.ofEquiv I equiv
  have hd : 2 ^ ν ∣ Fintype.card F - 1 := by
    rw [← hn, Fintype.card_congr equiv]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using
      Subgroup.card_subgroup_dvd_card H
  obtain ⟨e, hp, hq⟩ := FiniteField.card F (ringChar F)
  rw [hq] at hd hu hl
  exact saturated_characteristic hp e.pos hν hd hl hu

/-- **The full quarter-rate window on every smooth domain of length `2^ν`, `ν ≥ 30` even, over
every finite field.** At tolerance `2^-128`, for `k = n/4` and every budget
`0 ≤ B = ⌊|F|/2^128⌋ ≤ W(n,k) + 2`, the first failing MCA count is
`min(B, max((n-k)/2, ⌊B/2⌋))`. No characteristic hypothesis: below `W(n,k)` it comes from
`smooth_dyadic_characteristic`, at the two saturated budgets from
`smooth_saturated_characteristic`. At `n = 2^30` this is `SmoothQuarterTwoHeadWindow.complete_curve`. -/
theorem smooth_quarter_extended_window (D : I ↪ F) [ReedSolomon.Smooth D] {n k B : ℕ}
    (hn : Fintype.card I = n) (hlen : 2 ^ 30 ≤ n) (hmod : n % 3 = 1) (rate : n = 4 * k)
    (hB : Fintype.card F / 2 ^ 128 = B)
    (hBu : B ≤ UniformTwoHeadThreshold.twoHeadLastBudget n k + 2) (m : ℕ) [NeZero m] :
    let C := ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin m))
    let r := ((SmoothTwoHeadProduction.first ((n - k) / 2) B : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) = r ∧
      ∀ δ, epsMCA (F := F) C δ ≤ 1 / (2 : ℝ≥0∞) ^ 128 ↔ δ < r := by
  have hlast : UniformTwoHeadThreshold.twoHeadLastBudget n k =
      2 * (3 * k - (n - 1) / 3) + 1 := by
    unfold UniformTwoHeadThreshold.twoHeadLastBudget UniformTwoHeadThreshold.twoHeadLastCount
    omega
  by_cases inner : B ≤ UniformTwoHeadThreshold.twoHeadLastBudget n k
  · exact UniformTwoHeadThreshold.smooth_rate_uniform_window_of_length D hn hlen (Or.inl rate)
      hB inner m
  · obtain ⟨ν, hν⟩ := ReedSolomon.Smooth.h_card_pow2 (domain := D)
    have hdy : n = 2 ^ ν := hn.symm.trans hν
    have h30 : 30 ≤ ν := by
      by_contra! h
      have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) h
      omega
    have hlt := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2 ^ 128)).mp
      (hB.trans_lt (Nat.lt_succ_self B))
    have hge := Nat.div_mul_le_self (Fintype.card F) (2 ^ 128)
    rw [hB] at hge
    have hc := smooth_saturated_characteristic D hν h30 (by omega) (by omega)
    have hchar : ∀ i : ℕ, 0 < i → i ≤ 2 * k + 4 * ((n - 1) / 3) → (i : F) ≠ 0 := by
      intro i hi hi' hz
      have dv := Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff F (ringChar F) i).mp hz)
      omega
    have h := uniform_saturated_classification D (m := (n - 1) / 3) (Q := 2 ^ 128) hn rate
      (by omega) (by omega) (by norm_num) hB (by omega) (by omega) hchar m
    have hfirst : SmoothTwoHeadProduction.first ((n - k) / 2) B = 3 * k - (n - 1) / 3 + 1 := by
      unfold SmoothTwoHeadProduction.first
      omega
    dsimp only at h ⊢
    rw [hn] at h
    rw [hfirst]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

#print axioms uniform_asymmetric_heavy_pair
#print axioms uniform_impossible_asymmetric
#print axioms uniform_saturated_cap
#print axioms uniform_saturated_mass
#print axioms uniform_saturated_classification
#print axioms quarter_extended_window
#print axioms production_extended_endpoint
#print axioms saturated_characteristic
#print axioms smooth_saturated_characteristic
#print axioms smooth_quarter_extended_window

end ArkLib.ProximityGap.Frontier.UniformQuarterSaturatedStep
