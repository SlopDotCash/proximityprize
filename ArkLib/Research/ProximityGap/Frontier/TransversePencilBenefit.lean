/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.EighthCollinearOutlier
import ArkLib.Data.CodingTheory.ProximityGap.CS25RSMinDistance

/-! # Three collinear heads and one transverse head: the pencil-benefit core bound

Three distinct collinear polynomial heads `a, b, c` (degree at most `d`) differ from `a` by
polynomial multiples `Δ·P`, `Δ·Q` of one primitive direction `Δ` of degree `r`. Write
`G = gcd(P, Q)`, `P = G P'`, `Q = G Q'`. A fourth head `z` off their line meets the union of their
cores in at most `d + r` sites (`EighthCollinearOutlier.overlap`). Counting pair overlaps on the
fibres `P' = 0`, `Q' = 0`, `P' = Q'` and on `G = 0` (where all three heads agree) gives
`three_plus_one_core_bound`:

  `|C_a| + |C_b| + |C_c| + |C_z| ≤ n + d + r + 2 deg G + ρ`,

where `ρ` is the number of domain points on the three fibres of the coprime pencil `P'/Q'`.
With `deg G + max(deg P', deg Q') + r ≤ d` this is the benefit form
(`three_plus_one_benefit`)

  `|C_a| + |C_b| + |C_c| + |C_z| + 2 max(deg P', deg Q') + r ≤ n + 3d + ρ`.

So a three-plus-one configuration whose four cores reach `4(t - 1)` forces a coprime pencil of
degree at most `d - r` with *benefit* `ρ - 2 max(deg P', deg Q') ≥ 4(t - 1) - n - 3d + r`. On the
second named prime at rate `1/8` (`n = 2^30`, `d = 2^27 - 1`) at `671,088,640 + j` errors with all
four deficits equal to one this is a pencil of degree at most `2^27 - 2` with benefit at least
`2^27 - 4j` (`fiveEighths_transverse_benefit`): three nearly full fibres. The incumbent attack at
`679,477,248` (`EighthTransverseAttack`) uses benefit `3 · 2^25`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.TransversePencilBenefit

open Finset Polynomial
open ArkLib.ProximityGap.Frontier.HalfPredecessorLineCoreGeometry
open ArkLib.ProximityGap.Frontier.HalfPredecessorRateQuarterDeterminantMultiplicity
open ArkLib.ProximityGap.Frontier.HalfPredecessorRateQuarterDeterminantCollapse
open ArkLib.ProximityGap.Frontier.HalfPredecessorRateQuarterPrimitiveDirection

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- The points of the domain on which a polynomial vanishes. -/
abbrev rootSet (dom : I ↪ F) (f : F[X]) : Finset I := univ.filter fun x => f.eval (dom x) = 0

omit [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] in
private theorem dim_fac {A R f h₁ h₂ : F[X]} {d : ℕ} (hAR : ¬ (A = 0 ∧ R = 0))
    (hf : f ≠ 0) (d₁ : h₁.natDegree ≤ d) (d₂ : h₂.natDegree ≤ d)
    (e₁ : h₁ = A * f) (e₂ : h₂ = R * f) :
    max A.natDegree R.natDegree + f.natDegree ≤ d := by
  by_cases hA : A = 0
  · have hR : R ≠ 0 := fun h => hAR ⟨hA, h⟩
    have := d₂
    rw [e₂, natDegree_mul hR hf] at this
    simp only [hA, natDegree_zero]
    rcases le_total 0 R.natDegree with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  by_cases hR : R = 0
  · have := d₁
    rw [e₁, natDegree_mul hA hf] at this
    simp only [hR, natDegree_zero]
    rcases le_total A.natDegree 0 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have h1 := d₁
  have h2 := d₂
  rw [e₁, natDegree_mul hA hf] at h1
  rw [e₂, natDegree_mul hR hf] at h2
  rcases le_total A.natDegree R.natDegree with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-- **The three-plus-one core bound.** -/
theorem three_plus_one_core_bound (dom : I ↪ F) (u v : I → F) (a b c z : F[X] × F[X]) (d : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcoll : lineDeterminant a b c = 0) (hout : threeLineDeterminant a b z ≠ 0)
    (da : a.1.natDegree ≤ d ∧ a.2.natDegree ≤ d) (db : b.1.natDegree ≤ d ∧ b.2.natDegree ≤ d)
    (dc : c.1.natDegree ≤ d ∧ c.2.natDegree ≤ d) (dz : z.1.natDegree ≤ d ∧ z.2.natDegree ≤ d) :
    let r := max (primitiveIntercept a b).natDegree (primitiveSlope a b).natDegree
    ∃ G P' Q' : F[X], G ≠ 0 ∧ P' ≠ 0 ∧ Q' ≠ 0 ∧ P' ≠ Q' ∧ IsCoprime P' Q' ∧
      G.natDegree + max P'.natDegree Q'.natDegree + r ≤ d ∧
      (jointCore dom u v a.1 a.2).card + (jointCore dom u v b.1 b.2).card +
          (jointCore dom u v c.1 c.2).card + (jointCore dom u v z.1 z.2).card ≤
        Fintype.card I + d + r + 2 * G.natDegree +
          ((rootSet dom P').card + (rootSet dom Q').card + (rootSet dom (P' - Q')).card) := by
  classical
  intro r
  obtain ⟨P, p₁, p₂⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b b hab
    (by simp [lineDeterminant])
  obtain ⟨Q, q₁, q₂⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b c hab hcoll
  have hP : P ≠ 0 := fun eq => hab.symm (Prod.ext (sub_eq_zero.mp (by simpa [eq] using p₁))
    (sub_eq_zero.mp (by simpa [eq] using p₂)))
  have hQ : Q ≠ 0 := fun eq => hac.symm (Prod.ext (sub_eq_zero.mp (by simpa [eq] using q₁))
    (sub_eq_zero.mp (by simpa [eq] using q₂)))
  have hPQ : P ≠ Q := by
    rintro rfl
    exact hbc (Prod.ext (sub_left_inj.mp (p₁.trans q₁.symm)) (sub_left_inj.mp (p₂.trans q₂.symm)))
  have hAR : ¬ (primitiveIntercept a b = 0 ∧ primitiveSlope a b = 0) := by
    rintro ⟨h1, h2⟩
    have hc := primitiveDirection_isCoprime hab
    rw [h1, h2] at hc
    exact not_isCoprime_zero_zero hc
  have hsub (h : F[X] × F[X]) (hd : h.1.natDegree ≤ d ∧ h.2.natDegree ≤ d) :
      (h.1 - a.1).natDegree ≤ d ∧ (h.2 - a.2).natDegree ≤ d :=
    ⟨(natDegree_sub_le _ _).trans (max_le hd.1 da.1),
      (natDegree_sub_le _ _).trans (max_le hd.2 da.2)⟩
  have hdP := dim_fac hAR hP (hsub b db).1 (hsub b db).2 p₁ p₂
  have hdQ := dim_fac hAR hQ (hsub c dc).1 (hsub c dc).2 q₁ q₂
  let G := GCDMonoid.gcd P Q
  have hG : G ≠ 0 := fun h => hP ((gcd_eq_zero_iff P Q).mp h).1
  let P' := P / G
  let Q' := Q / G
  have hPG : P = G * P' :=
    (EuclideanDomain.mul_div_cancel' hG (GCDMonoid.gcd_dvd_left P Q)).symm
  have hQG : Q = G * Q' :=
    (EuclideanDomain.mul_div_cancel' hG (GCDMonoid.gcd_dvd_right P Q)).symm
  have hP' : P' ≠ 0 := fun h => hP (by rw [hPG, h, mul_zero])
  have hQ' : Q' ≠ 0 := fun h => hQ (by rw [hQG, h, mul_zero])
  have hPQ' : P' ≠ Q' := fun h => hPQ (by rw [hPG, hQG, h])
  have hcop : IsCoprime P' Q' := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hG
  have hdegP : P.natDegree = G.natDegree + P'.natDegree := by rw [hPG, natDegree_mul hG hP']
  have hdegQ : Q.natDegree = G.natDegree + Q'.natDegree := by rw [hQG, natDegree_mul hG hQ']
  refine ⟨G, P', Q', hG, hP', hQ', hPQ', hcop, ?_, ?_⟩
  · change G.natDegree + max P'.natDegree Q'.natDegree +
      max (primitiveIntercept a b).natDegree (primitiveSlope a b).natDegree ≤ d
    rcases le_total P'.natDegree Q'.natDegree with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  -- the cores
  set Ca := jointCore dom u v a.1 a.2 with hCa
  set Cb := jointCore dom u v b.1 b.2 with hCb
  set Cc := jointCore dom u v c.1 c.2 with hCc
  set Cz := jointCore dom u v z.1 z.2 with hCz
  have memC (w : F[X] × F[X]) (x : I) :
      x ∈ jointCore dom u v w.1 w.2 ↔ w.1.eval (dom x) = u x ∧ w.2.eval (dom x) = v x := by
    simp [jointCore]
  -- a vanishing difference along the primitive direction
  have dirZero {f : F[X]} {h : F[X] × F[X]} {x : I} (e₁ : h.1 - a.1 = primitiveIntercept a b * f)
      (e₂ : h.2 - a.2 = primitiveSlope a b * f)
      (h1 : h.1.eval (dom x) = a.1.eval (dom x)) (h2 : h.2.eval (dom x) = a.2.eval (dom x)) :
      f.eval (dom x) = 0 := by
    have k1 := congrArg (eval (dom x)) e₁
    have k2 := congrArg (eval (dom x)) e₂
    simp only [eval_sub, eval_mul, h1, h2, sub_self] at k1 k2
    rcases primitiveDirection_eval_ne_zero hab (dom x) with hA | hR
    · exact (mul_eq_zero.mp k1.symm).resolve_left hA
    · exact (mul_eq_zero.mp k2.symm).resolve_left hR
  have abP : ∀ x ∈ Ca ∩ Cb, P.eval (dom x) = 0 := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
    obtain ⟨ha1, ha2⟩ := (memC a x).mp hxa
    obtain ⟨hb1, hb2⟩ := (memC b x).mp hxb
    exact dirZero p₁ p₂ (hb1.trans ha1.symm) (hb2.trans ha2.symm)
  have acQ : ∀ x ∈ Ca ∩ Cc, Q.eval (dom x) = 0 := by
    intro x hx
    obtain ⟨hxa, hxc⟩ := Finset.mem_inter.mp hx
    obtain ⟨ha1, ha2⟩ := (memC a x).mp hxa
    obtain ⟨hc1, hc2⟩ := (memC c x).mp hxc
    exact dirZero q₁ q₂ (hc1.trans ha1.symm) (hc2.trans ha2.symm)
  have bcPQ : ∀ x ∈ Cb ∩ Cc, (P - Q).eval (dom x) = 0 := by
    intro x hx
    obtain ⟨hxb, hxc⟩ := Finset.mem_inter.mp hx
    obtain ⟨hb1, hb2⟩ := (memC b x).mp hxb
    obtain ⟨hc1, hc2⟩ := (memC c x).mp hxc
    have k1 := congrArg (eval (dom x)) p₁
    have k2 := congrArg (eval (dom x)) p₂
    have l1 := congrArg (eval (dom x)) q₁
    have l2 := congrArg (eval (dom x)) q₂
    simp only [eval_sub, eval_mul, hb1, hb2, hc1, hc2] at k1 k2 l1 l2
    have m1 : (primitiveIntercept a b).eval (dom x) * (P - Q).eval (dom x) = 0 := by
      rw [eval_sub]; linear_combination k1.symm - l1.symm
    have m2 : (primitiveSlope a b).eval (dom x) * (P - Q).eval (dom x) = 0 := by
      rw [eval_sub]; linear_combination k2.symm - l2.symm
    rcases primitiveDirection_eval_ne_zero hab (dom x) with hA | hR
    · exact (mul_eq_zero.mp m1).resolve_left hA
    · exact (mul_eq_zero.mp m2).resolve_left hR
  -- on the zeros of G every collinear head agrees with a
  have gAgree {h : F[X] × F[X]} {f : F[X]} (hfG : f = G * (f / G))
      (e₁ : h.1 - a.1 = primitiveIntercept a b * f) (e₂ : h.2 - a.2 = primitiveSlope a b * f)
      {x : I} (hx : G.eval (dom x) = 0) :
      h.1.eval (dom x) = a.1.eval (dom x) ∧ h.2.eval (dom x) = a.2.eval (dom x) := by
    have hf0 : f.eval (dom x) = 0 := by rw [hfG, eval_mul, hx, zero_mul]
    have k1 := congrArg (eval (dom x)) e₁
    have k2 := congrArg (eval (dom x)) e₂
    simp only [eval_sub, eval_mul, hf0, mul_zero, sub_eq_zero] at k1 k2
    exact ⟨k1, k2⟩
  let T := Ca.filter fun x => G.eval (dom x) = 0
  have hT : T.card ≤ G.natDegree := by
    refine (card_le_card ?_).trans (ArkLib.CS25.card_domain_roots_le dom G hG)
    intro x hx
    exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have toCa {h : F[X] × F[X]} {f : F[X]} (hfG : f = G * (f / G))
      (e₁ : h.1 - a.1 = primitiveIntercept a b * f) (e₂ : h.2 - a.2 = primitiveSlope a b * f)
      {x : I} (hxh : x ∈ jointCore dom u v h.1 h.2) (hx : G.eval (dom x) = 0) : x ∈ T := by
    obtain ⟨h1, h2⟩ := (memC h x).mp hxh
    obtain ⟨g1, g2⟩ := gAgree hfG e₁ e₂ hx
    exact Finset.mem_filter.mpr ⟨(memC a x).mpr ⟨g1.symm.trans h1, g2.symm.trans h2⟩, hx⟩
  have sub1 : Ca ∩ Cb ⊆ rootSet dom P' ∪ T := by
    intro x hx
    have h0 := abP x hx
    rw [hPG, eval_mul] at h0
    rcases mul_eq_zero.mp h0 with hg | hp
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).1, hg⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, hp⟩)
  have sub2 : (Ca ∪ Cb) ∩ Cc ⊆ (rootSet dom Q' ∪ rootSet dom (P' - Q')) ∪ T := by
    intro x hx
    obtain ⟨hab', hxc⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp hab' with hxa | hxb
    · have h0 := acQ x (Finset.mem_inter.mpr ⟨hxa, hxc⟩)
      rw [hQG, eval_mul] at h0
      rcases mul_eq_zero.mp h0 with hg | hq
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxa, hg⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨mem_univ _, hq⟩))
    · have h0 := bcPQ x (Finset.mem_inter.mpr ⟨hxb, hxc⟩)
      have hdiff : P - Q = G * (P' - Q') := by rw [hPG, hQG, mul_sub]
      rw [hdiff, eval_mul] at h0
      rcases mul_eq_zero.mp h0 with hg | hpq
      · exact Finset.mem_union_right _ (toCa hPG p₁ p₂ hxb hg)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨mem_univ _, hpq⟩))
  have c1 := (card_le_card sub1).trans (card_union_le _ _)
  have c2a := card_le_card sub2
  have c2b := card_union_le (rootSet dom Q' ∪ rootSet dom (P' - Q')) T
  have c2c := card_union_le (rootSet dom Q') (rootSet dom (P' - Q'))
  have ie1 := Finset.card_union_add_card_inter Ca Cb
  have ie2 := Finset.card_union_add_card_inter (Ca ∪ Cb) Cc
  -- the transverse head
  let L : Fin 3 → F[X] × F[X] := ![a, b, c]
  have hLinj : Function.Injective L := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (exfalso; exact hab hij) | (exfalso; exact hab hij.symm)
      | (exfalso; exact hac hij) | (exfalso; exact hac hij.symm)
      | (exfalso; exact hbc hij) | (exfalso; exact hbc hij.symm)
  have hLcoll : ∀ i, lineDeterminant a b (L i) = 0 := by
    intro i
    fin_cases i
    · simp [L, lineDeterminant]
    · simp [L, lineDeterminant]
    · exact hcoll
  have hLdeg : ∀ i, (L i).1.natDegree ≤ d ∧ (L i).2.natDegree ≤ d := by
    intro i; fin_cases i <;> simp [L, da, db, dc]
  have hov := (EighthCollinearOutlier.overlap dom u v a b z hab hout L hLinj hLcoll da dz hLdeg).2
  have hU : (univ.biUnion fun i => jointCore dom u v (L i).1 (L i).2) = Ca ∪ Cb ∪ Cc := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, L]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  have htr : ((Ca ∪ Cb ∪ Cc) ∩ Cz).card ≤ d + r := by
    rw [← hU]; exact hov
  have hz := Finset.card_sdiff_add_card_inter Cz (Ca ∪ Cb ∪ Cc)
  have hzs : (Cz \ (Ca ∪ Cb ∪ Cc)).card ≤ Fintype.card I - (Ca ∪ Cb ∪ Cc).card := by
    rw [← Finset.card_compl]
    exact card_le_card fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hUn : (Ca ∪ Cb ∪ Cc).card ≤ Fintype.card I := card_le_univ _
  rw [Finset.inter_comm] at hz
  omega

/-- **Benefit form.** The four cores of a three-plus-one configuration and the degree of its
coprime pencil satisfy `cores + 2 max(deg P', deg Q') + r ≤ n + 3d + ρ`. -/
theorem three_plus_one_benefit (dom : I ↪ F) (u v : I → F) (a b c z : F[X] × F[X]) (d : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcoll : lineDeterminant a b c = 0) (hout : threeLineDeterminant a b z ≠ 0)
    (da : a.1.natDegree ≤ d ∧ a.2.natDegree ≤ d) (db : b.1.natDegree ≤ d ∧ b.2.natDegree ≤ d)
    (dc : c.1.natDegree ≤ d ∧ c.2.natDegree ≤ d) (dz : z.1.natDegree ≤ d ∧ z.2.natDegree ≤ d) :
    let r := max (primitiveIntercept a b).natDegree (primitiveSlope a b).natDegree
    ∃ P' Q' : F[X], P' ≠ 0 ∧ Q' ≠ 0 ∧ P' ≠ Q' ∧ IsCoprime P' Q' ∧
      max P'.natDegree Q'.natDegree + r ≤ d ∧
      (jointCore dom u v a.1 a.2).card + (jointCore dom u v b.1 b.2).card +
          (jointCore dom u v c.1 c.2).card + (jointCore dom u v z.1 z.2).card +
          2 * max P'.natDegree Q'.natDegree + r ≤
        Fintype.card I + 3 * d +
          ((rootSet dom P').card + (rootSet dom Q').card + (rootSet dom (P' - Q')).card) := by
  intro r
  obtain ⟨G, P', Q', _, hP', hQ', hPQ', hcop, hdeg, hcore⟩ :=
    three_plus_one_core_bound dom u v a b c z d hab hac hbc hcoll hout da db dc dz
  exact ⟨P', Q', hP', hQ', hPQ', hcop, by omega, by omega⟩

/-- **The rate-1/8 instance.** On a domain of `2^30` points with heads of degree at most
`2^27 - 1`, if the four cores of a three-plus-one configuration all have at least
`3 · 2^27 - j - 1` points (all deficits one at `671,088,640 + j` errors) and the primitive
direction is not constant, then its coprime pencil has degree at most `2^27 - 2` and benefit
`ρ - 2 max(deg P', deg Q') ≥ 2^27 - 4j`. -/
theorem fiveEighths_transverse_benefit (dom : I ↪ F) (u v : I → F) (a b c z : F[X] × F[X])
    (j : ℕ) (hn : Fintype.card I = 1073741824)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcoll : lineDeterminant a b c = 0) (hout : threeLineDeterminant a b z ≠ 0)
    (da : a.1.natDegree ≤ 134217727 ∧ a.2.natDegree ≤ 134217727)
    (db : b.1.natDegree ≤ 134217727 ∧ b.2.natDegree ≤ 134217727)
    (dc : c.1.natDegree ≤ 134217727 ∧ c.2.natDegree ≤ 134217727)
    (dz : z.1.natDegree ≤ 134217727 ∧ z.2.natDegree ≤ 134217727)
    (hdir : 1 ≤ max (primitiveIntercept a b).natDegree (primitiveSlope a b).natDegree)
    (hcores : ∀ w ∈ [a, b, c, z], 402653184 - j - 1 ≤ (jointCore dom u v w.1 w.2).card) :
    ∃ P' Q' : F[X], P' ≠ 0 ∧ Q' ≠ 0 ∧ P' ≠ Q' ∧ IsCoprime P' Q' ∧
      max P'.natDegree Q'.natDegree ≤ 134217726 ∧
      134217728 + 2 * max P'.natDegree Q'.natDegree ≤
        (rootSet dom P').card + (rootSet dom Q').card + (rootSet dom (P' - Q')).card + 4 * j := by
  have h := three_plus_one_benefit dom u v a b c z 134217727 hab hac hbc hcoll hout da db dc dz
  dsimp only at h
  obtain ⟨P', Q', hP', hQ', hPQ', hcop, hdeg, hcore⟩ := h
  have ha := hcores a (by simp)
  have hb := hcores b (by simp)
  have hc := hcores c (by simp)
  have hz := hcores z (by simp)
  rw [hn] at hcore
  refine ⟨P', Q', hP', hQ', hPQ', hcop, by omega, ?_⟩
  omega

omit [DecidableEq I] in
/-- The three fibres of a coprime pencil carry at most `3 max(deg P', deg Q')` domain points. -/
theorem rootSet_three_le (dom : I ↪ F) {P' Q' : F[X]} (hP' : P' ≠ 0) (hQ' : Q' ≠ 0)
    (hPQ' : P' ≠ Q') :
    (rootSet dom P').card + (rootSet dom Q').card + (rootSet dom (P' - Q')).card ≤
      3 * max P'.natDegree Q'.natDegree := by
  classical
  have h1 := ArkLib.CS25.card_domain_roots_le dom P' hP'
  have h2 := ArkLib.CS25.card_domain_roots_le dom Q' hQ'
  have h3 := ArkLib.CS25.card_domain_roots_le dom (P' - Q') (sub_ne_zero.mpr hPQ')
  have h4 := natDegree_sub_le P' Q'
  have h5 := le_max_left P'.natDegree Q'.natDegree
  have h6 := le_max_right P'.natDegree Q'.natDegree
  change (univ.filter fun x => P'.eval (dom x) = 0).card +
      (univ.filter fun x => Q'.eval (dom x) = 0).card +
      (univ.filter fun x => (P' - Q').eval (dom x) = 0).card ≤ _
  omega

/-- **Near-full pencils at five eighths plus `j`.** In the situation of
`fiveEighths_transverse_benefit` the coprime pencil has degree `m ≥ 2^27 - 4j` and its three
fibres miss at most `m + 4j - 2^27` of their `3m` roots on the domain. In particular at
`671,088,640` errors (`j = 0`) no such three-plus-one configuration exists. -/
theorem fiveEighths_transverse_nearFull (dom : I ↪ F) (u v : I → F) (a b c z : F[X] × F[X])
    (j : ℕ) (hn : Fintype.card I = 1073741824)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcoll : lineDeterminant a b c = 0) (hout : threeLineDeterminant a b z ≠ 0)
    (da : a.1.natDegree ≤ 134217727 ∧ a.2.natDegree ≤ 134217727)
    (db : b.1.natDegree ≤ 134217727 ∧ b.2.natDegree ≤ 134217727)
    (dc : c.1.natDegree ≤ 134217727 ∧ c.2.natDegree ≤ 134217727)
    (dz : z.1.natDegree ≤ 134217727 ∧ z.2.natDegree ≤ 134217727)
    (hdir : 1 ≤ max (primitiveIntercept a b).natDegree (primitiveSlope a b).natDegree)
    (hcores : ∀ w ∈ [a, b, c, z], 402653184 - j - 1 ≤ (jointCore dom u v w.1 w.2).card) :
    ∃ P' Q' : F[X], P' ≠ 0 ∧ Q' ≠ 0 ∧ P' ≠ Q' ∧ IsCoprime P' Q' ∧
      134217728 ≤ max P'.natDegree Q'.natDegree + 4 * j ∧
      max P'.natDegree Q'.natDegree ≤ 134217726 ∧
      3 * max P'.natDegree Q'.natDegree ≤
        (rootSet dom P').card + (rootSet dom Q').card + (rootSet dom (P' - Q')).card +
          (max P'.natDegree Q'.natDegree + 4 * j - 134217728) := by
  obtain ⟨P', Q', hP', hQ', hPQ', hcop, hdeg, hben⟩ :=
    fiveEighths_transverse_benefit dom u v a b c z j hn hab hac hbc hcoll hout da db dc dz hdir
      hcores
  have h3 := rootSet_three_le dom hP' hQ' hPQ'
  exact ⟨P', Q', hP', hQ', hPQ', hcop, by omega, hdeg, by omega⟩

/-- At exactly `671,088,640` errors there is no three-plus-one configuration with all four
deficits equal to one and a nonconstant primitive direction. -/
theorem fiveEighths_no_transverse (dom : I ↪ F) (u v : I → F) (a b c z : F[X] × F[X])
    (hn : Fintype.card I = 1073741824)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcoll : lineDeterminant a b c = 0) (hout : threeLineDeterminant a b z ≠ 0)
    (da : a.1.natDegree ≤ 134217727 ∧ a.2.natDegree ≤ 134217727)
    (db : b.1.natDegree ≤ 134217727 ∧ b.2.natDegree ≤ 134217727)
    (dc : c.1.natDegree ≤ 134217727 ∧ c.2.natDegree ≤ 134217727)
    (dz : z.1.natDegree ≤ 134217727 ∧ z.2.natDegree ≤ 134217727)
    (hdir : 1 ≤ max (primitiveIntercept a b).natDegree (primitiveSlope a b).natDegree) :
    ¬ ∀ w ∈ [a, b, c, z], 402653183 ≤ (jointCore dom u v w.1 w.2).card := by
  intro hcores
  obtain ⟨P', Q', _, _, _, _, h1, h2, _⟩ :=
    fiveEighths_transverse_nearFull dom u v a b c z 0 hn hab hac hbc hcoll hout da db dc dz hdir
      (by simpa using hcores)
  omega

#print axioms three_plus_one_core_bound
#print axioms three_plus_one_benefit
#print axioms fiveEighths_transverse_benefit
#print axioms fiveEighths_transverse_nearFull
#print axioms fiveEighths_no_transverse

end ArkLib.ProximityGap.Frontier.TransversePencilBenefit
