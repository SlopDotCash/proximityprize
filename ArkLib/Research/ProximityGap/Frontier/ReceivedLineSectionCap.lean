/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLinePolarChart
import ArkLib.Research.ProximityGap.Frontier.FixedHasseSectionCap
import ArkLib.Research.ProximityGap.Frontier.FixedHassePolarCap

/-! # Fixed Hasse heads on actual polynomial sections

The common chart transports both the heads and actual received-line orders.
The logarithmic height and loss theorems then supply every geometric input to
the fixed-Hasse polar cap. The higher jets and all-total-degree consumer extend
the existing ordinary anchored cap; the chart itself is not a new result.
-/
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace ArkLib.ProximityGap.Frontier.ReceivedLineSectionCap
open PolarNonlinearComponentCap SecondPrimeAnchoredPolar SecondPrimeMobiusSections
open ReceivedLinePolarChart ReceivedLineHeightDiscount SecondPrimeCoordinateWeight
open GeometricIrreducibilitySmoothPoint PlaneCurveReflexivity LogarithmicComponentCap
variable {K : Type} [Field K]

/-- Actual logarithmic heights and losses, with fixed jets and integer discard. -/
def sectionPrice (s a h r _Cfix _ell D n d _t W m b ζ Δ : ℕ) : ℕ :=
  let A := (2 * b - 2) * W - b * (b - 1) * d
  let G := (2 * b - 2) * m - b * (b - 1)
  let E := 2 * ζ * ((n - d) * b + W - Δ) - n * (ζ * (ζ + 1) + 1)
  G + 2 * b * m + s * (m * (m - 1) - (m - b) * (m - b - 1)) +
    (a * ((G + m) * n) + s * (2 * (A - E) * G + 2 * W * m)) /
      ((D - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) + 1)

open FixedHasseSectionCap (JetRoom)

/-- Every actual polynomial section on a high-total-degree irreducible surface is counted.
The contact budget is for the original polynomial; denominator heights are derived. -/
theorem sections_le [Infinite K] [DecidableEq K] {I : Type} [Fintype I]
    (dom : I ↪ K) (u v : I → K)
    {s a h r Cfix ell D d t W m : ℕ}
    (Afix Bfix : Fin h → K[X])
    (hheads : Function.Injective (fun i => (Afix i, Bfix i)))
    (Sfix : Fin h → Finset I)
    (hfix_size : ∀ i, (Sfix i).card ≤ Cfix)
    (hfix_deg : ∀ i, (Afix i).natDegree ≤ d ∧ (Bfix i).natDegree ≤ d)
    (hfix_ag : ∀ i, ∀ x ∈ Sfix i,
      (Afix i).eval (dom x) = u x ∧ (Bfix i).eval (dom x) = v x)
    (hfix_enough : ∀ i, t ≤ (Sfix i).card + ell)
    (hroom : JetRoom s a h r Cfix ell D (Fintype.card I) d t)
    (F : K[X][X][X]) (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → k + j * d ≤ W)
    (hchar : ∀ k : ℕ, 0 < k →
      k ≤ max (max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d)
        F.natDegree) (m * (m - 1)) → (k : K) ≠ 0)
    (hm_gt : ∃ j i, (F.coeff j).coeff i ≠ 0 ∧ s * (s - 1) < i + j)
    (ζ Δ : ℕ) (hζ : ζ < F.natDegree)
    (hcontact : (Fintype.card I - d) * F.natDegree + weight d F - Δ ≤
      ∑ x, receivedOrder F (dom x) (u x) (v x))
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x =>
      (q z).eval (dom x) = u x + z * v x).card) :
    S.card ≤ sectionPrice s a h r Cfix ell D (Fintype.card I) d t W m F.natDegree ζ Δ := by
  classical
  let L := FractionRing K[X]
  let ι := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  have hc : ∀ k : ℕ, 0 < k →
      k ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d)
        F.natDegree → (k : K) ≠ 0 :=
    fun k hk hk' => hchar k hk (hk'.trans (le_max_left _ _))
  obtain ⟨rc, T, dom', u', v', F', q', H, R, V, c, loss, J, hrc, hdom, hu, hv,
    hsub, hdisc, hf_irr, hf_deg, hm_ge, hm_le, hsupport, hon, hsm, hH, hdeg, hag,
    henough, htan, hR, hC, hLoss⟩ :=
    coordinate_chart_discount dom u v F hFirr hb hTot hWt hc ζ Δ hζ hcontact S q hq hF0 hAgree
  have hsplit : S.card = (S \ T).card + T.card :=
    (Finset.card_sdiff_add_card_eq_card hsub).symm
  by_cases hempty : T = ∅
  · have hh : S.card ≤ ((2 * F.natDegree - 2) * m -
        F.natDegree * (F.natDegree - 1)) + 2 * F.natDegree * m := by
      simpa only [hempty, Finset.sdiff_empty] using hdisc
    exact (hh.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  let f : L[X][X] := mapBiv ι F'
  let m₀ := (mv2EquivBiv.symm f).totalDegree
  have hf_geom : Irreducible (mapBiv (algebraMap L (AlgebraicClosure L)) f) :=
    irreducible_algebraicClosure_of_smooth_y f hf_irr (ι (C z₀)) (ι (q' z₀))
      (hon z₀ hz₀) (hsm z₀ hz₀)
  have hgt : s * (s - 1) < m₀ := by
    obtain ⟨j, i, hne, hgt⟩ := hm_gt
    have := hsupport j i _ (leadingCoeff_ne_zero.mpr hne)
    exact hgt.trans_le this
  have hbm : F.natDegree ≤ m₀ := hm_ge
  have hm₀ : 2 ≤ m₀ := hb.trans hbm
  have hc₀ : ∀ k : ℕ, 0 < k → k ≤ m₀ * (m₀ - 1) → (k : K) ≠ 0 := by
    intro k hk hle
    exact hchar k hk ((hle.trans (Nat.mul_le_mul hm_le
      (Nat.sub_le_sub_right hm_le 1))).trans (le_max_right _ _))
  let A' := fun i => SecondPrimeMobiusSections.chart rc d (Afix i)
  let B' := fun i => SecondPrimeMobiusSections.chart rc d (Bfix i)
  have hinj : Function.Injective (fun i => (A' i, B' i)) := by
    intro i j he
    exact hheads (Prod.ext (chart_injective rc d (congrArg Prod.fst he))
      (chart_injective rc d (congrArg Prod.snd he)))
  have hfixed_degree : ∀ i, (A' i).natDegree ≤ d ∧ (B' i).natDegree ≤ d := fun i =>
    ⟨chart_degree_le rc d _ (hfix_deg i).1, chart_degree_le rc d _ (hfix_deg i).2⟩
  have hfixed_ag : ∀ i, ∀ x ∈ Sfix i,
      (A' i).eval (dom' x) = u' x ∧ (B' i).eval (dom' x) = v' x := by
    intro i x hx
    rw [hdom x, hu x, hv x]
    exact ⟨(chart_eval rc (dom x) (hrc x) d _ (hfix_deg i).1).trans
      (congrArg (_ * ·) (hfix_ag i x hx).1),
      (chart_eval rc (dom x) (hrc x) d _ (hfix_deg i).2).trans
      (congrArg (_ * ·) (hfix_ag i x hx).2)⟩
  obtain ⟨has, hmult, hp, hD, hgap⟩ := hroom
  have hpt : Set.InjOn (fun z : K => (ι (C z), ι (q' z))) (T : Set K) := by
    intro z₁ _ z₂ _ he
    exact C_injective (hι (congrArg Prod.fst he))
  have hcap := FixedHassePolarCap.uniform_polynomial_heads_polar_cap has hp
    hm₀ hbm hgt hc₀ dom' u' v' A' B' hinj hmult
    Sfix hfix_size hfixed_degree hfixed_ag hfix_enough f rfl (le_of_eq hf_deg) hf_geom
    T (fun z => (ι (C z), ι (q' z))) hpt hon H R V c loss J hH hdeg hag henough
    htan hR hC hLoss hD hgap
  have hbez : s * (m₀ * (m₀ - 1) - (m₀ - F.natDegree) * (m₀ - F.natDegree - 1)) ≤
      s * (m * (m - 1) - (m - F.natDegree) * (m - F.natDegree - 1)) :=
    Nat.mul_le_mul_left s (polar_bezout_mono hbm hm_le)
  change T.card ≤ s * (m₀ * (m₀ - 1) - (m₀ - F.natDegree) * (m₀ - F.natDegree - 1)) + _ at hcap
  unfold sectionPrice
  dsimp only
  rw [hsplit]
  omega

#print axioms sections_le


/-- A guarded fixed-jet level above any previously proved component price.
The minimum retains the old bound, including every failed guard and small degree. -/
def allDegreePrice (low : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (s a h r Cfix ell D n d t W m b ζ Δ : ℕ) : ℕ :=
  min (low n d t W m b)
    (if JetRoom s a h r Cfix ell D n d t ∧
        m * (m - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b then
      max (sectionPrice s a h r Cfix ell D n d t W m b ζ Δ)
        (if b ≤ s * (s - 1) then low n d t W (s * (s - 1)) b else 0)
    else low n d t W m b)

/-- The new level can never weaken its fallback. -/
theorem allDegreePrice_le (low : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (s a h r Cfix ell D n d t W m b ζ Δ : ℕ) :
    allDegreePrice low s a h r Cfix ell D n d t W m b ζ Δ ≤ low n d t W m b :=
  min_le_left _ _

/-- Fixed jets count every section, with no actual-degree exclusion and no extra
characteristic assumption beyond the original logarithmic-cap interface. -/
theorem all_sections_le [Infinite K] [DecidableEq K] {I : Type} [Fintype I]
    {low : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hlow : TwoSurfaceFactorAccounting.NonlinearComponentCap low)
    (dom : I ↪ K) (u v : I → K)
    {s a h r Cfix ell D d t W m : ℕ}
    (Afix Bfix : Fin h → K[X])
    (hheads : Function.Injective (fun i => (Afix i, Bfix i)))
    (Sfix : Fin h → Finset I)
    (hfix_size : ∀ i, (Sfix i).card ≤ Cfix)
    (hfix_deg : ∀ i, (Afix i).natDegree ≤ d ∧ (Bfix i).natDegree ≤ d)
    (hfix_ag : ∀ i, ∀ x ∈ Sfix i,
      (Afix i).eval (dom x) = u x ∧ (Bfix i).eval (dom x) = v x)
    (hfix_enough : ∀ i, t ≤ (Sfix i).card + ell)
    (F : K[X][X][X]) (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → k + j * d ≤ W)
    (hJ : Fintype.card I * d < t ^ 2)
    (hchar : ∀ k : ℕ, 0 < k →
      k ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d)
        F.natDegree → (k : K) ≠ 0)
    (ζ Δ : ℕ) (hζ : ζ < F.natDegree)
    (hcontact : (Fintype.card I - d) * F.natDegree + weight d F - Δ ≤
      ∑ x, receivedOrder F (dom x) (u x) (v x))
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x =>
      (q z).eval (dom x) = u x + z * v x).card) :
    S.card ≤ allDegreePrice low s a h r Cfix ell D (Fintype.card I) d t W m F.natDegree ζ Δ := by
  classical
  have hbase := hlow dom u v F hFirr hb hTot hWt hJ hchar S q hq hF0 hAgree
  unfold allDegreePrice
  refine le_min hbase ?_
  by_cases hg : JetRoom s a h r Cfix ell D (Fintype.card I) d t ∧
      m * (m - 1) ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d)
        F.natDegree
  · rw [ite_eq_left hg]
    obtain ⟨hroom, hcm⟩ := hg
    by_cases hl : ∀ j i, (F.coeff j).coeff i ≠ 0 → i + j ≤ s * (s - 1)
    · have hbz : F.natDegree ≤ s * (s - 1) := by
        have := hl F.natDegree _ (leadingCoeff_ne_zero.mpr
          (leadingCoeff_ne_zero.mpr hFirr.ne_zero))
        omega
      have htz : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → i + j ≤ s * (s - 1) :=
        fun j i k hn => hl j i (fun he => hn (by simp [he]))
      rw [ite_eq_left hbz]
      exact (hlow dom u v F hFirr hb htz hWt hJ hchar S q hq hF0 hAgree).trans
        (le_max_right _ _)
    · push Not at hl
      exact (sections_le dom u v Afix Bfix hheads Sfix hfix_size hfix_deg hfix_ag
        hfix_enough hroom F hFirr hb hTot hWt
        (fun k hk hle => hchar k hk (hle.trans (max_le le_rfl hcm)))
            hl ζ Δ hζ hcontact S q hq hF0 hAgree).trans
        (le_max_left _ _)
  · rw [ite_eq_right hg]
    exact hbase

#print axioms allDegreePrice_le
#print axioms all_sections_le
end ArkLib.ProximityGap.Frontier.ReceivedLineSectionCap
