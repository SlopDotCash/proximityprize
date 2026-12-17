/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StaircaseSource
import ArkLib.Research.ProximityGap.Frontier.FlagTriangularRank

/-! # Layered staircase interpolation

For total jet degree t, retain columns of top exponent at most C t.
The height test ensures that each surviving column obeys the ceilings used
to charge all successive top stages. A nonincreasing weight profile supplies
a local rank bound after translation.
-/
namespace ProximityGap.FlagStaircaseLists

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

noncomputable section
open Polynomial

open StaircaseLists

def source (D L v : ℕ) (W X : ℕ → ℕ) (C : ℕ → ℕ) : ℕ :=
  sumTo (fun t => fastCap3 (min t (X t)) (W t + 1) (C t) * (L - D * t)) (v + 1)

private abbrev JT := JetVariable 3 →₀ ℕ

private def col0 (j : JT) : ℕ := j (some 0)
private def col1 (j : JT) : ℕ := j (some 1)
private def col2 (j : JT) : ℕ := j (some 2)
private def col3 (j : JT) : ℕ := j (some 3)
private def deriv (j : JT) := col1 j + 2 * col2 j + 3 * col3 j
private def total (j : JT) := col0 j + col1 j + col2 j + col3 j
private theorem total_eq (j : JT) : totalJetDegree j = total j := by
  rw [totalJetDegree_eq_sum, Fin.sum_univ_four]
  rfl

private theorem deriv_eq (j : JT) : fullDerivativeJetWeight j = deriv j := by
  simp [fullDerivativeJetWeight, jetDerivativeWeight, Finsupp.weight_eq_sum, Fintype.sum_option,
    Fin.sum_univ_succ, deriv,col1,col2,col3,Nat.mul_comm,Nat.add_assoc]

private theorem col3_eq (j : JT) : j (some (Fin.last 3)) = col3 j := rfl

private def makeExponent (x a b c e : ℕ) : JT :=
  Finsupp.equivFunOnFinite.symm fun
  | none => x
  | some i => ![a,b,c,e] i

private abbrev Slots (D L v : ℕ) (W X : ℕ → ℕ) (C : ℕ → ℕ) :=
  Σ t : Fin (v + 1), CapSlice3 (min t.val (X t.val)) 0 (W t.val + 1) (C t.val) × Fin (L - D * t.val)

private theorem slots_card (D L v : ℕ) (W X : ℕ → ℕ) (C : ℕ → ℕ) (hv : v ≤ 320)
    (hW216 : ∀ t ≤ v, W t + 1 < 216) :
    Fintype.card (Slots D L v W X C) = source D L v W X C := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,card_capSlice3,capBelow3_zero,Nat.sub_zero]
  rw [Fin.sum_univ_eq_sum_range
    (fun t => capBelow3 (min t (X t)) (W t + 1) (C t) * (L - D * t)) (v + 1),
    source, sumTo_eq]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [capBelow3_eq_fast (C t) (by omega) (hW216 t (by omega))]

private def makeColumn {D L v c : ℕ} {W X : ℕ → ℕ} {C H : ℕ → ℕ}
    (hs : check C H v c = true) (hD : 0 < D) (hW : Antitone W) (s : Slots D L v W X C) :
    ↥(cappedExponents D 3 (W 0) (L:ℝ) c v hD) :=
  let t := s.1.val
  let q := s.2.1.val
  let x := s.2.2.val
  ⟨makeExponent x (t - q.1 - q.2.1 - q.2.2) q.1 q.2.1 q.2.2, by
    rw [mem_cappedExponents]
    have hq := s.2.1.property
    have hx := s.2.2.isLt
    have hv := s.1.isLt
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · rw [deriv_eq]
      change s.2.1.val.1 + 2 * s.2.1.val.2.1 + 3 * s.2.1.val.2.2 ≤ W 0
      have := hW (Nat.zero_le t)
      dsimp [t] at this
      omega
    · rw [total_eq]
      change ((x + D * (t - q.1 - q.2.1 - q.2.2 + q.1 + q.2.1 + q.2.2) : ℕ) : ℝ) < L
      have hqt : q.1 + q.2.1 + q.2.2≤t := hq.1.trans (min_le_left _ _)
      rw [show t - q.1 - q.2.1 - q.2.2 + q.1 + q.2.1 + q.2.2=t by omega]
      exact_mod_cast (show x + D * t<L by dsimp [t,x]; omega)
    · rw [col3_eq]
      change s.2.1.val.2.2 ≤ c
      exact hq.2.2.2.trans (check_spec hs (Nat.le_of_lt_succ hv)).1
    · rw [total_eq]
      change t - q.1 - q.2.1 - q.2.2 + q.1 + q.2.1 + q.2.2 ≤ v
      have hqt : q.1 + q.2.1 + q.2.2≤t := hq.1.trans (min_le_left _ _)
      dsimp [t] at hqt ⊢
      omega⟩

private theorem makeColumn_injective {D L v c : ℕ} {W X : ℕ → ℕ} {C H : ℕ → ℕ}
    (hs : check C H v c = true) (hD : 0 < D) (hW : Antitone W) :
    Function.Injective (makeColumn (L := L) (W := W) (X := X) (v := v) (c := c) hs hD hW) := by
  rintro ⟨⟨t,ht⟩,⟨⟨a,b,e⟩,hq⟩,⟨x,hx⟩⟩ ⟨⟨t',ht'⟩,⟨⟨a',b',e'⟩,hq'⟩,⟨x',hx'⟩⟩ he
  have ex := congrArg (fun w => w.val none) he
  have e0 := congrArg (fun w => col0 w.val) he
  have e1 := congrArg (fun w => col1 w.val) he
  have e2 := congrArg (fun w => col2 w.val) he
  have e3 := congrArg (fun w => col3 w.val) he
  change x=x' at ex
  change t - a - b - e=t'-a'-b'-e' at e0
  change a=a' at e1
  change b=b' at e2
  change e=e' at e3
  change a + b + e ≤ min t (X t) ∧ _ at hq
  change a'+b'+e' ≤ min t' (X t') ∧ _ at hq'
  have et : t=t' := by omega
  subst t' a' b' e' x'
  rfl

private theorem column_height {D L v c : ℕ} {W X : ℕ → ℕ} {C H : ℕ → ℕ}
    (hs : check C H v c = true) (hD : 0 < D) (hW : Antitone W) (s : Slots D L v W X C) :
    ∀ i ≤ (makeColumn hs hD hW s).val (some (Fin.last 3)),
      totalJetDegree (makeColumn hs hD hW s).val ≤ H i := by
  intro i hi
  let t := s.1.val
  let q := s.2.1.val
  have hq : q.1 + q.2.1 + q.2.2≤t := s.2.1.property.1.trans (min_le_left _ _)
  change i ≤ q.2.2 at hi
  rw [total_eq]
  change t - q.1 - q.2.1 - q.2.2 + q.1 + q.2.1 + q.2.2 ≤ H i
  rw [show t - q.1 - q.2.1 - q.2.2 + q.1 + q.2.1 + q.2.2=t by omega]
  exact (check_spec hs (Nat.le_of_lt_succ s.1.isLt)).2 i (hi.trans s.2.1.property.2.2.2)

/-- Solve the homogeneous constraints on the clipped, layered support.
Translation and triangular reduction bound each local matrix. -/
theorem certificate {F : Type} [Field F] {D m n A k c v : ℕ} {W X : ℕ → ℕ} {C H : ℕ → ℕ}
    (hD : 0 < D) (hkD : k ≤ D + 1) (dom : Fin n ↪ F) (f : Fin n → F)
    (hv : v ≤ 320) (hW216 : ∀ t ≤ v, W t + 1 < 216) (hW : Antitone W) (hX : Antitone X)
    (hs : check C H v c = true)
    (hsize : n * FlagTriangularThree.fast m W X v < source D (m * A) v W X C) :
    ∃ b, ∃ cert : SymbolicReceivedCurve.Certificate A k 0 v 3 b dom (fun i => Polynomial.C (f i)),
      (∀ u ∈ cert.Q.support, u (some (Fin.last 3)) ≤ c) ∧ Stays cert.Q H 0 := by
  classical
  let S := Slots D (m * A) v W X C
  let J := makeColumn (W:=W) (X:=X) (L:=m * A) hs hD hW
  let cols (j : S) := SourceColumn.ofExponent (J j).val
  let φ := algebraMap (Polynomial F) (RatFunc F)
  have hi : Function.Injective cols := by
    intro a b eq
    apply makeColumn_injective (L:=m * A) (W:=W) (X:=X) hs hD hW
    exact Subtype.ext (by simpa [cols,J] using congrArg SourceColumn.exponent eq)
  have hdeg (j : S) : totalJetDegree (cols j).exponent ≤ v := by
    simpa [cols] using (mem_cappedExponents.mp (J j).property).2.2
  have hy (j : S) : (cols j).y₀ ≤ v := (by
    rw [SourceColumn.totalJetDegree_exponent]
    omega : (cols j).y₀ ≤ totalJetDegree (cols j).exponent).trans (hdeg j)
  have hband (j : S) : WeightedSupportEligible D 3 (W 0) ((m * A:ℕ):ℝ) (cols j).exponent := by
    simpa [cols] using (mem_cappedExponents.mp (J j).property).1.toWeightedSupportEligible
  have hstack : ((supportedLocalConstraintMatrix m (fun i => Polynomial.C (dom i))
      (fun i => Polynomial.C (f i)) cols).map φ).rank ≤ n * FlagTriangularThree.fast m W X v := by
    rw [rank_map_supportedLocalConstraintMatrix, localConstraintMatrix_map]
    apply (Matrix.rank_prod_rows_le_sum _).trans
    calc
      _ ≤ ∑ _ : Fin n, FlagTriangularThree.fast m W X v := by
        apply sum_le_sum
        intro i _
        apply FlagTriangularRank.local_rank m v W X hW hX cols
          (φ (Polynomial.C (dom i))) (φ (Polynomial.C (f i))) hdeg
        · intro j
          simp only [cols, SourceColumn.exponent_ofExponent]
          rw [total_eq,deriv_eq]
          change j.2.1.val.1 + 2 * j.2.1.val.2.1 + 3 * j.2.1.val.2.2 ≤
            W (j.1.val - j.2.1.val.1 - j.2.1.val.2.1 - j.2.1.val.2.2+
              j.2.1.val.1 + j.2.1.val.2.1 + j.2.1.val.2.2)
          have hj := j.2.1.property
          have he : j.1.val - j.2.1.val.1 - j.2.1.val.2.1 - j.2.1.val.2.2+
              j.2.1.val.1 + j.2.1.val.2.1 + j.2.1.val.2.2 = j.1.val := by omega
          rw [he]
          omega
        · intro j
          simp only [cols, SourceColumn.exponent_ofExponent]
          rw [FlagTriangularRank.positive_extract,total_eq]
          change j.2.1.val.1 + j.2.1.val.2.1 + j.2.1.val.2.2 + 0 ≤
            X (j.1.val - j.2.1.val.1 - j.2.1.val.2.1 - j.2.1.val.2.2+
              j.2.1.val.1 + j.2.1.val.2.1 + j.2.1.val.2.2)
          have hj := j.2.1.property
          have he : j.1.val - j.2.1.val.1 - j.2.1.val.2.1 - j.2.1.val.2.2+
              j.2.1.val.1 + j.2.1.val.2.1 + j.2.1.val.2.2 = j.1.val := by omega
          rw [he]
          omega
      _ = _ := by simp
  have hs' : n * FlagTriangularThree.fast m W X v < Fintype.card S := by
    rw [show Fintype.card S = _ from slots_card D (m * A) v W X C hv hW216]
    exact hsize
  obtain ⟨cert, hsupp⟩ := exists_supported_certificate (K := RatFunc F) (A := A) (ℓ := 0) hkD dom
    (fun i => Polynomial.C (f i)) (by intro i; simp) cols hi hy hdeg
    (fun j ↦ weight_differentialWeight_lt_of_weightedSupportEligible
      (show ((m * A:ℕ):ℝ) ≤ ((m * A:ℕ):ℝ) from le_rfl) (hband j)) φ
    (RatFunc.algebraMap_injective F) hstack hs'
  refine ⟨_, cert, ?_, ?_⟩
  · intro u hu
    obtain ⟨j, rfl⟩ := hsupp u hu
    simpa [cols] using (mem_cappedExponents.mp (J j).property).2.1
  · intro u hu
    obtain ⟨j, rfl⟩ := hsupp u hu
    simpa [cols,J] using column_height hs hD hW j

end
end ProximityGap.FlagStaircaseLists

#print axioms ProximityGap.FlagStaircaseLists.certificate
