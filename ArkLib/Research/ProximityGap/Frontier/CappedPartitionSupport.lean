/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TieredSeparantLists

/-! # Capped and truncated partition supports

`PartitionOriginCertificate` and `TieredSeparantLists` work with the whole partition support
`b₁ + 2b₂ + … + d b_d ≤ W`, `x + D(a + b₁ + … + b_d) < L`. This file cuts it down by two
conditions:

* a **cap** `b_d ≤ c` on the exponent of the top jet `Y_d`, and
* a **truncation** `a + b₁ + … + b_d ≤ v` of the total jet degree.

Both conditions only involve the exponents of `Y₀, …, Y_d`, with nonnegative weight on `Y₀` and
none on `X`. The value translations `X ↦ x + X`, `Y₀ ↦ y + Y₀` lower only the exponents of `X` and
`Y₀`, so they preserve the capped support (`translate_mem`), and one origin rank bounds every
site (`rank_le_origin`). The certificate built from that rank remembers its support
(`supported_certificate_of_origin_rank`), so its equation has jet degree at most `v` and degree
at most `c` in `Y_d`. Then at most `c` separant stages have order `d`, and the close list is
bounded by the tiered sum with `c` top-order stages (`close_list_le_tiered_of_top_le`).

A cap `c ≥ ⌊W/d⌋` and a truncation `v` at or above the natural jet cap give back the partition
support.

## Main statements

* `CappedEligible`, `cappedExponents`, `mem_cappedExponents`, `cappedSpace`,
  `mem_cappedSpace_iff`.
* `translate_mem`: the value translations preserve the capped support.
* `rank_le_origin`: every local matrix of the capped support has rank at most the origin rank.
* `supported_certificate_of_origin_rank`: a capped origin rank `r` with `n · r` below the size
  of the capped support gives a certificate of jet degree at most `v` whose equation lies in the
  capped support.
* `close_list_le_tiered_of_top_le`: a constant-curve certificate whose equation has degree at
  most `e` in `Y_d` bounds the close list by `tieredSum n A k (max k (d+1)) ν e d`.
-/

namespace ProximityGap.CappedPartitionSupport

open ReedSolomon ReedSolomon.HiddenDerivative MvPolynomial PolynomialDifferential Polynomial Finset
open TieredSeparantLists

noncomputable section

variable {D d W m : ℕ} {L : ℝ}

/-! ### The capped support -/

/-- A partition-support eligible exponent whose `Y_d` exponent is at most `c` and whose total jet
degree is at most `v`. -/
def CappedEligible (D d W : ℕ) (L : ℝ) (c v : ℕ) (u : JetVariable d →₀ ℕ) : Prop :=
  PartitionSupportEligible D d W L u ∧ u (some (Fin.last d)) ≤ c ∧ totalJetDegree u ≤ v

/-- The finite set of capped eligible exponents, for `0 < D`. -/
def cappedExponents (D d W : ℕ) (L : ℝ) (c v : ℕ) (hD : 0 < D) :
    Finset (JetVariable d →₀ ℕ) :=
  (partitionSupportExponents D d W L hD).filter
    fun u => u (some (Fin.last d)) ≤ c ∧ totalJetDegree u ≤ v

@[simp]
theorem mem_cappedExponents {c v : ℕ} {hD : 0 < D} {u : JetVariable d →₀ ℕ} :
    u ∈ cappedExponents D d W L c v hD ↔ CappedEligible D d W L c v u := by
  simp [cappedExponents, CappedEligible]

/-- The differential polynomials supported on the capped support. -/
def cappedSpace (F : Type*) [CommSemiring F] (D d W : ℕ) (L : ℝ) (c v : ℕ) (hD : 0 < D) :
    Submodule F (DifferentialPolynomial F d) :=
  MvPolynomial.restrictSupport F (↑(cappedExponents D d W L c v hD) : Set (JetVariable d →₀ ℕ))

theorem mem_cappedSpace_iff {F : Type*} [CommSemiring F] {c v : ℕ} {hD : 0 < D}
    {Q : DifferentialPolynomial F d} :
    Q ∈ cappedSpace F D d W L c v hD ↔ ∀ u ∈ Q.support, CappedEligible D d W L c v u := by
  rw [cappedSpace, MvPolynomial.mem_restrictSupport_iff]
  simp only [Set.subset_def, Finset.mem_coe, mem_cappedExponents]

/-- The weight counting the exponent of the top jet `Y_d`. -/
def topWeight (d : ℕ) : JetVariable d → ℕ := fun x => if x = some (Fin.last d) then 1 else 0

theorem weight_topWeight (u : JetVariable d →₀ ℕ) :
    u.weight (topWeight d) = u (some (Fin.last d)) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [topWeight]

/-! ### Translation and the origin rank -/

variable {F : Type} [Field F]

/-- The value translations preserve the capped support. -/
theorem translate_mem {c v : ℕ} (hD : 0 < D) (x y : F) {Q : DifferentialPolynomial F d}
    (hQ : Q ∈ cappedSpace F D d W L c v hD) :
    globalPointTranslation x y Q ∈ cappedSpace F D d W L c v hD := by
  have hel := mem_cappedSpace_iff.mp hQ
  have hP : Q ∈ partitionSupportSpace F D d W L hD :=
    mem_partitionSupportSpace_iff.mpr fun u hu => (hel u hu).1
  have coarse := globalPointTranslation_mem_weightedSupportSpace hD x y
    (partitionSupportSpace_le_weightedSupportSpace hD hP)
  have weighted := globalPointTranslation_mem_restrictWeightAtMost (w := jetDerivativeWeight)
    (Nat.zero_le _) (Nat.zero_le _) x y (a := W)
    (mem_restrictWeightAtMost.mpr fun u hu => (hel u hu).1.1)
  have top := globalPointTranslation_mem_restrictWeightAtMost (w := topWeight d)
    (Nat.zero_le _) (Nat.zero_le _) x y (a := c)
    (mem_restrictWeightAtMost.mpr fun u hu => by rw [weight_topWeight]; exact (hel u hu).2.1)
  have degree := globalPointTranslation_mem_restrictWeightAtMost (w := jetDegreeWeight)
    (Nat.zero_le _) (Nat.zero_le _) x y (a := v)
    (mem_restrictWeightAtMost.mpr fun u hu => (hel u hu).2.2)
  refine mem_cappedSpace_iff.mpr fun u hu =>
    ⟨⟨mem_restrictWeightAtMost.mp weighted u hu, (mem_weightedSupportSpace_iff.mp coarse u hu).2⟩,
      ?_, mem_restrictWeightAtMost.mp degree u hu⟩
  rw [← weight_topWeight]
  exact mem_restrictWeightAtMost.mp top u hu

/-- The local matrix of the capped support at the point `(x, y)`: one column per capped
exponent, holding its low-contact coefficients. -/
def cappedMatrix (m : ℕ) (hD : 0 < D) (c v : ℕ) (x y : F) :
    Matrix (LowContactIndex d m) ↥(cappedExponents D d W L c v hD) F :=
  Matrix.of fun i j =>
    localConstraintCoordinatesAt m x y ((SourceColumn.ofExponent j.val).polynomial) i

private def pointMap (m : ℕ) (hD : 0 < D) (c v : ℕ) (x y : F) :
    cappedSpace F D d W L c v hD →ₗ[F] (LowContactIndex d m → F) :=
  (localConstraintCoordinatesAt m x y).domRestrict _

private theorem rank_eq_finrank (m : ℕ) (hD : 0 < D) (c v : ℕ) (x y : F) :
    (cappedMatrix (d := d) (W := W) (L := L) m hD c v x y).rank =
    Module.finrank F (LinearMap.range (pointMap (d := d) (W := W) (L := L) m hD c v x y)) := by
  let S := cappedExponents D d W L c v hD
  let b := basisRestrictSupport (R := F) (S : Set (JetVariable d →₀ ℕ))
  have eq : cappedMatrix (d := d) (W := W) (L := L) m hD c v x y =
      Matrix.of fun i j => pointMap (d := d) (W := W) (L := L) m hD c v x y (b j) i := by
    ext i j
    change localConstraintCoordinatesAt m x y ((SourceColumn.ofExponent j.val).polynomial) i =
      localConstraintCoordinatesAt m x y (b j).val i
    simp only [SourceColumn.polynomial, SourceColumn.exponent_ofExponent]
    rw [show (b j : DifferentialPolynomial F d) = monomial j.val 1 from
      coe_basisRestrictSupport_apply _ j]
  rw [eq]
  exact Matrix.rank_of_basis _ _

/-- Every local matrix of the capped support has rank at most the origin rank. -/
theorem rank_le_origin (m : ℕ) (hD : 0 < D) (c v : ℕ) (x y : F) :
    (cappedMatrix (d := d) (W := W) (L := L) m hD c v x y).rank ≤
      (cappedMatrix (d := d) (W := W) (L := L) m hD c v (0 : F) 0).rank := by
  rw [rank_eq_finrank, rank_eq_finrank]
  let S := cappedExponents D d W L c v hD
  let b := basisRestrictSupport (R := F) (S : Set (JetVariable d →₀ ℕ))
  let _ : Module.Finite F (cappedSpace F D d W L c v hD) := Module.Finite.of_basis b
  apply Submodule.finrank_mono
  rintro w ⟨Q, rfl⟩
  refine ⟨⟨globalPointTranslation x y Q.val, translate_mem hD x y Q.property⟩, ?_⟩
  ext i
  simp only [pointMap, localConstraintCoordinatesAt, LinearMap.domRestrict_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, unscaledLocalSubstitution_comp_globalPointTranslation, add_zero,
    add_zero]

/-! ### Certificates on the capped support -/

/-- **Capped origin certificate.** If the capped origin matrix has rank at most `r` and
`n · r` is below the size of the capped support, every received word list of degree at most `ℓ`
has a certificate of jet degree at most `v` whose equation lies in the capped support. -/
theorem supported_certificate_of_origin_rank {n A k ℓ r c v : ℕ} (hD : 0 < D)
    (hL : L ≤ (m*A : ℕ)) (hkD : k ≤ D+1) (dom : Fin n ↪ F) (received : Fin n → Polynomial F)
    (hw : ∀ i, (received i).natDegree ≤ ℓ)
    (hr : (cappedMatrix (d := d) (W := W) (L := L) m hD c v (0 : F) 0).rank ≤ r)
    (hs : n*r < (cappedExponents D d W L c v hD).card) :
    ∃ H, ∃ cert : SymbolicReceivedCurve.Certificate A k ℓ v d H dom received,
      ∀ u ∈ cert.Q.support, CappedEligible D d W L c v u := by
  classical
  let S := cappedExponents D d W L c v hD
  let cols (j : S) := SourceColumn.ofExponent j.val
  let φ := algebraMap (Polynomial F) (RatFunc F)
  have hi : Function.Injective cols := fun a b eq => Subtype.ext (by
    simpa [cols] using congrArg SourceColumn.exponent eq)
  have hdeg (j : S) : totalJetDegree (cols j).exponent ≤ v := by
    simpa [cols] using (mem_cappedExponents.mp j.property).2.2
  have hy (j : S) : (cols j).y₀ ≤ v := (by
    rw [SourceColumn.totalJetDegree_exponent]
    omega : (cols j).y₀ ≤ totalJetDegree (cols j).exponent).trans (hdeg j)
  have hband (j : S) : WeightedSupportEligible D d W L (cols j).exponent := by
    simpa [cols] using (mem_cappedExponents.mp j.property).1.toWeightedSupportEligible
  have hmap : (cappedMatrix (d := d) (W := W) (L := L) m hD c v (0 : F) 0).map
      (algebraMap F (RatFunc F)) =
      cappedMatrix (d := d) (W := W) (L := L) m hD c v (0 : RatFunc F) 0 := by
    ext row j
    simp only [Matrix.map_apply, cappedMatrix, Matrix.of_apply, localConstraintCoordinatesAt,
      lowContactCoefficients, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.pi_apply,
      MvPolynomial.lcoeff_apply]
    rw [← MvPolynomial.coeff_map, map_unscaledLocalSubstitution]
    simp [SourceColumn.polynomial]
  have hr' : (cappedMatrix (d := d) (W := W) (L := L) m hD c v (0 : RatFunc F) 0).rank ≤ r := by
    rw [← hmap]
    exact (Matrix.rank_map_le _ _).trans hr
  have hstack : ((supportedLocalConstraintMatrix m (fun i => Polynomial.C (dom i)) received
      cols).map φ).rank ≤ n*r := by
    rw [rank_map_supportedLocalConstraintMatrix, localConstraintMatrix_map]
    apply (Matrix.rank_prod_rows_le_sum _).trans
    calc
      _ ≤ ∑ _ : Fin n, r := by
        apply sum_le_sum
        intro i _
        exact (rank_le_origin (d := d) (W := W) (L := L) m hD c v (φ (Polynomial.C (dom i)))
          (φ (received i))).trans hr'
      _ = _ := by simp
  obtain ⟨cert, hsupp⟩ := exists_supported_certificate (K := RatFunc F) (A := A) hkD dom
    received hw cols hi hy hdeg
    (fun j ↦ weight_differentialWeight_lt_of_weightedSupportEligible hL (hband j)) φ
    (RatFunc.algebraMap_injective F) hstack (by simpa [S] using hs)
  refine ⟨_, cert, fun u hu => ?_⟩
  obtain ⟨j, rfl⟩ := hsupp u hu
  simpa [cols] using mem_cappedExponents.mp j.property

/-! ### The close list -/

open Classical in
/-- A constant-curve certificate whose equation has degree at most `e` in the top jet `Y_d`
bounds the close list by the tiered sum with `e` top-order stages. -/
theorem close_list_le_tiered_of_top_le {n k A d ν H e : ℕ} (domain : Fin n ↪ F)
    (received : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 0 ν d H domain
      (fun i ↦ Polynomial.C (received i)))
    (htop : ∀ u ∈ cert.Q.support, u (some (Fin.last d)) ≤ e)
    (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) (max d ν) < ringChar F) :
    ∃ list : Finset (Polynomial F), (list : Set (Polynomial F)) = closePolynomialSet domain received k A ∧
      (list.card : ℚ) ≤ tieredSum n A k (max k (d + 1)) ν e d := by
  obtain ⟨stages, terminal, list, hchain, hlist, _, hactual⟩ :=
    exists_closePolynomial_list_of_curve_certificate_actualStages domain received cert hkA hchar
  have hweight := (cert.specialization_sound (RingHom.id F) (0 : F)).2.1
  have htop' : jetDegree (MvPolynomial.map (Polynomial.eval₂RingHom (RingHom.id F) 0) cert.Q)
      (Fin.last d) ≤ e := by
    unfold jetDegree
    rw [MvPolynomial.degreeOf_le_iff]
    intro u hu
    exact htop u (MvPolynomial.support_map_subset _ _ hu)
  exact ⟨list, hlist, hactual.trans
    (chain_sum_le_tiered hchain k (max k (d + 1)) hAn ν e hweight htop')⟩

end
end ProximityGap.CappedPartitionSupport

#print axioms ProximityGap.CappedPartitionSupport.translate_mem

#print axioms ProximityGap.CappedPartitionSupport.rank_le_origin

#print axioms ProximityGap.CappedPartitionSupport.supported_certificate_of_origin_rank

#print axioms ProximityGap.CappedPartitionSupport.close_list_le_tiered_of_top_le
