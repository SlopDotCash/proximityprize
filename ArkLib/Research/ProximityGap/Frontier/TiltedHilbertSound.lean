/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CappedPartitionSupport
import ArkLib.Research.ProximityGap.Frontier.CompressedListCertificate

/-! # Tilted third-order partition supports and Taylor-chart contact bridge

Restricts `CappedPartitionSupport` at order `d = 3` by the linear inequality
`2 * u(Y₁) + 5 * u(Y₂) + 8 * u(Y₃) ≤ B`, which is preserved by value translations
`X ↦ x + X, Y₀ ↦ y + Y₀`. Also bridges the resulting `localConstraintCoordinatesAt`
vanishing condition directly into `CompressedListCertificate.common_equation`'s
`taylorChart` contact hypothesis.
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertSound
open ReedSolomon ReedSolomon.HiddenDerivative MvPolynomial PolynomialDifferential Finset
open TieredSeparantLists CappedPartitionSupport ProximityGap.MixedJetDescent

noncomputable section

/-- Tilted derivative weight `2 * i + 5 * j + 8 * r` on order-3 jet exponents. -/
def tiltWeight : JetVariable 3 → ℕ
  | some ⟨1, _⟩ => 2
  | some ⟨2, _⟩ => 5
  | some ⟨3, _⟩ => 8
  | _ => 0

theorem weight_tiltWeight (u : JetVariable 3 →₀ ℕ) :
    u.weight tiltWeight = 2 * u (some 1) + 5 * u (some 2) + 8 * u (some 3) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [Fintype.sum_option, Fin.sum_univ_four]
  simp only [tiltWeight, smul_eq_mul, mul_zero, zero_add]
  change u (some 1) * 2 + u (some 2) * 5 + u (some 3) * 8 = _
  ring

/-- Eligible exponents for the tilted order-3 interpolation support. -/
def TiltedEligible (D W : ℕ) (L : ℝ) (c B v : ℕ) (u : JetVariable 3 →₀ ℕ) : Prop :=
  CappedEligible D 3 W L c v u ∧ u.weight tiltWeight ≤ B

def tiltedExponents (D W : ℕ) (L : ℝ) (c B v : ℕ) (hD : 0 < D) :
    Finset (JetVariable 3 →₀ ℕ) :=
  (cappedExponents D 3 W L c v hD).filter fun u => u.weight tiltWeight ≤ B

@[simp]
theorem mem_tiltedExponents {D W c B v : ℕ} {L : ℝ} {hD : 0 < D} {u : JetVariable 3 →₀ ℕ} :
    u ∈ tiltedExponents D W L c B v hD ↔ TiltedEligible D W L c B v u := by
  simp [tiltedExponents, TiltedEligible]

def tiltedSpace (F : Type*) [CommSemiring F] (D W : ℕ) (L : ℝ) (c B v : ℕ) (hD : 0 < D) :
    Submodule F (DifferentialPolynomial F 3) :=
  MvPolynomial.restrictSupport F (↑(tiltedExponents D W L c B v hD) : Set (JetVariable 3 →₀ ℕ))

theorem mem_tiltedSpace_iff {F : Type*} [CommSemiring F] {D W c B v : ℕ} {L : ℝ} {hD : 0 < D}
    {Q : DifferentialPolynomial F 3} :
    Q ∈ tiltedSpace F D W L c B v hD ↔ ∀ u ∈ Q.support, TiltedEligible D W L c B v u := by
  rw [tiltedSpace, MvPolynomial.mem_restrictSupport_iff]
  simp only [Set.subset_def, Finset.mem_coe, mem_tiltedExponents]

variable {F : Type} [Field F]

/-- Value translations `X ↦ x + X, Y₀ ↦ y + Y₀` preserve the tilted support. -/
theorem translate_mem {D W c B v : ℕ} {L : ℝ} (hD : 0 < D) (x y : F)
    {Q : DifferentialPolynomial F 3} (hQ : Q ∈ tiltedSpace F D W L c B v hD) :
    globalPointTranslation x y Q ∈ tiltedSpace F D W L c B v hD := by
  have hel := mem_tiltedSpace_iff.mp hQ
  have hC : Q ∈ cappedSpace F D 3 W L c v hD :=
    mem_cappedSpace_iff.mpr fun u hu => (hel u hu).1
  have hC' := CappedPartitionSupport.translate_mem hD x y hC
  have hT := globalPointTranslation_mem_restrictWeightAtMost (w := tiltWeight)
    (Nat.zero_le _) (Nat.zero_le _) x y (a := B)
    (mem_restrictWeightAtMost.mpr fun u hu => (hel u hu).2)
  exact mem_tiltedSpace_iff.mpr fun u hu =>
    ⟨mem_cappedSpace_iff.mp hC' u hu, mem_restrictWeightAtMost.mp hT u hu⟩

/-- Local matrix of the tilted support at `(x, y)`. -/
def tiltedMatrix (D W : ℕ) (L : ℝ) (m : ℕ) (hD : 0 < D) (c B v : ℕ) (x y : F) :
    Matrix (LowContactIndex 3 m) ↥(tiltedExponents D W L c B v hD) F :=
  Matrix.of fun i j =>
    localConstraintCoordinatesAt m x y ((SourceColumn.ofExponent j.val).polynomial) i

private def pointMap (D W : ℕ) (L : ℝ) (m : ℕ) (hD : 0 < D) (c B v : ℕ) (x y : F) :
    tiltedSpace F D W L c B v hD →ₗ[F] (LowContactIndex 3 m → F) :=
  (localConstraintCoordinatesAt m x y).domRestrict _

private theorem rank_eq_finrank (D W : ℕ) (L : ℝ) (m : ℕ) (hD : 0 < D) (c B v : ℕ) (x y : F) :
    (tiltedMatrix (F := F) D W L m hD c B v x y).rank =
    Module.finrank F (LinearMap.range (pointMap (F := F) D W L m hD c B v x y)) := by
  let S := tiltedExponents D W L c B v hD
  let b := basisRestrictSupport (R := F) (S : Set (JetVariable 3 →₀ ℕ))
  have eq : tiltedMatrix (F := F) D W L m hD c B v x y =
      Matrix.of fun i j => pointMap (F := F) D W L m hD c B v x y (b j) i := by
    ext i j
    change localConstraintCoordinatesAt m x y ((SourceColumn.ofExponent j.val).polynomial) i =
      localConstraintCoordinatesAt m x y (b j).val i
    simp only [SourceColumn.polynomial, SourceColumn.exponent_ofExponent]
    rw [show (b j : DifferentialPolynomial F 3) = monomial j.val 1 from
      coe_basisRestrictSupport_apply _ j]
  rw [eq]
  exact Matrix.rank_of_basis _ _

/-- Every local matrix of the tilted support has rank at most the origin rank. -/
theorem rank_le_origin (D W : ℕ) (L : ℝ) (m : ℕ) (hD : 0 < D) (c B v : ℕ) (x y : F) :
    (tiltedMatrix (F := F) D W L m hD c B v x y).rank ≤
      (tiltedMatrix (F := F) D W L m hD c B v (0 : F) 0).rank := by
  rw [rank_eq_finrank, rank_eq_finrank]
  let S := tiltedExponents D W L c B v hD
  let b := basisRestrictSupport (R := F) (S : Set (JetVariable 3 →₀ ℕ))
  let _ : Module.Finite F (tiltedSpace F D W L c B v hD) := Module.Finite.of_basis b
  apply Submodule.finrank_mono
  rintro w ⟨Q, rfl⟩
  refine ⟨⟨globalPointTranslation x y Q.val, translate_mem hD x y Q.property⟩, ?_⟩
  ext i
  simp only [pointMap, localConstraintCoordinatesAt, LinearMap.domRestrict_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, unscaledLocalSubstitution_comp_globalPointTranslation, add_zero,
    add_zero]

/-- **Tilted origin certificate:** produces a nonzero `Q ∈ F[X][Y₀, Y₁, Y₂, Y₃]`
with the tilted support and contact multiplicity `m` at every received point. -/
theorem exists_tilted_interpolant {n D W m c B v L : ℕ} {r : ℕ} (hD : 0 < D)
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hr : (tiltedMatrix (F := F) D W (L : ℝ) m hD c B v (0 : F) 0).rank ≤ r)
    (hs : n * r < (tiltedExponents D W (L : ℝ) c B v hD).card) :
    ∃ Q : DifferentialPolynomial F 3, Q ≠ 0 ∧
      (∀ u ∈ Q.support, TiltedEligible D W (L : ℝ) c B v u) ∧
      (∀ i : Fin n, ∀ row : LowContactIndex 3 m,
        localConstraintCoordinatesAt m (dom i) (y i) Q row = 0) := by
  classical
  let S := tiltedExponents D W (L : ℝ) c B v hD
  let M : Matrix (Fin n × LowContactIndex 3 m) ↥S F :=
    Matrix.of fun p j =>
      localConstraintCoordinatesAt m (dom p.1) (y p.1)
        ((SourceColumn.ofExponent j.val).polynomial) p.2
  have hstack : M.rank ≤ n * r := by
    apply (Matrix.rank_prod_rows_le_sum _).trans
    calc
      _ ≤ ∑ _ : Fin n, r := sum_le_sum fun i _ =>
        (rank_le_origin D W (L : ℝ) m hD c B v (dom i) (y i)).trans hr
      _ = _ := by simp
  have hlt : Module.finrank F (LinearMap.range M.mulVecLin) < Module.finrank F (↥S → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact (hstack.trans_lt hs)
  have hker_pos : 0 < Module.finrank F (LinearMap.ker M.mulVecLin) := by
    have := M.mulVecLin.finrank_range_add_finrank_ker
    omega
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨vec, hvec_mem, hvec_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let Q : DifferentialPolynomial F 3 := ∑ j : S, monomial j.val (vec j)
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro hQ
    apply hvec_ne
    funext j
    have := congrArg (MvPolynomial.lcoeff F j.val) hQ
    simp only [Q, map_sum, map_zero, MvPolynomial.lcoeff_apply, coeff_monomial] at this
    rw [sum_eq_single j] at this
    · simpa using this
    · intro k _ hk; rw [ite_eq_right (fun he => hk (Subtype.ext he))]
    · intro h; exact absurd (mem_univ j) h
  · intro u hu
    have := support_sum (s := univ) (f := fun j : S => monomial j.val (vec j)) hu
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp this
    have he : u = j.val := mem_singleton.mp (support_monomial_subset hj)
    subst he; exact mem_tiltedExponents.mp j.property
  · intro i row
    have h0 := congrFun (LinearMap.mem_ker.mp hvec_mem) (i, row)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
      Pi.zero_apply] at h0
    rw [show Q = ∑ j : S, vec j • monomial j.val (1 : F) by
      refine sum_congr rfl fun j _ => ?_
      rw [smul_monomial, smul_eq_mul, mul_one]]
    rw [map_sum, Finset.sum_apply, ← h0]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [SourceColumn.polynomial, SourceColumn.exponent_ofExponent]

/-- Convert `DifferentialPolynomial F 3` into `MvPolynomial (Fin 4) (Polynomial F)`. -/
def toPolyMv : DifferentialPolynomial F 3 →+* MvPolynomial (Fin 4) (Polynomial F) :=
  eval₂Hom (C.comp Polynomial.C)
    (fun v : JetVariable 3 => match v with
      | none => C Polynomial.X
      | some i => X i)

/-- Convert a `JetVariable 3` exponent into its `Fin 4` jet exponent. -/
def splitExp (u : JetVariable 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => u (some i)

theorem toPolyMv_eq_sum (Q : DifferentialPolynomial F 3) :
    toPolyMv Q = ∑ u ∈ Q.support,
      monomial (splitExp u) (Polynomial.C (Q.coeff u) * Polynomial.X ^ u none) := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [monomial_eq, map_mul, map_finsuppProd]
  have hC : toPolyMv (C (Q.coeff u)) = C (Polynomial.C (Q.coeff u)) := by simp [toPolyMv]
  rw [hC]
  have hsplit : u.prod (fun a b => toPolyMv (X a ^ b)) =
      C (Polynomial.X ^ u none) * monomial (splitExp u) (1 : Polynomial F) := by
    have h0 : ∀ a : JetVariable 3,
        toPolyMv (F := F) ((X a : DifferentialPolynomial F 3) ^ 0) = 1 := fun a => by
      simp [toPolyMv]
    rw [Finsupp.prod_fintype u
      (fun a b => toPolyMv (F := F) ((X a : DifferentialPolynomial F 3) ^ b)) h0,
      Fintype.prod_option]
    have hnone :
        toPolyMv (F := F) ((X (none : JetVariable 3) : DifferentialPolynomial F 3) ^ u none) =
        (C (Polynomial.X ^ u none) : MvPolynomial (Fin 4) (Polynomial F)) := by
      rw [map_pow]
      have hx : toPolyMv (F := F) (X (none : JetVariable 3) : DifferentialPolynomial F 3) =
          (C Polynomial.X : MvPolynomial (Fin 4) (Polynomial F)) := eval₂Hom_X' _ _ none
      rw [hx, ← map_pow]
    have hsome : ∀ i : Fin 4,
        toPolyMv (F := F) ((X (some i : JetVariable 3) : DifferentialPolynomial F 3) ^ u (some i)) =
          (X i : MvPolynomial (Fin 4) (Polynomial F)) ^ u (some i) := fun i => by
      rw [map_pow]
      have hx : toPolyMv (F := F) (X (some i : JetVariable 3) : DifferentialPolynomial F 3) =
          (X i : MvPolynomial (Fin 4) (Polynomial F)) := eval₂Hom_X' _ _ (some i)
      rw [hx]
    rw [hnone]
    congr 1
    rw [monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype (splitExp u) (fun i k => (X i : MvPolynomial (Fin 4) (Polynomial F)) ^ k)
        (fun _ => pow_zero _)]
    refine prod_congr rfl fun i _ => ?_
    exact hsome i
  rw [hsplit, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem toPolyMv_ne_zero {Q : DifferentialPolynomial F 3} (hQ : Q ≠ 0) : toPolyMv Q ≠ 0 := by
  classical
  intro h0
  apply hQ
  have hne_s : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he; exact hQ (MvPolynomial.support_eq_empty.mp he)
  obtain ⟨u, hu⟩ := hne_s
  have hc : (toPolyMv Q).coeff (splitExp u) = 0 := by rw [h0]; rfl
  rw [toPolyMv_eq_sum, coeff_sum] at hc
  have hX := congrArg (Polynomial.lcoeff F (u none)) hc
  simp only [map_sum, map_zero, Polynomial.lcoeff_apply] at hX
  rw [sum_eq_single u] at hX
  · rw [coeff_monomial, ite_eq_left rfl, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hX
    exact absurd hX (mem_support_iff.mp hu)
  · intro u' _ hne
    rw [coeff_monomial]
    by_cases heq : splitExp u' = splitExp u
    · rw [ite_eq_left heq]
      have hnd : u' none ≠ u none := by
        intro hn; apply hne; ext x; cases x with
        | none => exact hn
        | some i =>
          have := congrArg (fun e : Fin 4 →₀ ℕ => e i) heq
          simpa [splitExp] using this
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hnd.symm]
    · rw [ite_eq_right heq, Polynomial.coeff_zero]
  · intro h; exact absurd hu h

theorem toPolyMv_bound {D W c B v L : ℕ} {Q : DifferentialPolynomial F 3}
    (hQ : ∀ u ∈ Q.support, TiltedEligible D W (L : ℝ) c B v u) :
    (∀ e ∈ (toPolyMv Q).support,
      ((toPolyMv Q).coeff e).natDegree + (∑ i, e i) * D < L) ∧
    (∀ e ∈ (toPolyMv Q).support, ∑ i : Fin 4, i.val * e i ≤ W) ∧
    (∀ e ∈ (toPolyMv Q).support, ∑ i : Fin 4, e i ≤ v) ∧
    (∀ e ∈ (toPolyMv Q).support, e 3 ≤ c) ∧
    (∀ e ∈ (toPolyMv Q).support, 2 * e 1 + 5 * e 2 + 8 * e 3 ≤ B) := by
  classical
  have hmem : ∀ e ∈ (toPolyMv Q).support, ∃ u ∈ Q.support, splitExp u = e := by
    intro e he
    rw [toPolyMv_eq_sum] at he
    obtain ⟨u, hu, hu'⟩ := mem_biUnion.mp (support_sum he)
    exact ⟨u, hu, (mem_singleton.mp (support_monomial_subset hu')).symm⟩
  have hdeg : ∀ e ∈ (toPolyMv Q).support,
      ((toPolyMv Q).coeff e).natDegree + (∑ i, e i) * D < L := by
    intro e he
    obtain ⟨u0, hu0, hse0⟩ := hmem e he
    have hlt_of : ∀ u ∈ Q.support, splitExp u = e → u none + (∑ i, e i) * D < L := by
      intro u hu hse
      have ht : totalJetDegree u = ∑ i : Fin 4, e i := by
        rw [totalJetDegree_eq_sum, ← hse]
        exact sum_congr rfl fun i _ => by simp [splitExp]
      have hl : (u none + D * totalJetDegree u : ℕ) < L := by
        have := (hQ u hu).1.1.2
        exact_mod_cast (by simpa [differentialWeight] using this :
          ((u none + D * totalJetDegree u : ℕ) : ℝ) < (L : ℝ))
      rw [ht, Nat.mul_comm] at hl; exact hl
    have hpos : 0 < L - (∑ i, e i) * D := by have := hlt_of u0 hu0 hse0; omega
    have hcoeff : ((toPolyMv Q).coeff e).natDegree < L - (∑ i, e i) * D := by
      rw [toPolyMv_eq_sum, coeff_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      change Q.support.sup (fun u =>
        ((monomial (splitExp u)
          (Polynomial.C (Q.coeff u) * Polynomial.X ^ u none)).coeff e).natDegree)
          < L - (∑ i, e i) * D
      rw [Finset.sup_lt_iff hpos]
      intro u hu
      rw [coeff_monomial]
      by_cases heq : splitExp u = e
      · rw [ite_eq_left heq]
        have := hlt_of u hu heq
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)
      · rw [ite_eq_right heq, Polynomial.natDegree_zero]; exact hpos
    omega
  refine ⟨hdeg, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨u, hu, rfl⟩ := hmem e he
    have := (hQ u hu).1.1.1
    change u.weight jetDerivativeWeight ≤ W at this
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [splitExp, Fintype.sum_option, jetDerivativeWeight, smul_eq_mul, mul_comm] using this
  · intro e he; obtain ⟨u, hu, rfl⟩ := hmem e he
    have := (hQ u hu).1.2.2
    rw [totalJetDegree_eq_sum] at this
    simpa [splitExp] using this
  · intro e he; obtain ⟨u, hu, rfl⟩ := hmem e he
    simpa [splitExp] using (hQ u hu).1.2.1
  · intro e he; obtain ⟨u, hu, rfl⟩ := hmem e he
    have := (hQ u hu).2
    rw [weight_tiltWeight] at this
    simpa [splitExp] using this

/-- Bridge `localConstraintCoordinatesAt m x y Q = 0` to `CompressedListCertificate`'s
`taylorChart 3 (X - C x) (C y) (rename Fin.val (toPolyMv Q))` divisibility by `(X - C x)^m`. -/
theorem contact_taylorChart_of_local {m : ℕ} {x y : F} {Q : DifferentialPolynomial F 3}
    (hloc : ∀ row : LowContactIndex 3 m, localConstraintCoordinatesAt m x y Q row = 0) :
    C ((Polynomial.X - Polynomial.C x) ^ m) ∣
      taylorChart 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y)
        (rename Fin.val (toPolyMv Q)) := by
  let ψ : LocalVariable 3 → MvPolynomial ℕ (Polynomial F)
    | none => C (Polynomial.X - Polynomial.C x) -- localT 3
    | some none => C (-(Polynomial.X - Polynomial.C x)) ^ 3 * X 0 -- localE 3
    | some (some j) => X (j.val + 1) -- localY j
  let Ψ : LocalPolynomial F 3 →+* MvPolynomial ℕ (Polynomial F) :=
    eval₂Hom (C.comp Polynomial.C) ψ
  have hcomp : Ψ.comp (unscaledLocalSubstitution 3 x y).toRingHom =
      (taylorChart 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y)).comp
        ((rename Fin.val).toRingHom.comp (toPolyMv (F := F))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
      have h1 : (unscaledLocalSubstitution 3 x y).toRingHom (C a) = C a :=
        AlgHom.commutes (unscaledLocalSubstitution 3 x y) a
      have h2 : toPolyMv (C a) = C (Polynomial.C a) := eval₂Hom_C _ _ a
      rw [h1, h2]
      change eval₂Hom (C.comp Polynomial.C) ψ (C a) =
        eval₂Hom C (taylorSlot 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y))
          (rename Fin.val (C (Polynomial.C a)))
      rw [rename_C, eval₂Hom_C, eval₂Hom_C, RingHom.comp_apply]
    · rintro (_ | i)
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
        have h1 : (unscaledLocalSubstitution 3 x y).toRingHom (X none) = C x + X (localT 3) :=
          unscaledLocalSubstitution_X 3 x y
        have h2 : toPolyMv (X none) = C (Polynomial.X : Polynomial F) := eval₂Hom_X' _ _ none
        rw [h1, h2]
        change eval₂Hom (C.comp Polynomial.C) ψ (C x + X (localT 3)) =
          eval₂Hom C (taylorSlot 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y))
            (rename Fin.val (C Polynomial.X))
        rw [rename_C, map_add, eval₂Hom_C, eval₂Hom_X', eval₂Hom_C, RingHom.comp_apply]
        change C (Polynomial.C x) + C (Polynomial.X - Polynomial.C x) = C Polynomial.X
        rw [← map_add]; congr 1; ring
      · fin_cases i
        · change Ψ ((unscaledLocalSubstitution 3 x y).toRingHom (X (some 0))) =
            taylorChart 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y)
              ((rename Fin.val).toRingHom (toPolyMv (X (some 0))))
          have h1 : (unscaledLocalSubstitution 3 x y).toRingHom (X (some 0)) =
              C y + localCorrection 3 + X (localT 3) * X (localE 3) :=
            unscaledLocalSubstitution_Y_zero 3 x y
          have h2 : toPolyMv (X (some (0 : Fin 4)) : DifferentialPolynomial F 3) = X 0 :=
            eval₂Hom_X' _ _ (some 0)
          rw [h1, h2]
          change eval₂Hom (C.comp Polynomial.C) ψ
            (C y + localCorrection 3 + X (localT 3) * X (localE 3)) =
            eval₂Hom C (taylorSlot 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y))
              (rename Fin.val (X 0))
          rw [rename_X, map_add, map_add, map_mul,
            eval₂Hom_C, eval₂Hom_X', eval₂Hom_X', eval₂Hom_X']
          rw [localCorrection, Fin.sum_univ_three]
          simp only [map_add, map_mul, map_pow, eval₂Hom_X', RingHom.comp_apply,
            taylorSlot, Finset.sum_range_succ, Finset.sum_range_zero,
            Fin.val_zero, Fin.val_one, Fin.val_two,
            localT, localE, localAux, localY, ψ, map_neg, map_one]
          ring
        · change Ψ ((unscaledLocalSubstitution 3 x y).toRingHom (X (some 1))) =
            taylorChart 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y)
              ((rename Fin.val).toRingHom (toPolyMv (X (some 1))))
          have h1 : (unscaledLocalSubstitution 3 x y).toRingHom (X (some 1)) = X (localY 0) :=
            unscaledLocalSubstitution_Y_succ 3 x y 0
          have h2 : toPolyMv (X (some (1 : Fin 4)) : DifferentialPolynomial F 3) = X 1 :=
            eval₂Hom_X' _ _ (some 1)
          rw [h1, h2]
          change eval₂Hom (C.comp Polynomial.C) ψ (X (localY 0)) =
            eval₂Hom C (taylorSlot 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y))
              (rename Fin.val (X 1))
          rw [rename_X, eval₂Hom_X', eval₂Hom_X']; rfl
        · change Ψ ((unscaledLocalSubstitution 3 x y).toRingHom (X (some 2))) =
            taylorChart 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y)
              ((rename Fin.val).toRingHom (toPolyMv (X (some 2))))
          have h1 : (unscaledLocalSubstitution 3 x y).toRingHom (X (some 2)) = X (localY 1) :=
            unscaledLocalSubstitution_Y_succ 3 x y 1
          have h2 : toPolyMv (X (some (2 : Fin 4)) : DifferentialPolynomial F 3) = X 2 :=
            eval₂Hom_X' _ _ (some 2)
          rw [h1, h2]
          change eval₂Hom (C.comp Polynomial.C) ψ (X (localY 1)) =
            eval₂Hom C (taylorSlot 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y))
              (rename Fin.val (X 2))
          rw [rename_X, eval₂Hom_X', eval₂Hom_X']; rfl
        · change Ψ ((unscaledLocalSubstitution 3 x y).toRingHom (X (some 3))) =
            taylorChart 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y)
              ((rename Fin.val).toRingHom (toPolyMv (X (some 3))))
          have h1 : (unscaledLocalSubstitution 3 x y).toRingHom (X (some 3)) = X (localY 2) :=
            unscaledLocalSubstitution_Y_succ 3 x y 2
          have h2 : toPolyMv (X (some (3 : Fin 4)) : DifferentialPolynomial F 3) = X 3 :=
            eval₂Hom_X' _ _ (some 3)
          rw [h1, h2]
          change eval₂Hom (C.comp Polynomial.C) ψ (X (localY 2)) =
            eval₂Hom C (taylorSlot 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y))
              (rename Fin.val (X 3))
          rw [rename_X, eval₂Hom_X', eval₂Hom_X']; rfl
  have hdiv : C ((Polynomial.X - Polynomial.C x) ^ m) ∣
      Ψ (unscaledLocalSubstitution 3 x y Q) := by
    let p := unscaledLocalSubstitution 3 x y Q
    change C ((Polynomial.X - Polynomial.C x) ^ m) ∣ Ψ p
    rw [p.as_sum, map_sum]
    apply Finset.dvd_sum
    intro e he
    have hm_le : m ≤ localContactOrder 3 e := by
      by_contra hlt
      push Not at hlt
      have hz := hloc ⟨e, hlt⟩
      exact (mem_support_iff.mp he) hz
    have hord : localContactOrder 3 e = e none + 3 * e (some none) := by
      rw [localContactOrder, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
        Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_three]
      simp only [localContactWeight, smul_eq_mul, mul_zero, add_zero, mul_one]
      ring
    rw [monomial_eq, map_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fintype.prod_option, Fintype.prod_option]
    have hT : Ψ (X none ^ e none) = C ((Polynomial.X - Polynomial.C x) ^ e none) := by
      rw [map_pow, eval₂Hom_X', ← map_pow]
    have hE : Ψ (X (some none) ^ e (some none)) =
        C ((Polynomial.X - Polynomial.C x) ^ (3 * e (some none))) *
          (C ((-1 : Polynomial F) ^ (3 * e (some none))) * X 0 ^ e (some none)) := by
      rw [map_pow, eval₂Hom_X']
      change (C (-(Polynomial.X - Polynomial.C x)) ^ 3 * X 0) ^ e (some none) = _
      rw [mul_pow, ← pow_mul, show (-(Polynomial.X - Polynomial.C x) : Polynomial F) =
        (-1) * (Polynomial.X - Polynomial.C x) by ring, map_mul, mul_pow, ← map_pow, ← map_pow]
      ring
    rw [hT, hE]
    have hfac : C ((Polynomial.X - Polynomial.C x) ^ e none) *
        (C ((Polynomial.X - Polynomial.C x) ^ (3 * e (some none))) *
          (C ((-1 : Polynomial F) ^ (3 * e (some none))) * X 0 ^ e (some none))) =
        C ((Polynomial.X - Polynomial.C x) ^ localContactOrder 3 e) *
          (C ((-1 : Polynomial F) ^ (3 * e (some none))) * X 0 ^ e (some none)) := by
      rw [hord, pow_add, map_mul, mul_assoc]
    rw [show Ψ (C (p.coeff e)) * (C ((Polynomial.X - Polynomial.C x) ^ e none) *
        (C ((Polynomial.X - Polynomial.C x) ^ (3 * e (some none))) *
          (C ((-1 : Polynomial F) ^ (3 * e (some none))) * X 0 ^ e (some none)) *
          ∏ i : Fin 3, Ψ (X (some (some i)) ^ e (some (some i))))) =
        C ((Polynomial.X - Polynomial.C x) ^ localContactOrder 3 e) *
          (Ψ (C (p.coeff e)) * (C ((-1 : Polynomial F) ^ (3 * e (some none))) *
            X 0 ^ e (some none)) *
            ∏ i : Fin 3, Ψ (X (some (some i)) ^ e (some (some i)))) by
      rw [hord, pow_add, map_mul]; ring]
    exact dvd_mul_of_dvd_left (map_dvd C (pow_dvd_pow _ hm_le)) _
  have hlhs : Ψ (unscaledLocalSubstitution 3 x y Q) =
      taylorChart 3 (Polynomial.X - Polynomial.C x) (Polynomial.C y)
        (rename Fin.val (toPolyMv Q)) := by
    simpa [RingHom.comp_apply] using congrArg (fun φ => φ Q) hcomp
  rwa [hlhs] at hdiv

#print axioms weight_tiltWeight
#print axioms translate_mem
#print axioms rank_le_origin
#print axioms exists_tilted_interpolant
#print axioms toPolyMv_ne_zero
#print axioms toPolyMv_bound
#print axioms contact_taylorChart_of_local
end
end ProximityGap.TiltedHilbertSound
