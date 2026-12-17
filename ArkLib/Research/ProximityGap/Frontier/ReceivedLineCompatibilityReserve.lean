/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSharedLoss
import ArkLib.Research.ProximityGap.Frontier.GeneralLinearFactorExtraction

/-! # A compatibility reserve for arbitrary cofactors

A nonzero restriction pays for disagreements at sites of low contact. Three
noncollinear polynomial sections cannot all agree outside a degree-bounded
root set. Combining these facts forces a weight/loss reserve even for powers
of value-linear factors. No discriminant or characteristic assumption occurs.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineCompatibilityReserve
open Polynomial Finset ReceivedLineNewtonLoss ReceivedLineHeightDiscount
open ReceivedLineCofactorSelection ReceivedLineSurfaceChart ReceivedLineWitnessOrder
open SecondPrimeCoordinateWeight PrimeHDQuadraticDiscriminant
variable {K I : Type} [Field K] [Fintype I]

open Classical in
/-- Specializing the scalar preserves every mixed vanishing condition. -/
lemma specialized_order (P : K[X][X][X]) (z x u v : K)
    (hne : mapBi (evalRingHom z) P ≠ 0) :
    order P (C x) (C u + Polynomial.X * C v) ≤
      order (mapBi (evalRingHom z) P) x (u + z * v) := by
  have hP : P ≠ 0 := by intro h; simp [h, mapBi] at hne
  apply (order_ge_iff _ hne _ _ _).mpr
  have hm := (order_ge_iff P hP (C x) (C u + Polynomial.X * C v) _).mp le_rfl
  have hm' : biMultGE ((evalRingHom z) (C x))
      ((evalRingHom z) (C u + Polynomial.X * C v))
      (mapBi (evalRingHom z) P) (order P (C x) (C u + Polynomial.X * C v)) := by
    intro a b hab
    rw [← mapBi_shift]
    simpa only [mapBi, coeff_map, coe_mapRingHom, map_zero] using
      congrArg (evalRingHom z) (hm a b hab)
  simpa only [coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X] using hm'

open Classical in
/-- The usual witness price retains the missing-contact charge at errors.
In particular, an error at a zero-contact site costs the full value degree. -/
theorem witness_missing_contact (H : K[X][X][X]) (z : K) (q : K[X])
    (he : H.eval₂ (evalRingHom (C z)) q ≠ 0)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ) (hq : q.natDegree ≤ d)
    (herr : (univ.filter fun i => q.eval (dom i) ≠ u i + z * v i).card ≤ e) :
    (∑ i, receivedOrder H (dom i) (u i) (v i)) +
      (∑ i ∈ univ.filter (fun i => q.eval (dom i) ≠ u i + z * v i),
        (H.natDegree - receivedOrder H (dom i) (u i) (v i))) ≤
      weight d H + e * H.natDegree := by
  classical
  let P := H.map Bivariate.swap.toRingHom
  let Pz := mapBi (evalRingHom z) P
  have he' : Pz.eval q ≠ 0 := by
    change (mapBi (evalRingHom z) (H.map Bivariate.swap.toRingHom)).eval q ≠ 0
    rwa [specialize_orient, eval_map]
  have hPz : Pz ≠ 0 := by intro h; simp [h] at he'
  let r := fun i => receivedOrder H (dom i) (u i) (v i)
  let E := univ.filter fun i => q.eval (dom i) ≠ u i + z * v i
  let a := fun i => if i ∈ E then r i - H.natDegree else r i
  have hd : ∀ i, (Polynomial.X - C (dom i)) ^ a i ∣ Pz.eval q := by
    intro i
    have ho : r i ≤ order Pz (dom i) (u i + z * v i) :=
      specialized_order P z (dom i) (u i) (v i) hPz
    by_cases hi : i ∈ E
    · dsimp [a]; rw [ite_eq_left hi]
      exact (pow_dvd_pow _ (Nat.sub_le_sub_right ho H.natDegree |>.trans
        (Nat.sub_le_sub_left (show Pz.natDegree ≤ H.natDegree from
          natDegree_map_le.trans natDegree_map_le) _))).trans
        (off_site Pz hPz q (dom i) (u i + z * v i))
    · have hag : q.eval (dom i) = u i + z * v i := by simpa [E] using hi
      dsimp [a]; rw [ite_eq_right hi]
      exact (pow_dvd_pow _ ho).trans (on_site Pz hPz q (dom i) _ hag)
  have hs := sum_orders_le_natDegree_of_dvd
    (Pz.eval q) he' dom dom.injective a hd
  have hw : (Pz.eval q).natDegree ≤ weight d H :=
    (eval_degree Pz q d hq).trans (coordinateWeight_mapBi _ P d)
  have hi : ∀ i, r i + (if i ∈ E then H.natDegree - r i else 0) =
      a i + (if i ∈ E then H.natDegree else 0) := by
    intro i
    dsimp [a]
    split_ifs <;> omega
  have hh := congrArg (fun f : I → ℕ => ∑ i, f i) (funext hi)
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at hh
  have hf : univ.filter (fun i => i ∈ E) = E := by ext; simp
  rw [hf] at hh
  have hc : E.card * H.natDegree ≤ e * H.natDegree := Nat.mul_le_mul_right _ herr
  change (∑ i, r i) + (∑ i ∈ E, (H.natDegree - r i)) ≤ _
  omega

open Classical in
/-- At an actual disagreement, missing contact consumes signed loss.
A zero-loss cofactor forces every error into its saturated-contact sites. -/
theorem error_contact_le_loss (H : K[X][X][X]) (z : K) (q : K[X])
    (he : H.eval₂ (evalRingHom (C z)) q ≠ 0)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ) (hq : q.natDegree ≤ d)
    (herr : (univ.filter fun i => q.eval (dom i) ≠ u i + z * v i).card ≤ e)
    (i : I) (hi : q.eval (dom i) ≠ u i + z * v i) :
    ((H.natDegree - receivedOrder H (dom i) (u i) (v i) : ℕ) : ℤ) ≤
      ReceivedLineSharedLoss.loss d e H dom u v := by
  have hw := witness_missing_contact H z q he dom u v d e hq herr
  have hs := Finset.single_le_sum
    (s := univ.filter fun x => q.eval (dom x) ≠ u x + z * v x)
    (f := fun x => H.natDegree - receivedOrder H (dom x) (u x) (v x))
    (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ i,hi⟩)
  have hh : (∑ x, receivedOrder H (dom x) (u x) (v x))+
      (H.natDegree - receivedOrder H (dom i) (u i) (v i)) ≤ weight d H + e * H.natDegree := by omega
  have hc : (∑ x, (receivedOrder H (dom x) (u x) (v x) : ℤ))+
      (H.natDegree - receivedOrder H (dom i) (u i) (v i) : ℕ) ≤
        (weight d H : ℤ) + e * H.natDegree := by exact_mod_cast hh
  unfold ReceivedLineSharedLoss.loss
  linarith only [hc]

open Classical in
/-- Saturation also exhausts the allowed error count at every avoiding section.
This conclusion requires positive value degree, and allows repeated factors. -/
theorem zero_loss_error_count (H : K[X][X][X]) (z : K) (q : K[X])
    (he : H.eval₂ (evalRingHom (C z)) q ≠ 0) (hb : 0 < H.natDegree)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ) (hq : q.natDegree ≤ d)
    (herr : (univ.filter fun i => q.eval (dom i) ≠ u i + z * v i).card ≤ e)
    (hzero : ReceivedLineSharedLoss.loss d e H dom u v = 0) :
    (univ.filter fun i => q.eval (dom i) ≠ u i + z * v i).card = e := by
  classical
  let E := univ.filter fun i => q.eval (dom i) ≠ u i + z * v i
  have hh := cofactor_order H z q he dom u v d E.card hq le_rfl
  have hr : (∑ i, receivedOrder H (dom i) (u i) (v i)) = weight d H + e * H.natDegree := by
    unfold ReceivedLineSharedLoss.loss at hzero
    exact_mod_cast (sub_eq_zero.mp hzero).symm
  rw [hr] at hh
  change E.card = e
  change E.card ≤ e at herr
  nlinarith only [hh,herr,hb]

open Classical in
/-- The polynomial detecting noncollinearity of three scalar sections. -/
def determinant (z₀ z₁ z₂ : K) (q₀ q₁ q₂ : K[X]) : K[X] :=
  C (z₁ - z₀) * (q₂ - q₀) - C (z₂ - z₀) * (q₁ - q₀)

open Classical in
/-- Three noncollinear sections have at most `d` common agreement sites. -/
theorem triple_agreement (dom : I ↪ K) (u v : I → K)
    (z : Fin 3 → K) (q : Fin 3 → K[X]) (d : ℕ)
    (hq : ∀ j, (q j).natDegree ≤ d)
    (hn : determinant (z 0) (z 1) (z 2) (q 0) (q 1) (q 2) ≠ 0) :
    (univ.filter fun i => ∀ j, (q j).eval (dom i) = u i + z j * v i).card ≤ d := by
  classical
  let S := univ.filter fun i => ∀ j, (q j).eval (dom i) = u i + z j * v i
  let D := determinant (z 0) (z 1) (z 2) (q 0) (q 1) (q 2)
  have hD : D.natDegree ≤ d := by
    simpa only [D, determinant, max_self] using
      natDegree_sub_le_of_le ((natDegree_C_mul_le (z 1 - z 0) _).trans
      (natDegree_sub_le_of_le (hq 2) (hq 0)))
      ((natDegree_C_mul_le (z 2 - z 0) _).trans (natDegree_sub_le_of_le (hq 1) (hq 0)))
  by_contra! h
  apply hn
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero D
    (f := fun i : S => dom i) (dom.injective.comp Subtype.val_injective)
  · intro i
    have ha := (mem_filter.mp i.property).2
    simp only [D, determinant, eval_sub, eval_mul, eval_C, ha]
    ring
  · simpa only [Fintype.card_coe] using hD.trans_lt h

open Classical in
/-- Root-partition rigidity at zero loss: all sites of unsaturated contact
are common agreements, hence roots of one nonzero degree-`d` polynomial. -/
theorem zero_loss_low_contact_card (H : K[X][X][X])
    (dom : I ↪ K) (u v : I → K) (z : Fin 3 → K) (q : Fin 3 → K[X]) (d e : ℕ)
    (he : ∀ j, H.eval₂ (evalRingHom (C (z j))) (q j) ≠ 0)
    (hq : ∀ j, (q j).natDegree ≤ d)
    (herr : ∀ j, (univ.filter fun i => (q j).eval (dom i) ≠ u i + z j * v i).card ≤ e)
    (hn : determinant (z 0) (z 1) (z 2) (q 0) (q 1) (q 2) ≠ 0)
    (hzero : ReceivedLineSharedLoss.loss d e H dom u v = 0) :
    (univ.filter fun i => receivedOrder H (dom i) (u i) (v i) < H.natDegree).card ≤ d := by
  apply le_trans (Finset.card_le_card (t := univ.filter
    fun i => ∀ j, (q j).eval (dom i) = u i + z j * v i) ?_) (triple_agreement dom u v z q d hq hn)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ i,?_⟩
  intro j
  by_contra hj
  have hh := error_contact_le_loss H (z j) (q j) (he j) dom u v d e (hq j) (herr j) i hj
  rw [hzero] at hh
  have hlt := (mem_filter.mp hi).2
  omega

open Classical in
/-- Every cofactor missed by three noncollinear sections pays this reserve.
The result includes coordinate content and arbitrary repeated factors. -/
theorem triple_reserve (H : K[X][X][X])
    (dom : I ↪ K) (u v : I → K) (z : Fin 3 → K) (q : Fin 3 → K[X]) (d e : ℕ)
    (he : ∀ j, H.eval₂ (evalRingHom (C (z j))) (q j) ≠ 0)
    (hq : ∀ j, (q j).natDegree ≤ d)
    (herr : ∀ j, (univ.filter fun i => (q j).eval (dom i) ≠ u i + z j * v i).card ≤ e)
    (hn : determinant (z 0) (z 1) (z 2) (q 0) (q 1) (q 2) ≠ 0) :
    (H.natDegree : ℤ) * ((Fintype.card I : ℤ) - e - d) ≤
      weight d H + 2 * ReceivedLineSharedLoss.loss d e H dom u v := by
  classical
  let r := fun i => receivedOrder H (dom i) (u i) (v i)
  let M := fun j : Fin 3 => ∑ i ∈ univ.filter
    (fun i => (q j).eval (dom i) ≠ u i + z j * v i), (H.natDegree - r i)
  let A := univ.filter fun i => ∀ j, (q j).eval (dom i) = u i + z j * v i
  have hA : A.card ≤ d := triple_agreement dom u v z q d hq hn
  have hw (j : Fin 3) : (∑ i, r i) + M j ≤ weight d H + e * H.natDegree :=
    witness_missing_contact H (z j) (q j) (he j) dom u v d e (hq j) (herr j)
  have hp (i : I) : H.natDegree ≤ r i +
      (if i ∈ A then H.natDegree else 0) +
      ∑ j : Fin 3, (if (q j).eval (dom i) ≠ u i + z j * v i then H.natDegree - r i else 0) := by
    by_cases hi : i ∈ A
    · simp only [ite_eq_left hi]; omega
    · have hx : ∃ j, (q j).eval (dom i) ≠ u i + z j * v i := by simpa [A] using hi
      obtain ⟨j,hj⟩ := hx
      have hh := single_le_sum (fun k _ => Nat.zero_le
        (if (q k).eval (dom i) ≠ u i + z k * v i then H.natDegree - r i else 0)) (mem_univ j)
      rw [ite_eq_left hj] at hh
      rw [ite_eq_right hi]
      omega
  have hs := sum_le_sum (s := univ) (fun i _ => hp i)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hs
  rw [sum_comm] at hs
  simp only [← sum_filter, sum_const, smul_eq_mul] at hs
  have hf : univ.filter (fun i => i ∈ A) = A := by ext; simp
  rw [hf] at hs
  change Fintype.card I * H.natDegree ≤ (∑ i, r i) + A.card * H.natDegree + ∑ j, M j at hs
  have hb := Nat.mul_le_mul_right H.natDegree hA
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
  change Fintype.card I * H.natDegree ≤ (∑ i, r i) + A.card * H.natDegree +
    (M 0 + (M 1 + M 2)) at hs
  have hc : Fintype.card I * H.natDegree + 2 * (∑ i, r i) ≤
      3 * (weight d H + e * H.natDegree) + d * H.natDegree := by omega
  have hc' : (Fintype.card I : ℤ) * H.natDegree + 2 * (∑ i, (r i : ℤ)) ≤
      3 * ((weight d H : ℤ) + e * H.natDegree) + d * H.natDegree := by exact_mod_cast hc
  unfold ReceivedLineSharedLoss.loss
  change _ ≤ (weight d H : ℤ) + 2 * ((weight d H : ℤ) + e * H.natDegree-∑ i, (r i : ℤ))
  nlinarith only [hc']

open WeightedSylvesterDegree GeneralLinearFactorExtraction SecondPrimeSectionResultant
variable {F : Type} [Field F]

open Classical in
/-- A nonlinear irreducible curve carrying more than its plane degree in
sections supplies a genuinely noncollinear triple. -/
theorem nonlinear_triple (φ : F →+* K) (f : K[X][X][X])
    (hi : Irreducible f) (hb : 2 ≤ f.natDegree) (m : ℕ)
    (ht : TotalDegreeLe f m) (G : Finset F) (q : F → K[X])
    (hr : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : m < G.card) :
    ∃ z : Fin 3 → F, (∀ j, z j ∈ G) ∧
      determinant (φ (z 0)) (φ (z 1)) (φ (z 2)) (q (z 0)) (q (z 1)) (q (z 2)) ≠ 0 := by
  classical
  have hbm : f.natDegree ≤ m := by
    have hh := ht f.natDegree (leadingCoeff_ne_zero.mpr hi.ne_zero)
    omega
  obtain ⟨z₀,h₀,z₁,h₁,hne⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  have hz : φ z₁ - φ z₀ ≠ 0 := sub_ne_zero.mpr (fun h => hne (φ.injective h).symm)
  let slope : K[X] := C (φ z₁ - φ z₀)⁻¹ * (q z₁ - q z₀)
  let intercept := q z₀ - C (φ z₀) * slope
  let L := headFactor (RingHom.id K) (intercept,slope)
  have hLdeg : L.natDegree = 1 := headFactor_natDegree _ _
  have hLne : L ≠ 0 := (headFactor_irreducible _ _).ne_zero
  have hLt : TotalDegreeLe L 1 := by
    intro j hj
    exact (Bivariate.coeff_totalDegree_le L (mem_support_iff.mpr hj)).trans_eq
      (headFactor_totalDegree _ _)
  have hnot : ¬ f ∣ L := by
    intro h
    have hh := natDegree_le_of_dvd h hLne
    omega
  obtain ⟨z₂,h₂,hD⟩ : ∃ z₂ ∈ G,
      determinant (φ z₀) (φ z₁) (φ z₂) (q z₀) (q z₁) (q z₂) ≠ 0 := by
    by_contra! hall
    apply hnot
    apply divides_of_many_sections φ f L hi (by omega) ht hLt G q
    · intro z hzG
      refine ⟨hr z hzG,?_⟩
      have hd := hall z hzG
      have he : q z = intercept + C (φ z) * slope := by
        have hinv : C (φ z₁ - φ z₀)⁻¹ * C (φ z₁ - φ z₀) = (1 : K[X]) := by
          rw [← C_mul, inv_mul_cancel₀ hz, C_1]
        have hc := congrArg (fun p : K[X] => C (φ z₁ - φ z₀)⁻¹ * p) hd
        simp only [determinant, mul_sub, ← mul_assoc, hinv, one_mul, mul_zero] at hc
        dsimp [intercept,slope]
        rw [C_sub] at hc
        linear_combination hc
      simp only [L, headFactor, eval₂_sub, eval₂_X, eval₂_C, coe_evalRingHom]
      simpa only [headPoly, eval_add, eval_mul, eval_C, eval_X, Polynomial.map_id,
        RingHom.id_apply, mul_comm slope] using sub_eq_zero.mpr he
    · rw [hLdeg]
      simpa only [mul_one, one_mul, Nat.add_sub_cancel_left] using hlarge
  exact ⟨![z₀,z₁,z₂], by intro j; fin_cases j <;> assumption, hD⟩

open Classical in
/-- The actual resultant budget supplies three noncollinear sections all
outside the cofactor. Repeated factors of the cofactor are permitted. -/
theorem avoiding_triple (φ : F →+* K) (f H : K[X][X][X])
    (hi : Irreducible f) (hb : 2 ≤ f.natDegree) (hnd : ¬ f ∣ H)
    (m s : ℕ) (ht : TotalDegreeLe f m) (hH : TotalDegreeLe H s)
    (G : Finset F) (q : F → K[X])
    (hr : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + H.natDegree * m - f.natDegree * H.natDegree + m < G.card) :
    ∃ z : Fin 3 → F, (∀ j, z j ∈ G) ∧
      (∀ j, H.eval₂ (evalRingHom (C (φ (z j)))) (q (z j)) ≠ 0) ∧
      determinant (φ (z 0)) (φ (z 1)) (φ (z 2)) (q (z 0)) (q (z 1)) (q (z 2)) ≠ 0 := by
  classical
  let E := G.filter fun z => H.eval₂ (evalRingHom (C (φ z))) (q z) = 0
  let S := G.filter fun z => H.eval₂ (evalRingHom (C (φ z))) (q z) ≠ 0
  have hE : E.card ≤ f.natDegree * s + H.natDegree * m - f.natDegree * H.natDegree := by
    by_contra! h
    exact hnd (divides_of_many_sections φ f H hi (by omega) ht hH E q
      (fun z hz => ⟨hr z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩) h)
  have hpart : E.card + S.card = G.card := G.card_filter_add_card_filter_not _
  obtain ⟨z,hz,hn⟩ := nonlinear_triple φ f hi hb m ht S q
    (fun z hz => hr z (mem_filter.mp hz).1) (by omega)
  exact ⟨z,fun j => (mem_filter.mp (hz j)).1,fun j => (mem_filter.mp (hz j)).2,hn⟩

open Classical in
/-- Unconditional compatibility reserve from actual sections of a nonlinear
irreducible factor. No missing section-selection hypothesis remains. -/
theorem large_family_reserve (φ : F →+* K) (f H : K[X][X][X])
    (hi : Irreducible f) (hb : 2 ≤ f.natDegree) (hnd : ¬ f ∣ H)
    (m s : ℕ) (ht : TotalDegreeLe f m) (hH : TotalDegreeLe H s)
    (G : Finset F) (q : F → K[X])
    (hr : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + H.natDegree * m - f.natDegree * H.natDegree + m < G.card)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ)
    (hq : ∀ z ∈ G, (q z).natDegree ≤ d)
    (herr : ∀ z ∈ G, (univ.filter fun i => (q z).eval (dom i) ≠ u i + φ z * v i).card ≤ e) :
    (H.natDegree : ℤ) * ((Fintype.card I : ℤ) - e - d) ≤
      weight d H + 2 * ReceivedLineSharedLoss.loss d e H dom u v := by
  obtain ⟨z,hz,he,hn⟩ := avoiding_triple φ f H hi hb hnd m s ht hH G q hr hlarge
  exact triple_reserve H dom u v (fun j => φ (z j)) (fun j => q (z j)) d e he
    (fun j => hq _ (hz j)) (fun j => herr _ (hz j)) hn

#print axioms nonlinear_triple
#print axioms avoiding_triple
#print axioms large_family_reserve
#print axioms zero_loss_error_count
#print axioms error_contact_le_loss
#print axioms zero_loss_low_contact_card
#print axioms witness_missing_contact
#print axioms triple_agreement
#print axioms triple_reserve
end ArkLib.ProximityGap.Frontier.ReceivedLineCompatibilityReserve
