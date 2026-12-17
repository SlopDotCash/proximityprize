/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineOccupancyReserve
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineResidualAccounting

/-! # Removing all selected head powers before population accounting

A divisor of minimal value degree preserves every retained section root and
contains none of the heads avoided by those sections. This removes all powers,
not only the distinct head product. The accompanying weight saving is exact.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArkLib.ProximityGap.Frontier.ReceivedLineHeadDeflation
open Polynomial Finset GeneralLinearFactorExtraction SecondPrimeCoordinateWeight
variable {K J Label : Type} [Field K]

/-- Minimal value degree removes all head powers while preserving all section roots.
The indexed ring homomorphisms can be the actual scalar specialization/restriction maps. -/
theorem exists_head_free_divisor (Q : K[X][X][X]) (hQ : Q ≠ 0)
    (heads : J → K[X][X]) (S : Finset Label) (sectionMap : Label → K[X][X][X] →+* K[X])
    (hroot : ∀ z ∈ S, sectionMap z Q = 0)
    (havoid : ∀ z ∈ S, ∀ j, sectionMap z (Polynomial.X - C (heads j)) ≠ 0) :
    ∃ P : K[X][X][X], P ≠ 0 ∧ P ∣ Q ∧
      (∀ z ∈ S, sectionMap z P = 0) ∧ (∀ j, P.eval (heads j) ≠ 0) := by
  let good (l : ℕ) : Prop := ∃ P : K[X][X][X], P ≠ 0 ∧ P ∣ Q ∧
    (∀ z ∈ S, sectionMap z P = 0) ∧ P.natDegree = l
  have hex : ∃ l, good l := ⟨Q.natDegree,Q,hQ,dvd_rfl,hroot,rfl⟩
  obtain ⟨P,hP,hdiv,hrootP,hdeg⟩ := Nat.find_spec hex
  refine ⟨P,hP,hdiv,hrootP,?_⟩
  intro j hz
  obtain ⟨H,hfac⟩ := dvd_iff_isRoot.mpr hz
  have hH : H ≠ 0 := right_ne_zero_of_mul (hfac ▸ hP)
  have hHdiv : H ∣ Q := (hfac ▸ dvd_mul_left H (Polynomial.X - C (heads j))).trans hdiv
  have hroots : ∀ z ∈ S, sectionMap z H = 0 := by
    intro z hz
    have hh := hrootP z hz
    rw [hfac,map_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (havoid z hz j)
  have hsmall : H.natDegree < Nat.find hex := by
    rw [← hdeg,hfac,natDegree_mul (X_sub_C_ne_zero (heads j)) hH,natDegree_X_sub_C]
    omega
  exact Nat.find_min hex hsmall ⟨H,hH,hHdiv,hroots,rfl⟩

/-- Actual scalar sections outside all selected heads admit a head-free divisor
of the interpolant. No root or contact is assumed for a quotient without proof. -/
theorem actual_head_free_divisor {F : Type} [Field F] (φ : F →+* K)
    (Q : K[X][X][X]) (hQ : Q ≠ 0) (heads : J → F[X] × F[X])
    (S : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ S, Q.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (havoid : ∀ z ∈ S, ∀ j, q z ≠ (headPoly φ (heads j)).eval (C (φ z))) :
    ∃ P : K[X][X][X], P ≠ 0 ∧ P ∣ Q ∧
      (∀ z ∈ S, P.eval₂ (evalRingHom (C (φ z))) (q z) = 0) ∧
      (∀ j, P.eval (headPoly φ (heads j)) ≠ 0) := by
  apply exists_head_free_divisor Q hQ (fun j => headPoly φ (heads j)) S
    (fun z => eval₂RingHom (evalRingHom (C (φ z))) (q z)) hroot
  intro z hz j
  change (Polynomial.X - C (headPoly φ (heads j))).eval₂
    (evalRingHom (C (φ z))) (q z) ≠ 0
  simpa only [eval₂_sub,eval₂_X,eval₂_C,coe_evalRingHom,sub_ne_zero] using havoid z hz j

/-- Deflation saves at least `d` weight for each removed value degree. -/
theorem deflated_weight (Q P : K[X][X][X]) (hQ : Q ≠ 0) (hdiv : P ∣ Q) (d W : ℕ)
    (hw : weight d Q ≤ W) : weight d P ≤ W - (Q.natDegree - P.natDegree) * d :=
  ReceivedLineResidualAccounting.divisor_weight_cap Q P hQ hdiv d W hw

open ReceivedLineNewtonLoss ReceivedLineOccupancyGeometry ReceivedLineOccupancyReserve

/-- Once every head is avoided, the reserve uses all heads even for repeated
linear factors and coordinate content. -/
theorem head_free_price {I : Type} [Fintype I] {p : ℕ}
    (P : K[X][X][X]) (hP : P ≠ 0) (dom : I ↪ K) (y : I → K[X])
    (q : Fin p → K[X][X]) (havoid : ∀ j, P.eval (q j) ≠ 0)
    (Cores : Fin p → Finset I) (d e c : ℕ)
    (hq : ∀ j, (q j).natDegree ≤ d) (hc : ∀ j, (Cores j).card = c)
    (hd : ∀ j k, j ≠ k → (Cores j ∩ Cores k).card ≤ d)
    (hag : ∀ j i, i ∈ Cores j → (q j).eval (C (dom i)) = y i)
    (u v L Kc B : ℤ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hK : Kc = (v - u) * (u + v + 1)) (hL : L = 2 * (v - u) * p - Kc)
    (hB : B = Kc * e - ((p : ℤ) * (p - 1 : ℕ) * d - 2 * v * p * c + v * (v + 1) * Fintype.card I))
    (hLp : 0 ≤ L) : P.natDegree * B ≤ price d e L Kc P dom y := by
  have hKp : 0 ≤ Kc := by rw [hK]; exact mul_nonneg (by omega) (by omega)
  have hiPrice (f : K[X][X][X]) (hi : Irreducible f) (ha : ∀ j, f.eval (q j) ≠ 0) :
      f.natDegree * B ≤ price d e L Kc f dom y := by
    by_cases hb : f.natDegree = 0
    · simpa only [hb, Nat.cast_zero, zero_mul] using
      degree_zero_price f hi.ne_zero hb dom y d e L Kc hLp hKp
    obtain ⟨own,hm,hpair,hw⟩ := core_moments Cores c d hc hd
    simp only [Fintype.card_fin] at hm hpair
    have hmeet : (∑ i, own i * order f (C (dom i)) (y i)) ≤ p * coordinateWeight d f := by
      rw [hw]
      have hh := sum_le_sum (s := univ) (fun j _ => core_order_le f (q j) (ha j)
        dom y (Cores j) d (hq j) (hag j))
      simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hh
    have hh := occupancy_charge own (fun i => order f (C (dom i)) (y i)) f.natDegree
      (coordinateWeight d f) d e c p u v huv
      (fun i => irreducible_order_le f hi (by omega) _ _) hm hpair hmeet
    simpa only [price,hL,hK,hB] using hh
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit P hunit =>
    have hb := natDegree_eq_zero_of_isUnit hunit
    simpa only [hb, Nat.cast_zero, zero_mul] using
      degree_zero_price P hP hb dom y d e L Kc hLp hKp
  | mul H f hH hi ih =>
    have hf := hiPrice f hi (fun j => left_ne_zero_of_mul (by simpa only [eval_mul] using havoid j))
    have hh := ih hH (fun j => right_ne_zero_of_mul (by simpa only [eval_mul] using havoid j))
    rw [price_mul d e L Kc f H hi.ne_zero hH,natDegree_mul hi.ne_zero hH,Nat.cast_add]
    nlinarith only [hf,hh]

/-- An actual large nonnegative component also transfers the signed loss cap
to the deflated surface. The quotient's nonnegativity is proved by avoiding sections. -/
theorem deflated_loss_le {F I : Type} [Field F] [Fintype I] [DecidableEq K]
    (φ : F →+* K) (Q f P : K[X][X][X]) (hQ : Q ≠ 0) (hi : Irreducible f)
    (hb : 0 < f.natDegree) (hP : P ∣ Q) {m s : ℕ}
    (hf : WeightedSylvesterDegree.TotalDegreeLe f m)
    (hQt : WeightedSylvesterDegree.TotalDegreeLe Q s)
    (G : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + Q.natDegree * m < G.card)
    (dom : I ↪ K) (a b : I → K) (d e : ℕ)
    (hq : ∀ z ∈ G, (q z).natDegree ≤ d)
    (herr : ∀ z ∈ G, (univ.filter fun i => (q z).eval (dom i) ≠ a i + φ z * b i).card ≤ e)
    (hpos : 0 ≤ ReceivedLineSharedLoss.loss d e f dom a b) :
    ReceivedLineSharedLoss.loss d e P dom a b ≤ ReceivedLineSharedLoss.loss d e Q dom a b := by
  obtain ⟨H,hfac⟩ := hP
  have hHdiv : H ∣ Q := hfac ▸ dvd_mul_left H P
  have hh := ReceivedLineSharedLoss.divisor_nonnegative φ Q f H hQ hi hb hHdiv hf hQt
    G q hroot hlarge dom a b d e hq herr hpos
  rw [hfac,ReceivedLineSharedLoss.loss_mul d e P H (left_ne_zero_of_mul (hfac ▸ hQ))
    (right_ne_zero_of_mul (hfac ▸ hQ))]
  exact le_add_of_nonneg_right hh

#print axioms exists_head_free_divisor
#print axioms actual_head_free_divisor
#print axioms deflated_weight
#print axioms head_free_price
#print axioms deflated_loss_le
end ArkLib.ProximityGap.Frontier.ReceivedLineHeadDeflation
