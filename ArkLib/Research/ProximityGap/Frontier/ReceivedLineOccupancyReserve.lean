/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineOccupancyGeometry

/-! # A multiplicity-stable integer-occupancy reserve

All but at most one of the distinct polynomial heads avoid an irreducible
factor. Integer occupancy charges its contact, and factorization extends the
charge to arbitrary powers and coordinate content. No characteristic guard
or supply of scalar sections is needed for this reserve.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyReserve
open Polynomial Finset ReceivedLineNewtonLoss ReceivedLineOccupancyGeometry
variable {K I : Type} [Field K] [Fintype I]

/-- At most one distinct polynomial head is contained in an irreducible surface. -/
theorem avoiding_heads {p : ℕ} (P : K[X][X][X]) (hi : Irreducible P)
    (q : Fin p → K[X][X]) (hinj : Function.Injective q) :
    ∃ sel : Fin (p - 1) → Fin p, Function.Injective sel ∧ ∀ j, P.eval (q (sel j)) ≠ 0 := by
  let T := univ.filter fun j => P.eval (q j) = 0
  have hT : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    have hjd : Polynomial.X - C (q j) ∣ P := dvd_iff_isRoot.mpr (mem_filter.mp hj).2
    have hkd : Polynomial.X - C (q k) ∣ P := dvd_iff_isRoot.mpr (mem_filter.mp hk).2
    have ha := (irreducible_X_sub_C (q j)).associated_of_dvd hi hjd
    have hb := (irreducible_X_sub_C (q k)).associated_of_dvd hi hkd
    have he := eq_of_monic_of_associated (monic_X_sub_C (q j)) (monic_X_sub_C (q k))
      (ha.trans hb.symm)
    apply hinj
    have hh := congrArg (fun f : K[X][X][X] => f.coeff 0) he
    simpa using hh
  have hsize : p - 1 ≤ (univ \ T).card := by
    have hh := card_sdiff_add_card_eq_card (subset_univ T)
    simp only [card_univ,Fintype.card_fin] at hh
    omega
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq hsize
  let eqv := S.equivFinOfCardEq hcard
  refine ⟨fun j => (eqv.symm j).val, ?_, ?_⟩
  · intro j k h
    exact eqv.symm.injective (Subtype.ext h)
  · intro j hz
    have hh := (mem_sdiff.mp (hS (eqv.symm j).property)).2
    exact hh (mem_filter.mpr ⟨mem_univ _,hz⟩)

/-- Additive signed price, in coordinate/value orientation. -/
def price (d e : ℕ) (L Kc : ℤ) (P : K[X][X][X]) (dom : I ↪ K) (y : I → K[X]) : ℤ :=
  L * coordinateWeight d P + Kc * ((coordinateWeight d P : ℤ) + e * P.natDegree-
    ∑ i, (order P (C (dom i)) (y i) : ℤ))

lemma price_mul (d e : ℕ) (L Kc : ℤ) (P H : K[X][X][X]) (hP : P ≠ 0) (hH : H ≠ 0)
    (dom : I ↪ K) (y : I → K[X]) :
    price d e L Kc (P * H) dom y = price d e L Kc P dom y + price d e L Kc H dom y := by
  simp only [price,coordinateWeight_mul d P H hP hH,natDegree_mul hP hH,
    order_mul P H hP hH,Nat.cast_add,sum_add_distrib]
  ring

/-- Coordinate content cannot create negative price. -/
theorem degree_zero_price (P : K[X][X][X]) (hP : P ≠ 0) (hb : P.natDegree = 0)
    (dom : I ↪ K) (y : I → K[X]) (d e : ℕ) (L Kc : ℤ) (hL : 0 ≤ L) (hK : 0 ≤ Kc) :
    0 ≤ price d e L Kc P dom y := by
  have hh := weightedLoss_nonneg d P hP (fun i => C (dom i)) y (fun i j hij => by
    rw [← map_sub]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (dom.injective.ne hij))))
  simp only [weightedLoss,hb,Nat.cast_zero,mul_zero,zero_add] at hh
  unfold price
  rw [hb,Nat.cast_zero,mul_zero,add_zero]
  exact add_nonneg (mul_nonneg hL (Int.natCast_nonneg _)) (mul_nonneg hK hh)

/-- All irreducibles pay one common reserve per value degree. -/
theorem irreducible_price {p : ℕ} (P : K[X][X][X]) (hi : Irreducible P)
    (dom : I ↪ K) (y : I → K[X]) (q : Fin p → K[X][X]) (hinj : Function.Injective q)
    (Cores : Fin p → Finset I) (d e c : ℕ)
    (hq : ∀ j, (q j).natDegree ≤ d) (hc : ∀ j, (Cores j).card = c)
    (hd : ∀ j k, j ≠ k → (Cores j ∩ Cores k).card ≤ d)
    (hag : ∀ j i, i ∈ Cores j → (q j).eval (C (dom i)) = y i)
    (u v L Kc B : ℤ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hK : Kc = (v - u) * (u + v + 1)) (hL : L = 2 * (v - u) * (p - 1 : ℕ) - Kc)
    (hB : B = Kc * e - ((p - 1 : ℕ) * (p - 1 - 1 : ℕ) * d -
      2 * v * (p - 1 : ℕ) * c + v * (v + 1) * Fintype.card I))
    (hLp : 0 ≤ L) : P.natDegree * B ≤ price d e L Kc P dom y := by
  have hKp : 0 ≤ Kc := by rw [hK]; exact mul_nonneg (by omega) (by omega)
  by_cases hb : P.natDegree = 0
  · simpa only [hb, Nat.cast_zero, zero_mul] using
      degree_zero_price P hi.ne_zero hb dom y d e L Kc hLp hKp
  obtain ⟨sel,hsel,havoid⟩ := avoiding_heads P hi q hinj
  obtain ⟨own,hm,hpair,hw⟩ := core_moments (fun j => Cores (sel j)) c d
    (fun j => hc (sel j)) (fun j k hjk => hd _ _ (hsel.ne hjk))
  simp only [Fintype.card_fin] at hm hpair
  have hmeet : (∑ i, own i * order P (C (dom i)) (y i)) ≤ (p - 1) * coordinateWeight d P := by
    rw [hw]
    have hh := sum_le_sum (s := univ) (fun j _ => core_order_le P (q (sel j)) (havoid j)
      dom y (Cores (sel j)) d (hq (sel j)) (hag (sel j)))
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hh
  have hh := occupancy_charge own (fun i => order P (C (dom i)) (y i)) P.natDegree
    (coordinateWeight d P) d e c (p - 1) u v huv
    (fun i => irreducible_order_le P hi (by omega) _ _) hm hpair hmeet
  simpa only [price,hL,hK,hB] using hh

/-- A nonlinear irreducible avoids every head. Its stronger reserve uses all
`p` heads, while the uniform cofactor reserve safely discards one. -/
theorem nonlinear_price {p : ℕ} (P : K[X][X][X]) (hi : Irreducible P) (hb : 2 ≤ P.natDegree)
    (dom : I ↪ K) (y : I → K[X]) (q : Fin p → K[X][X])
    (Cores : Fin p → Finset I) (d e c : ℕ)
    (hq : ∀ j, (q j).natDegree ≤ d) (hc : ∀ j, (Cores j).card = c)
    (hd : ∀ j k, j ≠ k → (Cores j ∩ Cores k).card ≤ d)
    (hag : ∀ j i, i ∈ Cores j → (q j).eval (C (dom i)) = y i)
    (u v L Kc B : ℤ) (huv : u ≤ v)
    (hK : Kc = (v - u) * (u + v + 1)) (hL : L = 2 * (v - u) * p - Kc)
    (hB : B = Kc * e - ((p : ℤ) * (p - 1 : ℕ) * d - 2 * v * p * c + v * (v + 1) * Fintype.card I)) :
    P.natDegree * B ≤ price d e L Kc P dom y := by
  have ha (j : Fin p) : P.eval (q j) ≠ 0 := by
    intro hz
    have hh := (irreducible_X_sub_C (q j)).associated_of_dvd hi (dvd_iff_isRoot.mpr hz)
    have hd := natDegree_le_of_dvd hh.symm.dvd (X_sub_C_ne_zero (q j))
    rw [natDegree_X_sub_C] at hd
    omega
  obtain ⟨own,hm,hpair,hw⟩ := core_moments Cores c d hc hd
  simp only [Fintype.card_fin] at hm hpair
  have hmeet : (∑ i, own i * order P (C (dom i)) (y i)) ≤ p * coordinateWeight d P := by
    rw [hw]
    have hh := sum_le_sum (s := univ) (fun j _ => core_order_le P (q j) (ha j)
      dom y (Cores j) d (hq j) (hag j))
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hh
  have hh := occupancy_charge own (fun i => order P (C (dom i)) (y i)) P.natDegree
    (coordinateWeight d P) d e c p u v huv
    (fun i => irreducible_order_le P hi (by omega) _ _) hm hpair hmeet
  simpa only [price,hL,hK,hB] using hh

/-- Factorization preserves the reserve, with every multiplicity and content factor. -/
theorem surface_price {p : ℕ} (P : K[X][X][X]) (hP : P ≠ 0)
    (dom : I ↪ K) (y : I → K[X]) (q : Fin p → K[X][X]) (hinj : Function.Injective q)
    (Cores : Fin p → Finset I) (d e c : ℕ)
    (hq : ∀ j, (q j).natDegree ≤ d) (hc : ∀ j, (Cores j).card = c)
    (hd : ∀ j k, j ≠ k → (Cores j ∩ Cores k).card ≤ d)
    (hag : ∀ j i, i ∈ Cores j → (q j).eval (C (dom i)) = y i)
    (u v L Kc B : ℤ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hK : Kc = (v - u) * (u + v + 1)) (hL : L = 2 * (v - u) * (p - 1 : ℕ) - Kc)
    (hB : B = Kc * e - ((p - 1 : ℕ) * (p - 1 - 1 : ℕ) * d -
      2 * v * (p - 1 : ℕ) * c + v * (v + 1) * Fintype.card I))
    (hLp : 0 ≤ L) : P.natDegree * B ≤ price d e L Kc P dom y := by
  have hKp : 0 ≤ Kc := by rw [hK]; exact mul_nonneg (by omega) (by omega)
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit P hunit =>
    have hb := natDegree_eq_zero_of_isUnit hunit
    simpa only [hb, Nat.cast_zero, zero_mul] using
      degree_zero_price P hP hb dom y d e L Kc hLp hKp
  | mul H f hH hi ih =>
    have hh := irreducible_price f hi dom y q hinj Cores d e c hq hc hd hag
      u v L Kc B hu huv hK hL hB hLp
    have hh' := ih hH
    rw [price_mul d e L Kc f H hi.ne_zero hH,natDegree_mul hi.ne_zero hH,Nat.cast_add]
    nlinarith only [hh,hh']

open SecondPrimeCoordinateWeight ReceivedLineSharedLoss ReceivedLineHeightDiscount
open GeneralLinearFactorExtraction

/-- Rich heads in coordinate/value orientation. -/
def orientedHead {F : Type} [Field F] (φ : F →+* K) (h : F[X] × F[X]) : K[X][X] :=
  Bivariate.swap (headPoly φ h)

lemma orientedHead_degree {F : Type} [Field F] (φ : F →+* K) (h : F[X] × F[X])
    (d : ℕ) (h1 : h.1.natDegree ≤ d) (h2 : h.2.natDegree ≤ d) :
    (orientedHead φ h).natDegree ≤ d := by
  simp only [orientedHead,headPoly,map_add,map_mul,Bivariate.swap_C,Bivariate.swap_Y]
  apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_map_le.trans (natDegree_map_le.trans h1)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (natDegree_map_le.trans h2))

lemma orientedHead_injective {F : Type} [Field F] (φ : F →+* K) :
    Function.Injective (orientedHead φ) := by
  intro h k he
  have hh := Bivariate.swap.injective he
  apply headFactor_injective φ
  exact congrArg (fun q => Polynomial.X - C q) hh

lemma orientedHead_eval {F : Type} [Field F] (φ : F →+* K) (h : F[X] × F[X]) (x : F) :
    (orientedHead φ h).eval (C (φ x)) = C (φ (h.1.eval x)) + Polynomial.X * C (φ (h.2.eval x)) := by
  simp only [orientedHead,headPoly,map_add,map_mul,Bivariate.swap_C,Bivariate.swap_Y,
    eval_add,eval_mul,eval_C,eval_map,eval₂_at_apply]

/-- The actual received-line reserve for arbitrary surfaces and polynomial heads. -/
theorem received_reserve {F : Type} [Field F] {p : ℕ} (φ : F →+* K)
    (P : K[X][X][X]) (hP : P ≠ 0) (dom : I ↪ F) (a b : I → F)
    (heads : Fin p → F[X] × F[X]) (hinj : Function.Injective heads)
    (Cores : Fin p → Finset I) (d e c : ℕ)
    (hq : ∀ j, (heads j).1.natDegree ≤ d ∧ (heads j).2.natDegree ≤ d)
    (hc : ∀ j, (Cores j).card = c)
    (hd : ∀ j k, j ≠ k → (Cores j ∩ Cores k).card ≤ d)
    (hag : ∀ j i, i ∈ Cores j → (heads j).1.eval (dom i) = a i ∧ (heads j).2.eval (dom i) = b i)
    (u v L Kc B : ℤ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hK : Kc = (v - u) * (u + v + 1)) (hL : L = 2 * (v - u) * (p - 1 : ℕ) - Kc)
    (hB : B = Kc * e - ((p - 1 : ℕ) * (p - 1 - 1 : ℕ) * d -
      2 * v * (p - 1 : ℕ) * c + v * (v + 1) * Fintype.card I))
    (hLp : 0 ≤ L) : P.natDegree * B ≤ L * weight d P+
      Kc * ReceivedLineSharedLoss.loss d e P (dom.trans ⟨φ,φ.injective⟩) (φ ∘ a) (φ ∘ b) := by
  have hh := surface_price (P.map Bivariate.swap.toRingHom)
    ((Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hP)
    (dom.trans ⟨φ,φ.injective⟩) (fun i => C (φ (a i)) + Polynomial.X * C (φ (b i)))
    (fun j => orientedHead φ (heads j)) ((orientedHead_injective φ).comp hinj) Cores d e c
    (fun j => orientedHead_degree φ (heads j) d (hq j).1 (hq j).2) hc hd
    (fun j i hi => by
      change (orientedHead φ (heads j)).eval (C (φ (dom i))) = _
      rw [orientedHead_eval, (hag j i hi).1, (hag j i hi).2])
    u v L Kc B hu huv hK hL hB hLp
  have hdeg : (P.map Bivariate.swap.toRingHom).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective Bivariate.swap.injective P
  simpa only [price,ReceivedLineSharedLoss.loss,receivedOrder,hdeg,
    natDegree_map_eq_of_injective Bivariate.swap.injective,Function.comp_apply,
    coordinateWeight,weight,twist] using hh

/-- Every selected factor leaves a charged cofactor, including repeated copies. -/
theorem factor_reserve {F : Type} [Field F] {p : ℕ} (φ : F →+* K)
    (Q f : K[X][X][X]) (hQ : Q ≠ 0) (hdiv : f ∣ Q) (dom : I ↪ F) (a b : I → F)
    (heads : Fin p → F[X] × F[X]) (hinj : Function.Injective heads)
    (Cores : Fin p → Finset I) (d e c : ℕ)
    (hq : ∀ j, (heads j).1.natDegree ≤ d ∧ (heads j).2.natDegree ≤ d)
    (hc : ∀ j, (Cores j).card = c)
    (hd : ∀ j k, j ≠ k → (Cores j ∩ Cores k).card ≤ d)
    (hag : ∀ j i, i ∈ Cores j → (heads j).1.eval (dom i) = a i ∧ (heads j).2.eval (dom i) = b i)
    (u v L Kc B : ℤ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hK : Kc = (v - u) * (u + v + 1)) (hL : L = 2 * (v - u) * (p - 1 : ℕ) - Kc)
    (hB : B = Kc * e - ((p - 1 : ℕ) * (p - 1 - 1 : ℕ) * d -
      2 * v * (p - 1 : ℕ) * c + v * (v + 1) * Fintype.card I))
    (hLp : 0 ≤ L) : L * weight d f+
      Kc * ReceivedLineSharedLoss.loss d e f (dom.trans ⟨φ,φ.injective⟩) (φ ∘ a) (φ ∘ b)+
      (Q.natDegree - f.natDegree : ℕ) * B ≤ L * weight d Q+
      Kc * ReceivedLineSharedLoss.loss d e Q (dom.trans ⟨φ,φ.injective⟩) (φ ∘ a) (φ ∘ b) := by
  obtain ⟨H,rfl⟩ := hdiv
  have hf := left_ne_zero_of_mul hQ
  have hH := right_ne_zero_of_mul hQ
  have hh := received_reserve φ H hH dom a b heads hinj Cores d e c hq hc hd hag
    u v L Kc B hu huv hK hL hB hLp
  rw [weight_mul d f H hf hH,ReceivedLineSharedLoss.loss_mul d e f H hf hH,
    natDegree_mul hf hH,Nat.add_sub_cancel_left,Nat.cast_add]
  linarith only [hh]

/-- An integer weight split converts a joint reserve to a smaller loss cap. -/
theorem split_price (W l b d w k T L Kc B : ℕ) (δ : ℤ)
    (hK : 0 < Kc) (hB : L * d ≤ B) (hW : (l - b) * d + k ≤ W)
    (hw : W - (l - b) * d - k < w) (hk : L * k ≤ (l - b) * (B - L * d))
    (hcharge : (L : ℤ) * w + Kc * δ + (l - b : ℕ) * B ≤ L * W + (Kc : ℤ) * T) :
    δ ≤ (T - (((l - b) * (B - L * d) - L * k) / Kc) : ℕ) := by
  let S := (l - b) * (B - L * d)
  let D := (S - L * k) / Kc
  have he' : (W : ℤ) ≤ w + (l - b : ℕ) * d + k := by
    exact_mod_cast (show W ≤ w + (l - b) * d + k by omega)
  have hm := mul_le_mul_of_nonneg_left he' (Int.natCast_nonneg L)
  have hs : (S : ℤ) = (l - b : ℕ) * ((B : ℤ) - L * d) := by
    have hz : ((B - L * d : ℕ) : ℤ) = (B : ℤ) - L * d := by
      rw [Nat.cast_sub hB,Nat.cast_mul]
    change ((l - b : ℕ) : ℤ) * ((B - L * d : ℕ) : ℤ) = _
    rw [hz]
  have hd : (Kc : ℤ) * D ≤ S - (L : ℤ) * k := by
    have hh := Nat.div_mul_le_self (S - L * k) Kc
    have hz : (Kc : ℤ) * D ≤ (S - L * k : ℕ) := by
      exact_mod_cast (show Kc * D ≤ S - L * k by simpa only [D, Nat.mul_comm] using hh)
    rw [Nat.cast_sub hk,Nat.cast_mul] at hz
    exact hz
  have hh : (Kc : ℤ) * (δ + D) ≤ (Kc : ℤ) * T := by nlinarith only [hcharge,hm,hd,hs]
  have hk' : (0 : ℤ) < Kc := by exact_mod_cast hK
  have hδ := (mul_le_mul_iff_right₀ hk').mp hh
  change δ ≤ (T - D : ℕ)
  omega

#print axioms avoiding_heads
#print axioms irreducible_price
#print axioms nonlinear_price
#print axioms surface_price
#print axioms received_reserve
#print axioms factor_reserve
#print axioms split_price
end ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyReserve
