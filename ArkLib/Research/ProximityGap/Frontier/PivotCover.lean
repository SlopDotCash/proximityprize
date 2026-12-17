/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.CircuitInterior
import Mathlib.LinearAlgebra.Lagrange

/-! # Simultaneous images of families of linear forms

Each pivot gives a family of distinct linear forms in the same word. The
families can be arbitrarily correlated. A collision estimate controls the
sum of the numbers of absent values for a single choice of the word.
-/

open Finset

namespace ProximityGap.Pivot
variable {F V S P : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup V] [Module F V] [Fintype V]

private theorem agree_card (L R : V →ₗ[F] F) (hne : L ≠ R) :
    Fintype.card F * (univ.filter fun x => L x = R x).card ≤ Fintype.card V := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, L y ≠ R y := by
    by_contra! h
    exact hne (LinearMap.ext h)
  let D := L - R
  let K := univ.filter fun x => L x = R x
  have hk (x : K) : D x = 0 := sub_eq_zero.mpr (mem_filter.mp x.property).2
  have hd : D y ≠ 0 := sub_ne_zero.mpr hy
  let f : F × K → V := fun p => (p.2 : V) + p.1 • y
  have hi : Function.Injective f := by
    rintro ⟨a, x⟩ ⟨b, z⟩ he
    change (x : V) + a • y = (z : V) + b • y at he
    have hm := congrArg D he
    simp only [map_add, hk, zero_add, map_smul, smul_eq_mul] at hm
    obtain rfl := mul_right_cancel₀ hd hm
    exact Prod.ext rfl (Subtype.ext (add_right_cancel he))
  simpa only [Fintype.card_prod, Fintype.card_coe, K] using Fintype.card_le_of_injective f hi

private def collisions (s : Finset S) (v : S → F) : ℕ :=
  ((s ×ˢ s).filter fun p => v p.1 = v p.2).card

private theorem average (s : Finset S) (L : S → V →ₗ[F] F)
    (hi : Set.InjOn L s) :
    Fintype.card F * (∑ x, collisions s (fun i => L i x)) ≤
      Fintype.card V * (s.card * Fintype.card F + s.card^2) := by
  classical
  let q := Fintype.card F
  let n := Fintype.card V
  have hswap : (∑ x, collisions s (fun i => L i x)) =
      ∑ p ∈ s ×ˢ s, (univ.filter fun x => L p.1 x = L p.2 x).card := by
    simp only [collisions, card_filter]
    rw [sum_comm]
  rw [hswap, mul_sum]
  calc
    _ ≤ ∑ p ∈ s ×ˢ s, ((if p.1 = p.2 then q*n else 0) + n) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ha, hb⟩ := mem_product.mp hp
      by_cases he : p.1 = p.2
      · rw [ite_eq_left he]
        exact (Nat.mul_le_mul_left q (card_le_univ _)).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right he, zero_add]
        exact agree_card _ _ (fun e => he (hi ha hb e))
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_product, sum_product]
      have hd (i : S) (hi : i ∈ s) : (∑ j ∈ s, if i = j then q*n else 0) = q*n := by
        simp [hi]
      rw [sum_congr rfl hd, sum_const, smul_eq_mul]
      unfold q n
      ring

-- A tangent bound for the number of missing values, with no division.
omit [Field F] in
private theorem miss (s : Finset S) (v : S → F) :
    (Fintype.card F - (s.image v).card) * s.card^2 + Fintype.card F * s.card^2 ≤
      Fintype.card F ^ 2 * collisions s v := by
  classical
  let q := Fintype.card F
  let N := s.card
  let a (z : F) := (s.filter fun i => v i = z).card
  have ht : ∑ z ∈ s.image v, a z = N :=
    (card_eq_sum_card_fiberwise fun i hi => mem_image_of_mem v hi).symm
  have hp : ((s ×ˢ s).filter fun p => v p.1 = v p.2) =
      (s.image v).biUnion fun z =>
        (s.filter fun i => v i = z) ×ˢ (s.filter fun i => v i = z) := by
    ext p
    simp only [mem_filter, mem_product, mem_biUnion, mem_image]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,he⟩
      exact ⟨v p.1, ⟨p.1,h₁,rfl⟩, ⟨h₁,rfl⟩, h₂, he.symm⟩
    · rintro ⟨z,-,⟨h₁,e₁⟩,h₂,e₂⟩
      exact ⟨⟨h₁,h₂⟩, e₁.trans e₂.symm⟩
  have hc : collisions s v = ∑ z ∈ s.image v, (a z)^2 := by
    rw [collisions, hp, card_biUnion]
    · exact sum_congr rfl fun z _ => by rw [card_product, sq]
    · intro z _ w _ h
      apply disjoint_left.mpr
      intro p h₁ h₂
      exact h (((mem_filter.mp (mem_product.mp h₁).1).2).symm.trans
        (mem_filter.mp (mem_product.mp h₂).1).2)
  have he : (∑ z ∈ s.image v, 2*q*N*a z) ≤
      ∑ z ∈ s.image v, (q^2*(a z)^2 + N^2) := by
    refine sum_le_sum fun z _ => ?_
    zify
    nlinarith [sq_nonneg ((q : ℤ) * a z - N)]
  rw [← mul_sum, ht, sum_add_distrib, ← mul_sum, ← hc, sum_const, smul_eq_mul] at he
  have hm := congrArg (· * N^2) (Nat.sub_add_cancel (card_le_univ (s.image v)))
  change (q - (s.image v).card) * N^2 + q*N^2 ≤ q^2 * collisions s v
  change (q - (s.image v).card + (s.image v).card) * N^2 = q*N^2 at hm
  nlinarith only [he, hm]


variable [Fintype P]

/-- Use the same word for all pivots. Only the forms at each individual
pivot must be distinct. -/
theorem simultaneous (s : Finset S) (hs : 0 < s.card) (L : P → S → V →ₗ[F] F)
    (hi : ∀ i, Set.InjOn (L i) s) :
    ∃ x : V, (∑ i, (Fintype.card F - (s.image fun j => L i j x).card)) * s.card ≤
      Fintype.card P * Fintype.card F^2 := by
  classical
  let q := Fintype.card F
  let n := Fintype.card V
  let N := s.card
  let M (i : P) (x : V) := q - (s.image fun j => L i j x).card
  have h (i : P) : (∑ x, M i x) * N ≤ n * q^2 := by
    let C (x : V) := collisions s (fun j => L i j x)
    have hb : (∑ x, (M i x * N^2 + q*N^2)) ≤ ∑ x, q^2 * C x :=
      sum_le_sum fun x _ => miss s (fun j => L i j x)
    rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hb
    have hc : q * (∑ x, C x) ≤ n * (N*q + N^2) := average s (L i) (hi i)
    change (∑ x, M i x) * N^2 + n * (q*N^2) ≤ q^2 * (∑ x, C x) at hb
    apply Nat.le_of_mul_le_mul_right _ hs
    change (∑ x, M i x) * N * N ≤ n * q^2 * N
    nlinarith only [hb, Nat.mul_le_mul_left q hc]
  by_contra! hbad
  have hlt : (∑ _x : V, Fintype.card P * q^2) < ∑ x : V, (∑ i, M i x) * N :=
    sum_lt_sum_of_nonempty univ_nonempty fun x _ => hbad x
  simp only [sum_const, card_univ, smul_eq_mul, ← sum_mul] at hlt
  rw [sum_comm, sum_mul] at hlt
  have hu := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const, card_univ, smul_eq_mul] at hu
  exact (not_lt_of_ge (hu.trans_eq (show Fintype.card P * (n*q^2) =
    Fintype.card V * (Fintype.card P*q^2) by unfold n; ring))) hlt

#print axioms simultaneous
end ProximityGap.Pivot

namespace ProximityGap.Pivot

variable {P : Type} [Fintype P] [Nonempty P]

/-- AM–GM turns the average miss bound into a strict bound on the number of shifts. -/
theorem miss_product (M : P → ℕ) {q N : ℕ} (hq : 0 < q)
    (h : (∑ i, M i) * N ≤ Fintype.card P * q^2)
    (hb : q^(Fintype.card P+1) < N^(Fintype.card P)) :
    q * (∏ i, M i) < q^Fintype.card P := by
  let r := Fintype.card P
  have hr : 0 < r := Fintype.card_pos
  have ham : (∏ i, M i) * r^r ≤ (∑ i, M i)^r := by
    have hr' : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos (α := P)
    have hg := Real.geom_mean_le_arith_mean univ (fun _ : P => (1 : ℝ))
      (fun i => (M i : ℝ)) (fun _ _ => zero_le_one) (by simp)
      (fun i _ => Nat.cast_nonneg (M i))
    simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hg
    have hp : 0 ≤ ∏ i, (M i : ℝ) := prod_nonneg fun i _ => Nat.cast_nonneg (M i)
    have ht := Real.rpow_le_rpow (Real.rpow_nonneg hp _) hg hr'.le
    rw [← Real.rpow_mul hp, inv_mul_cancel₀ hr'.ne', Real.rpow_one,
      Real.rpow_natCast, div_pow, le_div_iff₀ (pow_pos hr' _)] at ht
    unfold r
    exact_mod_cast ht
  have hprod : (∏ i, M i) * N^r ≤ (q^2)^r := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hr r)
    calc
      _ = ((∏ i, M i) * r^r) * N^r := by ac_rfl
      _ ≤ (∑ i, M i)^r * N^r := Nat.mul_le_mul_right _ ham
      _ = ((∑ i, M i) * N)^r := (mul_pow _ _ _).symm
      _ ≤ (r * q^2)^r := Nat.pow_le_pow_left h _
      _ = (q^2)^r * r^r := by rw [mul_pow, mul_comm]
  apply Nat.lt_of_mul_lt_mul_right (a := N^r)
  calc
    _ = q * ((∏ i, M i) * N^r) := mul_assoc _ _ _
    _ ≤ q * (q^2)^r := Nat.mul_le_mul_left q hprod
    _ = q^r * q^(r+1) := by rw [pow_succ q r, sq q, mul_pow]; ac_rfl
    _ < q^r * N^r := Nat.mul_lt_mul_of_pos_left hb (pow_pos hq r)

#print axioms miss_product

end ProximityGap.Pivot

namespace ProximityGap.Pivot

open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {P : Type} [Fintype P]

/-- Independent translates cover the field when the mean number of missed points is below one. -/
theorem exists_cover (A : P → Finset F)
    (h : Fintype.card F * (∏ i, (Fintype.card F - (A i).card)) <
      Fintype.card F ^ Fintype.card P) :
    ∃ b : P → F, ∀ γ : F, ∃ i : P, b i + γ ∈ A i := by
  classical
  let shift (γ : F) : F ↪ F := ⟨fun x => x - γ, sub_left_injective⟩
  let bad (γ : F) : Finset (P → F) :=
    Fintype.piFinset fun i => (univ \ A i).map (shift γ)
  have hlt : (univ.biUnion bad).card < (univ : Finset (P → F)).card := by
    refine lt_of_le_of_lt (card_biUnion_le_card_mul univ bad
      (∏ i, (Fintype.card F - (A i).card)) ?_) ?_
    · intro γ _
      simp only [bad, Fintype.card_piFinset, card_map, card_sdiff_of_subset (subset_univ _),
        card_univ, le_refl]
    · simpa only [card_univ, Fintype.card_fun] using h
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨b, fun γ => ?_⟩
  by_contra! hmiss
  apply hb
  refine mem_biUnion.mpr ⟨γ, mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩
  exact mem_map.mpr ⟨b i + γ, mem_sdiff.mpr ⟨mem_univ _, hmiss i⟩, add_sub_cancel_right _ _⟩

#print axioms exists_cover

end ProximityGap.Pivot

namespace ProximityGap.Pivot

open Code Polynomial Finset
open scoped NNReal

variable {F : Type} [Field F] {h j : ℕ} (x : Fin h ↪ F)

/-- Evaluate the polynomial interpolating a word on the core support at the pivot. -/
noncomputable def interpEval (a : Fin h) (S : Finset (Fin h)) : (Fin h → F) →ₗ[F] F where
  toFun f := (Lagrange.interpolate S x f).eval (x a)
  map_add' f g := by rw [map_add, eval_add]
  map_smul' c f := by rw [map_smul, eval_smul, RingHom.id_apply]

private theorem subset_of_interpEval_eq {a : Fin h} {S T : Finset (Fin h)} (ha : a ∉ S)
    (he : interpEval x a S = interpEval x a T) : S ⊆ T := by
  intro i hi
  by_contra hit
  let f : Fin h → F := fun z => if z = i then 1 else 0
  have hzero : Lagrange.interpolate T x f = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero T x.injective.injOn
      (Lagrange.degree_interpolate_lt f x.injective.injOn) ?_
    intro z hz
    rw [Lagrange.eval_interpolate_at_node f x.injective.injOn hz]
    exact ite_eq_right (show z ≠ i from fun e => hit (e ▸ hz))
  have hp : (Lagrange.interpolate S x f).eval (x a) = 0 := by
    change interpEval x a S f = 0
    rw [he]
    change (Lagrange.interpolate T x f).eval (x a) = 0
    rw [hzero, eval_zero]
  have hs : Lagrange.interpolate S x f = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (insert a (S.erase i)) x.injective.injOn
      ?_ ?_
    · rw [card_insert_of_notMem (fun h => ha (mem_of_mem_erase h)),
        card_erase_add_one hi]
      exact Lagrange.degree_interpolate_lt f x.injective.injOn
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hp
      rw [Lagrange.eval_interpolate_at_node f x.injective.injOn (mem_of_mem_erase hz)]
      exact ite_eq_right (mem_erase.mp hz).1
  have hi' := Lagrange.eval_interpolate_at_node f x.injective.injOn hi
  simp [hs, f] at hi'

/-- Distinct supports away from a pivot give distinct linear forms, even at unequal sizes. -/
theorem interpEval_ne {a : Fin h} {S T : Finset (Fin h)} (ha : a ∉ S) (hb : a ∉ T)
    (hne : S ≠ T) : interpEval x a S ≠ interpEval x a T :=
  fun he => hne (Subset.antisymm (subset_of_interpEval_eq x ha he)
    (subset_of_interpEval_eq x hb he.symm))

/-- A matching prediction gives a witness on the core support and the pivot.
Other reserved sites do not occur in the witness and their values are unrestricted. -/
theorem pivot_event {δ : ℝ≥0} {a : Fin h} {S : Finset (Fin h)}
    {f u v : Fin h → F} {γ : F} (hs : S.card = j) (ha : a ∉ S)
    (hsize : (1-δ) * (Fintype.card (Fin h) : ℝ≥0) ≤ ((j+1 : ℕ) : ℝ≥0))
    (hu : ∀ i ∈ S, u i = f i) (hv : ∀ i ∈ S, v i = 0) (hp : v a = 1)
    (he : interpEval x a S f = u a + γ) :
    mcaEvent (F := F) (ReedSolomon.code x j : Set (Fin h → F)) δ u v γ := by
  refine ⟨insert a S, ?_, ?_, ?_⟩
  · rwa [card_insert_of_notMem ha, hs]
  · let P := Lagrange.interpolate S x f
    have hd : P.degree < j := hs ▸ Lagrange.degree_interpolate_lt f
      (x.injective.injOn (s := (S : Set (Fin h))))
    refine ⟨fun i => P.eval (x i), ReedSolomon.mem_code_iff_eval.mpr
      ⟨P, hd, fun _ => rfl⟩, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [hp, smul_eq_mul, mul_one]
      exact he
    rw [hv i hi, smul_zero, add_zero, hu i hi]
    exact Lagrange.eval_interpolate_at_node f x.injective.injOn hi
  · rintro ⟨_, _, w, hw, hwv⟩
    obtain ⟨P, hd, hP⟩ := ReedSolomon.mem_code_iff_eval.mp hw
    have hz : P = 0 := by
      refine eq_zero_of_degree_lt_of_eval_index_eq_zero S x.injective.injOn
        (by rwa [hs]) ?_
      intro i hi
      exact (hP i).trans ((hwv i (mem_insert_of_mem hi)).2.trans (hv i hi))
    have hone := (hP a).trans ((hwv a (mem_insert_self a S)).2.trans hp)
    simp [hz] at hone

#print axioms interpEval_ne
#print axioms pivot_event

end ProximityGap.Pivot

namespace ProximityGap.Pivot

open Finset Code ProximityPrize WindowPaddedMca
open scoped NNReal ENNReal

variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F] [DecidableEq F]

/-- Reserve r sites and interpolate on j-subsets of the remaining sites.
Every challenge has a detecting support on one common affine line. -/
theorem boundary {h j r : ℕ} [NeZero h] (x : Fin h ↪ F) (hr : 0 < r)
    (hs : j+r ≤ h) (hb : Fintype.card F^(r+1) < ((h-r).choose j)^r)
    {δ : ℝ≥0} (ha : (1-δ)*(Fintype.card (Fin h) : ℝ≥0) ≤ ((j+1 : ℕ) : ℝ≥0)) :
    epsMCA (F := F) (ReedSolomon.code x j : Set (Fin h → F)) δ = 1 := by
  classical
  obtain ⟨R, _, hR⟩ := exists_subset_card_eq
    (show r ≤ (univ : Finset (Fin h)).card by rw [card_univ, Fintype.card_fin]; omega)
  have hc : Fintype.card R = r := (Fintype.card_coe _).trans hR
  let _ : Nonempty R := Fintype.card_pos_iff.mp (by rw [hc]; exact hr)
  let s := (Rᶜ : Finset (Fin h)).powersetCard j
  have hcard : s.card = (h-r).choose j := by
    unfold s
    rw [card_powersetCard, card_compl, Fintype.card_fin, hR]
  have outside (S) (hS : S ∈ s) (i) (hi : i ∈ S) : i ∉ R :=
    mem_compl.mp ((mem_powersetCard.mp hS).1 hi)
  let L (a : R) := interpEval x a.val
  have hinj (a : R) : Set.InjOn (L a) s := by
    intro S hS T hT he
    by_contra hne
    exact interpEval_ne x (S := S) (T := T) (a := a.val) (fun h => outside S hS _ h a.property)
      (fun h => outside T hT _ h a.property) hne he
  obtain ⟨f, hf⟩ := simultaneous s (by rw [hcard]; exact Nat.choose_pos (by omega)) L hinj
  let A (a : R) := s.image fun S => L a S f
  have hm := miss_product (fun a => Fintype.card F - (A a).card) Fintype.card_pos hf
    (by rw [hc, hcard]; exact hb)
  obtain ⟨b, hcov⟩ := exists_cover A hm
  let u (i : Fin h) := if t : i ∈ R then b ⟨i,t⟩ else f i
  let v (i : Fin h) : F := if i ∈ R then 1 else 0
  refine epsMCA_eq_one_of_forall_mcaEvent _ δ (finMapTwoWords u v) ?_
  intro γ
  obtain ⟨a, hmem⟩ := hcov γ
  obtain ⟨S, hS, he⟩ := mem_image.mp hmem
  refine pivot_event x (f := f) (u := u) (v := v) (a := a.val) (S := S)
    (mem_powersetCard.mp hS).2 (fun h => outside S hS _ h a.property) ha ?_ ?_ ?_ ?_
  · exact fun i hi => dite_eq_right (outside S hS i hi)
  · exact fun i hi => ite_eq_right (outside S hS i hi)
  · exact ite_eq_left a.property
  · simp only [u, dite_eq_left a.property]
    exact he

/-- A smooth quotient transfers the covering line across complete fibers
and into every positive interleaving width. -/
theorem lift (D : I ↪ F) [ReedSolomon.Smooth D] {h m j k e r : ℕ}
    (hp : ∃ b : ℕ, h = 2^b) (hm : 0 < m) (hn : Fintype.card I = m*h)
    (hj : 0 < j) (hr : 0 < r) (hs : j+r ≤ h) (lower : (j-1)*m < k) (upper : k ≤ j*m)
    (agree : Fintype.card I ≤ e + (j*m+m))
    (hb : Fintype.card F^(r+1) < ((h-r).choose j)^r)
    (width : ℕ) [NeZero width] :
    epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) e) = 1 := by
  classical
  apply le_antisymm (epsMCA_le_one _ _)
  refine transfer_quotient D hp hm hn hj (by omega) lower upper agree width (fun v => 1 ≤ v)
    (fun h h' => h'.trans h) ?_
  intro _ x δ hδ
  exact (boundary x hr hs hb hδ.le).ge

#print axioms boundary
#print axioms lift
end ProximityGap.Pivot

namespace ProximityGap.Pivot

open Code ProximityPrize
open scoped NNReal ENNReal

variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F] [DecidableEq F]

-- The worst of the four rates uses 64 interpolation sites among 494.
set_option maxRecDepth 8192 in
private theorem pivot_margin :
    (2^256 : ℕ)^19 < ((494 : ℕ).choose 64)^18 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 64 ≤ 494)]
  decide +kernel

private theorem count_mono {n i j : ℕ} (hl : i ≤ j) (hr : i+j ≤ n) :
    n.choose i ≤ n.choose j := by
  have inc {a d : ℕ} (h1 : a ≤ d) (h2 : d ≤ n / 2) : n.choose a ≤ n.choose d := by
    induction d, h1 using Nat.le_induction with
    | base => rfl
    | succ d _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : j ≤ n / 2
  · exact inc hl h
  rw [← Nat.choose_symm (by omega : j ≤ n)]
  exact inc (by omega) (by omega)

/-- Eighteen reserved sites suffice for the entire middle range of quotient
dimensions. There is no averaging over the field or the evaluation domain. -/
theorem quotient_256 (D : I ↪ F) [ReedSolomon.Smooth D] {h m j k e : ℕ}
    (hq : Fintype.card F ≤ 2^256) (hp : ∃ b : ℕ, h = 2^b) (hh : 512 ≤ h)
    (hm : 0 < m) (hn : Fintype.card I = m*h)
    (hl : 64 ≤ j) (hu : j+82 ≤ h) (lower : (j-1)*m < k) (upper : k ≤ j*m)
    (agree : Fintype.card I ≤ e + (j*m+m)) (width : ℕ) [NeZero width] :
    epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) e) = 1 := by
  have hc : (494 : ℕ).choose 64 ≤ (h-18).choose j :=
    (Nat.choose_le_choose _ (by omega : 494 ≤ h-18)).trans (count_mono hl (by omega))
  exact lift D hp hm hn (by omega : 0 < j) (by decide : 0 < (18 : ℕ))
    (by omega) lower upper agree
    (((Nat.pow_le_pow_left hq 19).trans_lt pivot_margin).trans_le
      (Nat.pow_le_pow_left hc 18)) width

/-- Exact dimension, with at least one extra fiber in every detecting support. -/
theorem exact_dimension (D : I ↪ F) [ReedSolomon.Smooth D] {h m j : ℕ}
    (hq : Fintype.card F ≤ 2^256) (hp : ∃ b : ℕ, h = 2^b) (hh : 512 ≤ h)
    (hm : 0 < m) (hn : Fintype.card I = m*h) (hl : 64 ≤ j) (hu : j+82 ≤ h)
    (width : ℕ) [NeZero width] :
    epsMCA (F := F) ((ReedSolomon.code D (j*m) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (Fintype.card I - j*m - m)) = 1 :=
  quotient_256 D hq hp hh hm hn hl hu (Nat.mul_lt_mul_of_pos_right (by omega) hm)
    le_rfl (by omega) width

/-- All challenges fail at the four former strict-majority radii.
The quantifiers include every smooth domain of this size and every positive width. -/
theorem four_rates (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2^30)
    (hq : Fintype.card F ≤ 2^256) (width : ℕ) [NeZero width] :
    let fails (k e : ℕ) := epsMCA (F := F)
      ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width)) (gridPt (ι := I) e) = 1
    fails (2^29) 534773760 ∧ fails (2^28) 803209216 ∧
      fails (2^27) 937426944 ∧ fails (2^26) 1005584384 := by
  have h : Fintype.card I = 2097152*512 := hn.trans (by decide)
  have g : Fintype.card I = 1048576*1024 := hn.trans (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact quotient_256 D (j := 256) hq ⟨9,rfl⟩ le_rfl (by decide) h
      (by decide) (by decide) (by decide) (by decide) (by rw [hn]; decide) width
  · exact quotient_256 D (j := 128) hq ⟨9,rfl⟩ le_rfl (by decide) h
      (by decide) (by decide) (by decide) (by decide) (by rw [hn]; decide) width
  · exact quotient_256 D (j := 64) hq ⟨9,rfl⟩ le_rfl (by decide) h
      (by decide) (by decide) (by decide) (by decide) (by rw [hn]; decide) width
  · exact quotient_256 D (j := 64) hq ⟨10,rfl⟩ (by decide) (by decide) g
      (by decide) (by decide) (by decide) (by decide) (by rw [hn]; decide) width

#print axioms quotient_256
#print axioms four_rates
end ProximityGap.Pivot

namespace ProximityGap.Pivot

open Code ProximityPrize
open scoped NNReal ENNReal

variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F] [DecidableEq F]

/-- Round up to a power of two admitting at least 64 interpolation sites
and 82 omitted sites. The two rate bounds can be asymmetric. -/
theorem interior_256 (D : I ↪ F) [ReedSolomon.Smooth D] {k a b : ℕ}
    (hq : Fintype.card F ≤ 2^256) (ha : 0 < a) (hb : 0 < b)
    (lo : Fintype.card I ≤ a*k) (hi : Fintype.card I ≤ b*(Fintype.card I-k))
    (room : max 512 (max (a*64) (b*82)) ≤ Fintype.card I) (width : ℕ) [NeZero width] :
    let h := 2 ^ Nat.clog 2 (max 512 (max (a*64) (b*82)))
    epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (Fintype.card I - k - Fintype.card I / h)) = 1 := by
  let t := max 512 (max (a*64) (b*82))
  let c := Nat.clog 2 t
  let h := 2^c
  have th : t ≤ h := Nat.le_pow_clog (by decide : 1 < 2) _
  obtain ⟨l,hl⟩ := ReedSolomon.Smooth.h_card_pow2 D
  have cl : c ≤ l := Nat.clog_le_of_le_pow (room.trans_eq hl)
  let m := 2^(l-c)
  have hm : 0 < m := pow_pos (by decide) _
  have hn : Fintype.card I = m*h := by
    rw [hl]
    unfold m h
    rw [← pow_add, Nat.sub_add_cancel cl]
  have ht : 512 ≤ h := (le_max_left _ _).trans th
  have ht' : max (a*64) (b*82) ≤ h := (le_max_right _ _).trans th
  have kl : 64*m ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right m ((le_max_left _ _).trans ht')).trans
      (by rw [mul_comm h m, ← hn]; exact lo)
  have ku : 82*m ≤ Fintype.card I - k := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right m ((le_max_right _ _).trans ht')).trans
      (by rw [mul_comm h m, ← hn]; exact hi)
  let j := (k-1)/m + 1
  have lower : (j-1)*m < k := by
    unfold j
    rw [Nat.add_sub_cancel]
    have := Nat.div_mul_le_self (k-1) m
    omega
  have upper : k ≤ j*m := by
    have := Nat.lt_mul_div_succ (k-1) hm
    rw [Nat.mul_comm m] at this
    unfold j
    omega
  have hjl := Nat.le_of_mul_le_mul_right (kl.trans upper) hm
  have hju : j+82 ≤ h := by
    have hx : k ≤ (h-82)*m := by
      rw [Nat.sub_mul, Nat.mul_comm h m, ← hn]
      omega
    have hy := Nat.lt_of_mul_lt_mul_right (lower.trans_le hx)
    omega
  have he : Fintype.card I / h ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < h)
    exact (Nat.div_mul_le_self _ _).trans_eq hn
  exact quotient_256 D hq ⟨c,rfl⟩ ht hm hn hjl hju lower upper
    (e := Fintype.card I - k - Fintype.card I / h) (by omega) width

#print axioms interior_256
end ProximityGap.Pivot
