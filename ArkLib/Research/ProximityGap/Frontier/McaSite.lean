/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaGridDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.Separable

/-! Rationally normalized site orders for the grid discriminant chart. -/
set_option autoImplicit false
namespace ProximityGap.McaSite
noncomputable section
open Polynomial
variable {F E Γ : Type*} [Field F] [Field E] [LinearOrderedCommGroupWithZero Γ]

/-- Local domination forces exactly the polynomial units at the chosen site. -/
theorem dominate (φ : F[X] →+* E) (hi : Function.Injective φ) (y : F) :
    ∃ B : ValuationSubring E, B.valuation (φ (X - C y)) < 1 ∧
      ∀ q : F[X], q.eval y ≠ 0 → B.valuation (φ q) = 1 := by
  let I := RingHom.ker (evalRingHom y)
  have : I.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime I
  have hu : ∀ q : I.primeCompl, IsUnit (φ q) := by
    intro q
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact q.property ((hi (hz.trans (map_zero φ).symm)).symm ▸ I.zero_mem)
  let f : R →+* E := IsLocalization.lift hu
  have hf (q : F[X]) : f (algebraMap F[X] R q) = φ q := IsLocalization.lift_eq hu _
  obtain ⟨B, hB, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : R →+* B := f.codRestrict B.toSubring hB
  have : IsLocalHom g := hlocal
  have key (q : F[X]) : B.valuation (φ q) = 1 ↔ q.eval y ≠ 0 := by
    rw [← hf]
    change B.valuation (g (algebraMap F[X] R q)) = 1 ↔ q.eval y ≠ 0
    rw [← B.valuation_eq_one_iff]
    exact (show IsUnit (g (algebraMap F[X] R q)) ↔ IsUnit (algebraMap F[X] R q) from
      ⟨IsUnit.of_map g _, fun h => h.map g⟩).trans
        (IsLocalization.AtPrime.isUnit_to_map_iff R I q)
  refine ⟨B, ?_, fun q h => (key q).mpr h⟩
  apply lt_of_le_of_ne
  · rw [← hf]
    exact (B.valuation_lt_one_or_eq_one (g _)).elim le_of_lt le_of_eq
  · intro h
    exact (key _).mp h (by simp)

/-- The coefficient map used throughout, including for the split polynomial. -/
def coeffMap (F E : Type*) [Field F] [Field E] [Algebra (RatFunc F) E] : F[X] →+* E :=
  (algebraMap (RatFunc F) E).comp (algebraMap F[X] (RatFunc F))

variable [Algebra (RatFunc F) E]

theorem coeffMap_injective : Function.Injective (coeffMap F E) :=
  (algebraMap (RatFunc F) E).injective.comp (RatFunc.algebraMap_injective F)

private theorem poly_value (v : Valuation E Γ) (y : F)
    (hu : ∀ q : F[X], q.eval y ≠ 0 → v (coeffMap F E q) = 1)
    (q : F[X]) (hq : q ≠ 0) :
    v (coeffMap F E q) = v (coeffMap F E (X - C y)) ^ q.rootMultiplicity y := by
  obtain ⟨f, hf, hn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq y
  rw [dvd_iff_isRoot, IsRoot] at hn
  conv_lhs => rw [hf, map_mul, map_pow, map_mul, map_pow, hu f hn, mul_one]

private theorem powers [Algebra.IsAlgebraic (RatFunc F) E] (v : Valuation E Γ) (y : F)
    (ht : v (coeffMap F E (X - C y)) ≠ 0)
    (hu : ∀ q : F[X], q.eval y ≠ 0 → v (coeffMap F E q) = 1)
    (x : E) (hx : x ≠ 0) :
    ∃ (n : ℕ) (a : ℤ), 0 < n ∧ v x ^ n = v (coeffMap F E (X - C y)) ^ a := by
  obtain ⟨n, r, hn, _, he⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic (RatFunc F) x)
  have hr : r ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at he
    exact pow_ne_zero _ (v.ne_zero_iff.mpr hx) he
  refine ⟨n, (r.num.rootMultiplicity y : ℤ) - r.denom.rootMultiplicity y, hn, ?_⟩
  rw [he, zpow_sub₀ ht, zpow_natCast, zpow_natCast,
    ← poly_value v y hu _ (mt RatFunc.num_eq_zero_iff.mp hr),
    ← poly_value v y hu _ r.denom_ne_zero]
  conv_lhs => rw [← r.num_div_denom, map_div₀, map_div₀]
  rfl

/-- A rational exponent certified by a positive integral power. -/
private def Exponent (t u : Γ) (q : ℚ) : Prop :=
  ∃ (n : ℕ) (a : ℤ), 0 < n ∧ u ^ n = t ^ a ∧ q = (a : ℚ) / n

variable {t u w : Γ} {p q : ℚ}

private theorem Exponent.anti (ht : 0 < t) (ht' : t < 1)
    (hp : Exponent t u p) (hq : Exponent t w q) (h : u ≤ w) : q ≤ p := by
  obtain ⟨n, a, hn, ha, rfl⟩ := hp
  obtain ⟨m, b, hm, hb, rfl⟩ := hq
  have hc : t ^ (a * (m : ℤ)) ≤ t ^ (b * (n : ℤ)) := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← ha, ← hb,
      ← pow_mul, ← pow_mul, Nat.mul_comm m n]
    exact pow_le_pow_left₀ zero_le h _
  rw [div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hn)]
  exact_mod_cast (zpow_le_zpow_iff_right_of_lt_one₀ ht ht').mp hc

private theorem Exponent.mul (ht : 0 < t) (hp : Exponent t u p) (hq : Exponent t w q) :
    Exponent t (u * w) (p + q) := by
  obtain ⟨n, a, hn, ha, rfl⟩ := hp
  obtain ⟨m, b, hm, hb, rfl⟩ := hq
  refine ⟨n*m, a*m + b*n, Nat.mul_pos hn hm, ?_, ?_⟩
  · rw [mul_pow, zpow_add₀ ht.ne', zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      ← ha, ← hb, ← pow_mul, ← pow_mul, Nat.mul_comm m n]
  · push_cast
    have hn' : (n : ℚ) ≠ 0 := by positivity
    have hm' : (m : ℚ) ≠ 0 := by positivity
    field_simp

/-- Normalize a multiplicative valuation by the value t of the parameter.
Only the values of field elements need to be commensurable with t. -/
theorem normalize (v : Valuation E Γ) (ht : 0 < t) (ht' : t < 1)
    (H : ∀ x : E, x ≠ 0 → ∃ (n : ℕ) (a : ℤ), 0 < n ∧ v x ^ n = t ^ a) :
    ∃ ν : AddValuation E (WithTop ℚ),
      (∀ x, v x = t → ν x = ((1 : ℚ) : WithTop ℚ)) ∧
      (∀ x, v x = 1 → ν x = 0) := by
  classical
  have ex (x : E) : ∃ q, x ≠ 0 → Exponent t (v x) q := by
    by_cases hx : x = 0
    · exact ⟨0, fun h => (h hx).elim⟩
    obtain ⟨n, a, hn, he⟩ := H x hx
    exact ⟨_, fun _ => ⟨n, a, hn, he, rfl⟩⟩
  choose r hr using ex
  let f : E → WithTop ℚ := fun x => if x = 0 then ⊤ else ↑(r x)
  have fzero : f 0 = ⊤ := ite_eq_left rfl
  have fin (x : E) (hx : x ≠ 0) : f x = ↑(r x) := ite_eq_right hx
  have unique (x : E) (hx : x ≠ 0) (a : ℚ) (ha : Exponent t (v x) a) : f x = ↑a := by
    rw [fin x hx, WithTop.coe_eq_coe]
    exact le_antisymm (ha.anti ht ht' (hr x hx) le_rfl) ((hr x hx).anti ht ht' ha le_rfl)
  have unit (x : E) (hx : v x = 1) : f x = 0 := by
    rw [← WithTop.coe_zero]
    exact unique x (v.ne_zero_iff.mp (hx ▸ one_ne_zero)) 0
      ⟨1, 0, by decide, by simp [hx], by simp⟩
  have anti (x y : E) (h : v x ≤ v y) : f y ≤ f x := by
    by_cases hx : x = 0
    · simp [hx, fzero]
    have hy := v.ne_zero_iff.mp (lt_of_lt_of_le (lt_of_le_of_ne zero_le
      (v.ne_zero_iff.mpr hx).symm) h).ne'
    rw [fin x hx, fin y hy, WithTop.coe_le_coe]
    exact (hr x hx).anti ht ht' (hr y hy) h
  have add (x y : E) : min (f x) (f y) ≤ f (x+y) := by
    rcases le_max_iff.mp (v.map_add x y) with h|h
    · exact (min_le_left _ _).trans (anti _ _ h)
    · exact (min_le_right _ _).trans (anti _ _ h)
  have mul (x y : E) : f (x*y) = f x + f y := by
    by_cases hx : x = 0
    · simp [hx, fzero]
    by_cases hy : y = 0
    · simp [hy, fzero]
    rw [fin x hx, fin y hy, ← WithTop.coe_add]
    apply unique _ (mul_ne_zero hx hy)
    rw [map_mul]
    exact (hr x hx).mul ht (hr y hy)
  refine ⟨AddValuation.of f fzero (unit 1 (map_one v)) add mul, ?_, unit⟩
  intro x hx
  exact unique x (v.ne_zero_iff.mp (hx ▸ ht.ne')) 1
    ⟨1, 1, by decide, by simp [hx], by simp⟩

/-- Normalized extension to any algebraic extension of the rational function field. -/
theorem exists_site (F E : Type*) [Field F] [Field E] [Algebra (RatFunc F) E]
    [Algebra.IsAlgebraic (RatFunc F) E] (y : F) :
    ∃ ν : AddValuation E (WithTop ℚ),
      ν (coeffMap F E (X - C y)) = ((1 : ℚ) : WithTop ℚ) ∧
      ∀ q : F[X], q.eval y ≠ 0 → ν (coeffMap F E q) = 0 := by
  obtain ⟨B, hb, hu⟩ := dominate (coeffMap F E) coeffMap_injective y
  have h0 : B.valuation (coeffMap F E (X - C y)) ≠ 0 := by
    rw [B.valuation.ne_zero_iff, map_ne_zero_iff _ coeffMap_injective]
    exact X_sub_C_ne_zero _
  obtain ⟨ν, hν, hunit⟩ := normalize B.valuation (lt_of_le_of_ne zero_le h0.symm)
    hb (powers B.valuation y h0 hu)
  exact ⟨ν, hν _ rfl, fun q h => hunit _ (hu q h)⟩

abbrev Ω (F : Type*) [Field F] := AlgebraicClosure (RatFunc F)

/-- Fix a single valuation for every polynomial at y. -/
def site (y : F) : AddValuation (Ω F) (WithTop ℚ) :=
  (exists_site F (Ω F) y).choose

theorem param (y : F) : site y (coeffMap F (Ω F) (X - C y)) = ((1 : ℚ) : WithTop ℚ) :=
  (exists_site F (Ω F) y).choose_spec.1

theorem units (y : F) (q : F[X]) (h : q.eval y ≠ 0) :
    site y (coeffMap F (Ω F) q) = 0 :=
  (exists_site F (Ω F) y).choose_spec.2 q h

theorem restriction (y : F) (q : F[X]) (hq : q ≠ 0) :
    site y (coeffMap F (Ω F) q) = (q.rootMultiplicity y : WithTop ℚ) :=
  McaRootPackets.order_map q hq y _ _ (param y) (units y)

#print axioms exists_site
#print axioms restriction

/-- Orders clipped to [0,1]. Zero roots score one and poles score zero. -/
def score : WithTop ℚ → ℚ
  | ⊤ => 1
  | (r : ℚ) => max 0 (min r 1)

theorem score_lower (r : WithTop ℚ) (h : 0 < score r) : (score r : WithTop ℚ) ≤ r := by
  cases r with
  | top => exact le_top
  | coe r =>
    change 0 < max (0 : ℚ) (min r 1) at h
    change (↑(max (0 : ℚ) (min r 1)) : WithTop ℚ) ≤ ↑r
    rw [WithTop.coe_le_coe, max_eq_right (lt_of_not_ge (fun he => by
      rw [max_eq_left he] at h
      exact lt_irrefl _ h)).le]
    exact min_le_left _ _

theorem split_at (P : F[X][X]) (z : F)
    (hs : (P.map (algebraMap F[X] (RatFunc F))).Separable) :
    ∃ s : Finset (Ω F), P.map (coeffMap F (Ω F)) =
      C (coeffMap F (Ω F) P.leadingCoeff) *
        ∏ a ∈ s, (X - C (a + coeffMap F (Ω F) (C z))) := by
  let φ := coeffMap F (Ω F)
  let Q := P.map φ
  have hQ : Q.Separable := by
    simpa only [Q, φ, coeffMap, Polynomial.map_map] using
      hs.map (f := algebraMap (RatFunc F) (Ω F))
  let s : Finset (Ω F) := ⟨Q.roots, nodup_roots hQ⟩
  let e : Ω F ↪ Ω F := ⟨fun a => a - φ (C z), fun _ _ h => sub_left_inj.mp h⟩
  refine ⟨s.map e, ?_⟩
  have hl : Q.leadingCoeff = φ P.leadingCoeff :=
    leadingCoeff_map_of_injective coeffMap_injective P
  have he := (IsAlgClosed.splits Q).eq_prod_roots
  rw [hl] at he
  rw [Finset.prod_map]
  have shift (x : Ω F) : e x + coeffMap F (Ω F) (C z) = x := sub_add_cancel _ _
  simp_rw [shift]
  exact he

/-- The splitting condition is separability over F(X), independent of the site.
Primitivity alone would not exclude repeated roots. -/
def chart (P : F[X][X]) (y z : F)
    (hs : (P.map (algebraMap F[X] (RatFunc F))).Separable) :
    McaGridDiscriminant.Chart P y z (Ω F) where
  φ := coeffMap F (Ω F)
  ν := site y
  param := param y
  units := units y
  roots := (split_at P z hs).choose
  split := (split_at P z hs).choose_spec
  x := fun a => score (site y a)
  lower := fun a _ => score_lower (site y a)

theorem chart_order [Infinite F] (P : F[X][X]) (y z : F)
    (hs : (P.map (algebraMap F[X] (RatFunc F))).Separable) (hd : 0 < P.natDegree) :
    (chart P y z hs).pairs ≤ (P.discr.rootMultiplicity y : ℚ) :=
  (chart P y z hs).order hd


/-- No assumption that the denominator is a unit at the site. -/
theorem fraction (y : F) (r : RatFunc F) (hr : r ≠ 0) :
    site y (algebraMap (RatFunc F) (Ω F) r) =
      (↑((r.num.rootMultiplicity y : ℚ) - (r.denom.rootMultiplicity y : ℚ)) : WithTop ℚ) := by
  conv_lhs => rw [← r.num_div_denom, map_div₀, AddValuation.map_div]
  change site y (coeffMap F (Ω F) r.num) - site y (coeffMap F (Ω F) r.denom) = _
  rw [restriction _ _ (mt RatFunc.num_eq_zero_iff.mp hr), restriction _ _ r.denom_ne_zero,
    ← WithTop.coe_natCast, ← WithTop.coe_natCast]
  rfl

/-- Use the fixed-size resultant before removing derivative padding, so a
drop in derivative degree, including in positive characteristic, is harmless. -/
theorem separable_of_discr (P : F[X][X]) (hd : 0 < P.natDegree) (h : P.discr ≠ 0) :
    (P.map (algebraMap F[X] (RatFunc F))).Separable := by
  let ι := algebraMap F[X] (RatFunc F)
  let Q := P.map ι
  have inj : Function.Injective ι := RatFunc.algebraMap_injective F
  have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)
  have hn : Q.natDegree = P.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero ι ((map_ne_zero_iff _ inj).mpr hl)
  have hnz : resultant Q Q.derivative Q.natDegree (Q.natDegree-1) ≠ 0 := by
    rw [hn]
    unfold Q
    rw [derivative_map, resultant_map_map, map_ne_zero_iff _ inj,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hl) h
  have pad := resultant_add_right_deg Q Q.derivative Q.natDegree Q.derivative.natDegree
    (Q.natDegree - 1 - Q.derivative.natDegree) le_rfl
  rw [Nat.add_sub_of_le (natDegree_derivative_le Q)] at pad
  rw [pad] at hnz
  rw [separable_def]
  by_contra hh
  exact hnz (by rw [resultant_eq_zero_iff.mpr
    ⟨Or.inl (ne_zero_of_natDegree_gt (show 0 < Q.natDegree by rwa [hn])), hh⟩, mul_zero])

/-- Exact existence criterion for a chart of a positive-degree layer. -/
theorem chart_iff (P : F[X][X]) (hd : 0 < P.natDegree) (y z : F) :
    Nonempty (McaGridDiscriminant.Chart P y z (Ω F)) ↔ P.discr ≠ 0 :=
  ⟨fun ⟨c⟩ => c.nonzero hd, fun h => ⟨chart P y z (separable_of_discr P hd h)⟩⟩

#print axioms param
#print axioms units
#print axioms fraction
#print axioms chart
#print axioms chart_order
#print axioms chart_iff
end
end ProximityGap.McaSite
