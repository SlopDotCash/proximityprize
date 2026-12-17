/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaSiteCredit

/-! # Cleared evaluation at the mean in arbitrary positive ordinate degree

For the ordinate polynomial P, write a = pₙ and b = -pₙ₋₁. The expression
(na)ⁿ P(b/(na)) has a common factor a even in its top term. Removing
it in the formula saves one copy of the excess in the ordinary X degree.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProximityGap.McaClearedMean
noncomputable section
open Finset Polynomial
open McaLayerDiscriminant (Fits)

variable {R S : Type*} [CommRing R] [CommRing S] {n D E : ℕ}

/-- The canceled numerator. No division or characteristic condition is needed. -/
def W (n : ℕ) (P : R[X]) : R :=
  (-P.coeff (n - 1)) ^ n + ∑ i ∈ range n,
    P.coeff i * (-P.coeff (n - 1)) ^ i * (n * P.coeff n) ^ (n - 1 - i) * n

/-- The ordinary homogeneous evaluation is divisible by the leading
coefficient, as an identity over any commutative ring, even at a pole. -/
theorem mul_W (n : ℕ) (P : R[X]) :
    W n P * P.coeff n = ∑ i ∈ range (n + 1),
      P.coeff i * (-P.coeff (n - 1)) ^ i * (n * P.coeff n) ^ (n - i) := by
  rw [sum_range_succ, add_comm (∑ _ ∈ _, _), W, add_mul, sum_mul]
  congr 1
  · rw [Nat.sub_self, pow_zero, mul_one, mul_comm]
  · apply sum_congr rfl
    intro i hi
    have he : n - i = n - 1 - i + 1 := by have := mem_range.mp hi; omega
    rw [he, pow_succ]
    ring

/-- Clearing after any coefficient map and any solution to the mean equation. -/
theorem cleared (P : R[X]) (hp : P.natDegree = n) (φ : R →+* S)
    (u : S) (hu : (n * φ (P.coeff n)) * u = -φ (P.coeff (n - 1))) :
    φ (W n P) * φ (P.coeff n) = (n * φ (P.coeff n)) ^ n * (P.map φ).eval u := by
  rw [← map_mul, mul_W, map_sum, eval_map, eval₂_eq_sum_range, hp, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hpow (a : S) : a ^ (n - i) * a ^ i = a ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
  simp only [map_mul, map_pow, map_neg, map_natCast, ← hu]
  rw [mul_pow (n * φ (P.coeff n)) u, ← hpow (n * φ (P.coeff n))]
  ring

variable {F K : Type*} [Field F] [Field K]

/-- Evaluation in a field, including splitting fields and rational functions. -/
theorem eval_mean (P : R[X]) (hp : P.natDegree = n) (φ : R →+* K)
    (hn : (n : K) ≠ 0) (ha : φ (P.coeff n) ≠ 0) :
    φ (W n P) = (n * φ (P.coeff n)) ^ n *
      (P.map φ).eval (-φ (P.coeff (n - 1)) / (n * φ (P.coeff n))) / φ (P.coeff n) := by
  exact (eq_div_iff ha).mpr (cleared P hp φ _ (mul_div_cancel₀ _ (mul_ne_zero hn ha)))

/-- Ordinary X degrees of the scalar coefficients suffice, with no requirement
on the ordinate degree above n since W only uses the displayed coefficients. -/
theorem degree_of_coeff (P : F[X][X]) (hn : 0 < n)
    (h : ∀ i ≤ n, (P.coeff i).natDegree ≤ (n - i) * D + E) :
    (W n P).natDegree ≤ n * D + n * E := by
  have ha : ((n : F[X]) * P.coeff n).natDegree ≤ E := by
    simpa using natDegree_mul_le_of_le (natDegree_natCast n (R := F)).le (h n le_rfl)
  have hb : (-P.coeff (n - 1)).natDegree ≤ D + E := by
    simpa only [natDegree_neg, show n - (n - 1) = 1 by omega, one_mul] using
      natDegree_neg_le_of_le (h (n - 1) (Nat.sub_le _ _))
  apply natDegree_add_le_of_degree_le
  · simpa only [Nat.mul_add] using natDegree_pow_le_of_le n hb
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' := mem_range.mp hi
  refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (h i hi'.le) (natDegree_pow_le_of_le i hb))
    (natDegree_pow_le_of_le (n - 1 - i) ha)) (natDegree_natCast n).le).trans ?_
  have hD := congrArg (· * D) (show n - i + i = n by omega)
  have hE := congrArg (· * E) (show n - 1 - i + i + 1 = n by omega)
  simp only [Nat.add_mul, one_mul] at hD hE
  rw [Nat.mul_add]
  omega

/-- The same bound from the weighted layer budget used by the grid theorem. -/
theorem degree {P : F[X][X]} (hn : 0 < n) (hw : Fits D (n * D + E) P) :
    (W n P).natDegree ≤ n * D + n * E := by
  apply degree_of_coeff P hn
  intro i hi
  by_cases hz : P.coeff i = 0
  · simp [hz]
  have h := hw i hz
  rw [mul_comm D i] at h
  have he := congrArg (· * D) (Nat.sub_add_cancel hi)
  rw [Nat.add_mul] at he
  omega

/-- Degree four agrees identically with the existing expanded expression. -/
theorem quartic (P : F[X][X]) : W 4 P = McaQuarticMean.W P := by
  norm_num [W, McaQuarticMean.W, sum_range_succ]
  ring

/-- Map a nonzero scalar index into any extension of the polynomial ring. -/
private theorem cast_ne_zero (φ : F[X] →+* K) (hi : Function.Injective φ)
    (hn : (n : F) ≠ 0) : (n : K) ≠ 0 := by
  simpa only [map_natCast] using (map_ne_zero_iff φ hi).mpr (C_ne_zero.mpr hn)

variable {P : F[X][X]}

private theorem top_ne_zero (hp : P.natDegree = n) (hn : 0 < n) : P.coeff n ≠ 0 := by
  rw [← hp, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))

/-- The rational function specialization only needs a positive degree
invertible in F. In particular the leading coefficient can vanish at a site. -/
theorem eval_ratFunc (hp : P.natDegree = n) (hn : 0 < n) (hc : (n : F) ≠ 0) :
    let φ := algebraMap F[X] (RatFunc F)
    φ (W n P) = (n * φ (P.coeff n)) ^ n *
      (P.map φ).eval (-φ (P.coeff (n - 1)) / (n * φ (P.coeff n))) / φ (P.coeff n) := by
  intro φ
  have hi : Function.Injective φ := RatFunc.algebraMap_injective F
  exact eval_mean P hp φ (cast_ne_zero φ hi hc)
    ((map_ne_zero_iff φ hi).mpr (top_ne_zero hp hn))

/-- The exact obstruction is that the mean itself is a rational root. -/
theorem zero_iff (hp : P.natDegree = n) (hn : 0 < n) (hc : (n : F) ≠ 0) :
    let φ := algebraMap F[X] (RatFunc F)
    W n P = 0 ↔ (P.map φ).eval (-φ (P.coeff (n - 1)) / (n * φ (P.coeff n))) = 0 := by
  intro φ
  have hi : Function.Injective φ := RatFunc.algebraMap_injective F
  have ha := (map_ne_zero_iff φ hi).mpr (top_ne_zero hp hn)
  have hpow := pow_ne_zero n (mul_ne_zero (cast_ne_zero φ hi hc) ha)
  rw [← map_eq_zero_iff φ hi, eval_ratFunc hp hn hc]
  unfold φ at ha hpow ⊢
  simp only [div_eq_zero_iff, mul_eq_zero, ha, hpow, false_or, or_false]

/-- Removing the rational factors suffices for nonvanishing. -/
theorem ne_zero (hp : P.natDegree = n) (hn : 0 < n) (hc : (n : F) ≠ 0)
    (hr : ∀ r : RatFunc F, (P.map (algebraMap F[X] (RatFunc F))).eval r ≠ 0) :
    W n P ≠ 0 :=
  fun h => hr _ ((zero_iff hp hn hc).mp h)

/-- Global estimate for any certified lower bounds on the orders of W. -/
theorem sum_le (hn : 0 < n) (hw : Fits D (n * D + E) P) (sites : Finset F) (M : F → ℚ)
    (hm : ∀ y ∈ sites, M y ≤ ((W n P).rootMultiplicity y : ℚ)) :
    ∑ y ∈ sites, M y ≤ (n : ℚ) * D + n * E := by
  apply (sum_le_sum hm).trans
  exact_mod_cast (sum_rootMultiplicity_le_natDegree (W := W n P) sites).trans (degree hn hw)

/-- In the terminal comparison, the centered mean score costs n copies of
the excess. This estimate precedes the choice of nonnegative mixture weights. -/
theorem centered_sum (hn : 0 < n) (hw : Fits D (n * D + E) P) (sites : Finset F)
    (hD : 2 * D ≤ sites.card) (M : F → ℚ)
    (hm : ∀ y ∈ sites, M y ≤ ((W n P).rootMultiplicity y : ℚ)) :
    ∑ y ∈ sites, (D : ℚ) * (2 * M y - n) ≤ (sites.card : ℚ) * (n * (E : ℚ)) := by
  have hd : 2 * (D : ℚ) ≤ sites.card := by exact_mod_cast hD
  have hs := sum_le hn hw sites M hm
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℚ) D),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ (n : ℚ) * (D + (E : ℚ)) by positivity)]

section Local
open McaGridDiscriminant McaRootPackets
variable {y z : F}

private theorem integral (c : Chart P y z K) {q : F[X]} (hq : q ≠ 0) :
    c.ν (c.φ q) = ((q.rootMultiplicity y : ℚ) : WithTop ℚ) := by
  rw [order_map _ hq y c.φ c.ν c.param c.units, WithTop.coe_natCast]

private theorem leading (c : Chart P y z K) (hp : P.natDegree = n) (hn : 0 < n) :
    c.φ (P.coeff n) ≠ 0 := by
  apply c.ν.ne_top_iff.mp
  rw [integral c (top_ne_zero hp hn)]
  exact WithTop.coe_ne_top

private theorem index_unit (c : Chart P y z K) (hc : (n : K) ≠ 0) :
    c.ν (n : K) = 0 := by
  have hf : (n : F) ≠ 0 := by
    intro h
    exact hc (by simpa only [map_natCast, map_zero] using congrArg (fun b : F => c.φ (C b)) h)
  simpa only [map_natCast] using c.units (C (n : F)) (by rwa [eval_C])

/-- Vieta's formula for the centered roots in the same chart as the pair score. -/
theorem centered_mean (c : Chart P y z K) (hp : P.natDegree = n) (hn : 0 < n)
    (hc : (n : K) ≠ 0) :
    (-c.φ (P.coeff (n - 1)) / (n * c.φ (P.coeff n)) - c.φ (C z)) * n =
      ∑ i ∈ c.roots, i := by
  have ha := leading c hp hn
  have hl : P.leadingCoeff = P.coeff n := by rw [leadingCoeff, hp]
  have he : c.φ P.leadingCoeff ≠ 0 := hl ▸ ha
  have hcard : c.roots.card = n := by
    have h := natDegree_map_of_leadingCoeff_ne_zero c.φ he
    rw [c.split, natDegree_C_mul he, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _),
      hp] at h
    simpa only [natDegree_X_sub_C, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using h
  have h := prod_X_sub_C_coeff_card_pred c.roots (fun i => i + c.φ (C z)) (by omega)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard] at h
  rw [← coeff_map, c.split, coeff_C_mul, hl, h]
  field_simp
  ring

/-- Positive centered root orders force integral order at least one for the mean. -/
theorem mean_order (c : Chart P y z K) (hp : P.natDegree = n) (hn : 0 < n)
    (hc : (n : K) ≠ 0) (hx : ∀ i ∈ c.roots, 0 < c.x i) :
    ((1 : ℚ) : WithTop ℚ) ≤
      c.ν (-c.φ (P.coeff (n - 1)) / (n * c.φ (P.coeff n)) - c.φ (C z)) := by
  let u := -c.φ (P.coeff (n - 1)) / (n * c.φ (P.coeff n)) - c.φ (C z)
  have ha := leading c hp hn
  have hu : 0 < c.ν (u * n) := by
    rw [show u * n = ∑ i ∈ c.roots, i from centered_mean c hp hn hc]
    exact c.ν.map_lt_sum' (by simp) fun i hi =>
      lt_of_lt_of_le (WithTop.coe_pos.mpr (hx i hi)) (c.lower i hi (hx i hi))
  rw [c.ν.map_mul, index_unit c hc, add_zero] at hu
  refine McaMeanOrder.one_of_positive c u hu (n * P.coeff n)
    (-P.coeff (n - 1) - C z * (n * P.coeff n))
    (by simpa only [map_mul, map_natCast] using mul_ne_zero hc ha) ?_
  simp only [u, map_sub, map_mul, map_neg, map_natCast, sub_mul,
    div_mul_cancel₀ _ (mul_ne_zero hc ha)]

/-- The split expression for W has no inverse leading coefficient. -/
theorem split_eval (c : Chart P y z K) (hp : P.natDegree = n) (hn : 0 < n)
    (hc : (n : K) ≠ 0) :
    c.φ (W n P) = (n * c.φ (P.coeff n)) ^ n * ∏ i ∈ c.roots,
      (-c.φ (P.coeff (n - 1)) / (n * c.φ (P.coeff n)) - (i + c.φ (C z))) := by
  have ha := leading c hp hn
  have hl : P.leadingCoeff = P.coeff n := by rw [leadingCoeff, hp]
  rw [eval_mean P hp c.φ hc ha, c.split, hl, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [mul_left_comm, mul_div_cancel_left₀ _ ha]

private theorem prod_lower (s : Finset K) (ν : AddValuation K (WithTop ℚ)) (r : K → K)
    (x : K → ℚ) (h : ∀ i ∈ s, (x i : WithTop ℚ) ≤ ν (r i)) :
    ((∑ i ∈ s, x i : ℚ) : WithTop ℚ) ≤ ν (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, ν.map_mul, WithTop.coe_add]
    exact add_le_add (h _ (mem_insert_self _ _)) (ih fun j hj => h _ (mem_insert_of_mem hj))

/-- The existing all-positive score is meaningful in every degree. The leading
coefficient is allowed to vanish at y. -/
theorem local_order (c : Chart P y z K) (hp : P.natDegree = n) (hn : 0 < n)
    (hc : (n : K) ≠ 0) (hw : W n P ≠ 0) (hle : ∀ i ∈ c.roots, c.x i ≤ 1) :
    McaMeanOrder.score c ≤ ((W n P).rootMultiplicity y : ℚ) := by
  rw [McaMeanOrder.score]
  split
  · rename_i hx
    have ha0 : 0 ≤ c.ν (c.φ (P.coeff n)) := by
      rw [integral c (top_ne_zero hp hn)]
      exact WithTop.coe_nonneg.mpr (Nat.cast_nonneg _)
    apply WithTop.coe_le_coe.mp
    rw [← integral c hw, split_eval c hp hn hc, c.ν.map_mul, c.ν.map_pow,
      c.ν.map_mul, index_unit c hc, zero_add]
    refine le_trans (prod_lower _ _ _ _ ?_) (le_add_of_nonneg_left (nsmul_nonneg ha0 _))
    intro i hi
    rw [add_comm i, ← sub_sub]
    refine le_trans (le_min ?_ (c.lower i hi (hx i hi))) (c.ν.map_sub _ _)
    exact (WithTop.coe_le_coe.mpr (hle i hi)).trans (mean_order c hp hn hc hx)
  · exact Nat.cast_nonneg _

end Local

section Grid
open McaSite

/-- Use the same site valuation as McaSiteCredit, without any assumed
local order inequalities. Separability and n nonzero in F suffice here. -/
theorem grid_of_separable (hp : P.natDegree = n) (hn : 0 < n)
    (hw : Fits D (n * D + E) P) (hc : (n : F) ≠ 0)
    (hs : (P.map (algebraMap F[X] (RatFunc F))).Separable)
    (hW : W n P ≠ 0) (sites : Finset F) (center : F → F) (hD : 2 * D ≤ sites.card) :
    ∑ y ∈ sites, (D : ℚ) * (2 * McaMeanOrder.score (chart P y (center y) hs) - n) ≤
      (sites.card : ℚ) * (n * (E : ℚ)) := by
  refine centered_sum hn hw sites hD (fun y => McaMeanOrder.score (chart P y (center y) hs)) ?_
  intro y _
  have hc' : (n : Ω F) ≠ 0 := cast_ne_zero (coeffMap F (Ω F)) coeffMap_injective hc
  exact local_order _ hp hn hc' hW (fun _ _ => McaSiteCredit.score_le _)

/-- The weighted mean term of the terminal comparison for one squarefree
group of nonlinear factors. Its contribution to the excess price is βn. -/
theorem grid {L : Type} [Field L] {Q : L[X][X]}
    (hp : Q.natDegree = n) (hn : 0 < n) (hw : Fits D (n * D + E) Q)
    (hs : Squarefree Q) (hc : ∀ i : ℕ, 0 < i → i ≤ Q.natDegree → (i : L) ≠ 0)
    (hr : ∀ r : RatFunc L, (Q.map (algebraMap L[X] (RatFunc L))).eval r ≠ 0)
    (sites : Finset L) (center : L → L) (hD : 2 * D ≤ sites.card)
    (β : ℚ) (hβ : 0 ≤ β) :
    let sep := McaSiteCredit.separable Q hs (by omega) hc
    ∑ y ∈ sites, (D : ℚ) * (β * (2 * McaMeanOrder.score (chart Q y (center y) sep) - n)) ≤
      (sites.card : ℚ) * (β * n * E) := by
  intro sep
  have hn' := hc n hn hp.ge
  have h := grid_of_separable hp hn hw hn' sep (ne_zero hp hn hn' hr) sites center hD
  rw [← mul_sum, ← mul_sum, mul_left_comm]
  rw [← mul_sum] at h
  exact (mul_le_mul_of_nonneg_left h hβ).trans_eq (by ring)

end Grid

end
end ProximityGap.McaClearedMean
