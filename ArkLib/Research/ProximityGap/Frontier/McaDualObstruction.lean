import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Full rank of three groups of scalar evaluations

At each of three distinct ordinates a total-degree bounded remainder of
ordinate degree two vanishes at a group of labels. The first two coefficients
in the scalar variable detect whether the label sums are affine in the ordinates.
This is the rank obstruction in mca-dual-obstruction.md.
-/

set_option autoImplicit false
namespace ProximityGap.McaDualObstruction

open Finset Polynomial

variable {F : Type*} [Field F] {n : ℕ}

private theorem on_group (S : Finset F) (hs : S.card = n) (hn : 0 < n)
    (p : F[X]) (hd : p.natDegree ≤ n) (he : ∀ x ∈ S, p.eval x = 0) :
    p = C (p.coeff n) * ∏ z ∈ S, (X - C z) ∧
    p.coeff (n - 1) = -(p.coeff n) * ∑ z ∈ S, z := by
  let f := ∏ z ∈ S, (X - C z)
  have hf : f.natDegree = n := (natDegree_finsetProd_X_sub_C_eq_card S id).trans hs
  have hm : f.coeff n = 1 := hf ▸ (monic_prod_X_sub_C id S).coeff_natDegree
  have hb : (p - C (p.coeff n) * f).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hd ((natDegree_C_mul_le _ _).trans hf.le))
  have hd' : (p - C (p.coeff n) * f).natDegree < S.card := by
    rw [hs]
    apply lt_of_le_of_ne hb
    intro eqn
    have nz : p - C (p.coeff n) * f ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at eqn
      omega
    have h := leadingCoeff_ne_zero.mpr nz
    rw [leadingCoeff, eqn, coeff_sub, coeff_C_mul, hm, mul_one, sub_self] at h
    exact h rfl
  have hvan : ∀ x ∈ S, (p - C (p.coeff n) * f).eval x = 0 := by
    intro x hx
    have hx' : f.eval x = 0 := by
      rw [show f = _ from rfl, eval_prod]
      exact prod_eq_zero hx (by simp)
    rw [eval_sub, he x hx, eval_mul, hx', mul_zero, sub_zero]
  have heq := sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S hvan hd')
  refine ⟨heq, ?_⟩
  have ht := prod_X_sub_C_nextCoeff (s := S) (fun x => x)
  change f.nextCoeff = _ at ht
  rw [nextCoeff_of_natDegree_pos (by omega), hf] at ht
  calc
    _ = (C (p.coeff n) * f).coeff (n - 1) := congrArg (fun g : F[X] => g.coeff (n - 1)) heq
    _ = _ := by rw [coeff_C_mul, ht, mul_neg, neg_mul]

/-- Restriction of the remainder to a constant ordinate. -/
noncomputable def row (a b c : F[X]) (p : F) := a + C p * b + C (p ^ 2) * c

/-- The evaluation on three groups has zero kernel on the remainder space.
The first ordinate is zero. The last hypothesis excludes an affine fit to the sums. -/
theorem full_rank (S T U : Finset F) (hn : 2 ≤ n)
    (hs : S.card = n) (ht : T.card = n) (hu : U.card = n)
    (a b c : F[X]) (ha : a.natDegree ≤ n) (hb : b.natDegree < n)
    (hc : c.natDegree < n - 1) (p q : F)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q)
    (ea : ∀ x ∈ S, (row a b c 0).eval x = 0)
    (eb : ∀ x ∈ T, (row a b c p).eval x = 0)
    (ec : ∀ x ∈ U, (row a b c q).eval x = 0)
    (gap : q * ((∑ z ∈ T, z) - ∑ z ∈ S, z) ≠ p * ((∑ z ∈ U, z) - ∑ z ∈ S, z)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have dg (r : F) : (row a b c r).natDegree ≤ n := by
    unfold row
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ha ((natDegree_C_mul_le _ _).trans hb.le)))
      ((natDegree_C_mul_le _ _).trans (by omega)))
  have top (r : F) : (row a b c r).coeff n = a.coeff n := by
    simp only [row, coeff_add, coeff_C_mul, add_zero, mul_zero,
      coeff_eq_zero_of_natDegree_lt hb,
      coeff_eq_zero_of_natDegree_lt (show c.natDegree < n by omega)]
  have next (r : F) : (row a b c r).coeff (n - 1) =
      a.coeff (n - 1) + r * b.coeff (n - 1) := by
    simp only [row, coeff_add, coeff_C_mul, add_zero, mul_zero,
      coeff_eq_zero_of_natDegree_lt hc]
  obtain ⟨s, s'⟩ := on_group S hs (by omega) _ (dg _) ea
  obtain ⟨t, t'⟩ := on_group T ht (by omega) _ (dg _) eb
  obtain ⟨u, u'⟩ := on_group U hu (by omega) _ (dg _) ec
  rw [next, top] at s' t' u'
  have hzero : a.coeff n = 0 := by
    apply (mul_eq_zero.mp (show a.coeff n *
      (q * ((∑ z ∈ T, z) - ∑ z ∈ S, z) - p * ((∑ z ∈ U, z) - ∑ z ∈ S, z)) = 0 from
        by linear_combination q * t' - p * u' + (p - q) * s')).resolve_right (sub_ne_zero.mpr gap)
  rw [top, hzero, map_zero, zero_mul] at s t u
  simp only [row, map_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at s
  have hh : C (p * q * (p - q)) * c = 0 := by
    unfold row at t u
    simp only [map_mul, map_sub, map_pow] at t u ⊢
    linear_combination C q * t - C p * u + (C p - C q) * s
  have cz := (mul_eq_zero.mp hh).resolve_left
    (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero hp hq) (sub_ne_zero.mpr hpq)))
  rw [row, s, cz, mul_zero, add_zero, zero_add] at t
  exact ⟨s, (mul_eq_zero.mp t).resolve_left (C_ne_zero.mpr hp), cz⟩

/-- The uncorrected rank inequality fails while the proposed correction is positive. -/
theorem signs :
    let D : ℤ := 2^29 - 1
    let deficit := 48 * 727690000 - 46 * D - (17 * 2^30 - 48 * 14)
    deficit = -8020552242 ∧ deficit + 15 * D = 32511423 := by decide

end ProximityGap.McaDualObstruction
