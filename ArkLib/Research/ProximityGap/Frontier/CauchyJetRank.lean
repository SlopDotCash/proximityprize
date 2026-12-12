/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

/-! # Three polynomials with common prescribed jets

The polynomial space in the [Cauchy test](../../../../docs/research/proximity-gap/quarter-cauchy-ramification.md)
has at most two possible leading degrees in the high-parity regime.
We use an Euler Wronskian so all terms have the same coefficient index.
The extra vanishing at zero handles the borderline case.
-/

set_option autoImplicit false

namespace ProximityGap.CauchyJetRank
open Polynomial Finset

variable {K : Type*} [Field K]

/-- Euler differentiation preserves the coefficient index. -/
noncomputable def E (f : K[X]) : K[X] := f.derivative * X

theorem coeff_E (f : K[X]) (i : ℕ) :
    (E f).coeff i = f.coeff i * i := by
  cases i with
  | zero => simp [E]
  | succ i => simp [E, coeff_mul_X, coeff_derivative]

theorem degree_E (f : K[X]) : (E f).natDegree ≤ f.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_E, coeff_eq_zero_of_natDegree_lt hi, zero_mul]

/-- The alternating expression with first two rows fixed. -/
noncomputable def alt (f g h x y z : K[X]) : K[X] :=
  f * E g * z - f * y * E h - E f * g * z + E f * y * h +
    x * g * E h - x * E g * h

/-- Three consecutive Euler derivatives, starting at order zero. -/
noncomputable def W (f g h : K[X]) : K[X] := alt f g h (E (E f)) (E (E g)) (E (E h))

theorem degree_W (f g h : K[X]) :
    (W f g h).natDegree ≤ f.natDegree + g.natDegree + h.natDegree := by
  have tri (a b c : K[X]) (ha : a.natDegree ≤ f.natDegree)
      (hb : b.natDegree ≤ g.natDegree) (hc : c.natDegree ≤ h.natDegree) :
      (a*b*c).natDegree ≤ f.natDegree + g.natDegree + h.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add ha hb)) hc)
  have hf := degree_E f
  have hg := degree_E g
  have hh := degree_E h
  have sub {u v : K[X]} {n : ℕ} (hu : u.natDegree ≤ n) (hv : v.natDegree ≤ n) :
      (u - v).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hu hv)
  unfold W alt
  refine sub (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (sub
    (sub (tri _ _ _ le_rfl hg ((degree_E _).trans hh))
      (tri _ _ _ le_rfl ((degree_E _).trans hg) hh))
    (tri _ _ _ hf le_rfl ((degree_E _).trans hh)))
    (tri _ _ _ hf ((degree_E _).trans hg) le_rfl))
    (tri _ _ _ ((degree_E _).trans hf) le_rfl hh))
    (tri _ _ _ ((degree_E _).trans hf) hg le_rfl)

theorem coeff_W (f g h : K[X]) :
    (W f g h).coeff (f.natDegree + g.natDegree + h.natDegree) =
      f.leadingCoeff * g.leadingCoeff * h.leadingCoeff *
      ((g.natDegree : K) - f.natDegree) * ((h.natDegree : K) - f.natDegree) *
      ((h.natDegree : K) - g.natDegree) := by
  have tri (a b c : K[X]) (ha : a.natDegree ≤ f.natDegree)
      (hb : b.natDegree ≤ g.natDegree) (hc : c.natDegree ≤ h.natDegree) :
      (a*b*c).coeff (f.natDegree + g.natDegree + h.natDegree) =
      a.coeff f.natDegree * b.coeff g.natDegree * c.coeff h.natDegree := by
    rw [coeff_mul_add_eq_of_natDegree_le
          (natDegree_mul_le.trans (Nat.add_le_add ha hb)) hc,
        coeff_mul_add_eq_of_natDegree_le ha hb]
  have hf := degree_E f
  have hg := degree_E g
  have hh := degree_E h
  simp only [W, alt, coeff_add, coeff_sub]
  rw [tri _ _ _ le_rfl hg ((degree_E _).trans hh),
    tri _ _ _ le_rfl ((degree_E _).trans hg) hh,
    tri _ _ _ hf le_rfl ((degree_E _).trans hh),
    tri _ _ _ hf ((degree_E _).trans hg) le_rfl,
    tri _ _ _ ((degree_E _).trans hf) le_rfl hh,
    tri _ _ _ ((degree_E _).trans hf) hg le_rfl]
  simp only [coeff_E, coeff_natDegree]
  ring

theorem W_ne_zero {p : ℕ} [CharP K p] {f g h : K[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hfg : f.natDegree < g.natDegree) (hgh : g.natDegree < h.natDegree)
    (hp : h.natDegree < p) : W f g h ≠ 0 := by
  have sep {i j : ℕ} (hij : i < j) (hj : j < p) : (j : K) - i ≠ 0 := by
    exact sub_ne_zero.mpr fun eq =>
      hij.ne' (CharP.natCast_injOn_Iio K p hj (hij.trans hj) eq)
  intro hw
  have hc := coeff_W f g h
  rw [hw, coeff_zero] at hc
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hf)
      (leadingCoeff_ne_zero.mpr hg)) (leadingCoeff_ne_zero.mpr hh))
    (sep hfg (hgh.trans hp))) (sep (hfg.trans hgh) hp)) (sep hgh hp)) hc.symm

/-- Euler differentiation only changes the third row of the determinant. -/
theorem E_W (f g h : K[X]) :
    E (W f g h) = alt f g h (E (E (E f))) (E (E (E g))) (E (E (E h))) := by
  simp only [W, alt, E, map_add, map_sub, derivative_mul, derivative_X]
  ring

theorem eval_alt (f g h x y z : K[X]) (t c : K)
    (hf : (E f).eval t = c * f.eval t)
    (hg : (E g).eval t = c * g.eval t)
    (hh : (E h).eval t = c * h.eval t) :
    (alt f g h x y z).eval t = 0 := by
  simp only [alt, eval_add, eval_sub, eval_mul, hf, hg, hh]
  ring

/-- Two copies of each nonzero marked point plus one extra zero. -/
theorem count (S : Finset K) (hS : 0 ∉ S) (c : K → K)
    (f g h : K[X]) (hw : W f g h ≠ 0)
    (hf : ∀ t ∈ S, f.derivative.eval t = c t * f.eval t)
    (hg : ∀ t ∈ S, g.derivative.eval t = c t * g.eval t)
    (hh : ∀ t ∈ S, h.derivative.eval t = c t * h.eval t) :
    2 * S.card + 1 ≤ f.natDegree + g.natDegree + h.natDegree := by
  classical
  have double (t : K) (ht : t ∈ S) : 2 ≤ (W f g h).rootMultiplicity t := by
    have aux (v : K[X]) (hv : v.derivative.eval t = c t * v.eval t) :
        (E v).eval t = (c t * t) * v.eval t := by
      rw [E, eval_mul, eval_X, hv]; ring
    have hz (x y z : K[X]) := eval_alt f g h x y z t _
      (aux f (hf t ht)) (aux g (hg t ht)) (aux h (hh t ht))
    refine (one_lt_rootMultiplicity_iff_isRoot hw).mpr ⟨hz _ _ _, ?_⟩
    have hd : (E (W f g h)).eval t = 0 := by rw [E_W]; exact hz _ _ _
    rw [E, eval_mul, eval_X] at hd
    exact (mul_eq_zero.mp hd).resolve_right (fun h => hS (h ▸ ht))
  have extra : 0 < (W f g h).rootMultiplicity 0 := by
    apply (rootMultiplicity_pos hw).mpr
    simp [IsRoot, W, alt, E]
  have cap := (sum_rootMultiplicity_le_natDegree (W := W f g h) (insert 0 S)).trans
    (degree_W f g h)
  rw [sum_insert hS] at cap
  have hs : S.card * 2 ≤ ∑ i ∈ S, (W f g h).rootMultiplicity i := by
    simpa only [sum_const, smul_eq_mul] using (sum_le_sum double)
  omega

/-- A polynomial solution space of degree at most 2m+1 on 3m
nonzero points cannot have three distinct pivot degrees. -/
theorem no_three {p m : ℕ} [CharP K p] (S : Finset K) (hS : 0 ∉ S)
    (hm : S.card = 3*m) (hp : 2*m+1 < p) (c : K → K)
    (f g h : K[X]) (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hfg : f.natDegree < g.natDegree) (hgh : g.natDegree < h.natDegree)
    (hub : h.natDegree ≤ 2*m+1)
    (jf : ∀ t ∈ S, f.derivative.eval t = c t * f.eval t)
    (jg : ∀ t ∈ S, g.derivative.eval t = c t * g.eval t)
    (jh : ∀ t ∈ S, h.derivative.eval t = c t * h.eval t) : False := by
  have lim := count S hS c f g h (W_ne_zero hf hg hh hfg hgh (hub.trans_lt hp)) jf jg jh
  omega

#print axioms degree_W
#print axioms coeff_W
#print axioms W_ne_zero
#print axioms count
#print axioms no_three

end ProximityGap.CauchyJetRank
