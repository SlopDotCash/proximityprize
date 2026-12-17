/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGradeTaylor

/-! # Polynomial differential flows have no separant denominator

A polynomial vector field whose i-th component has grade at most w(i)+c
raises grade by at most c under differentiation. Its iterates give actual
Taylor coefficients on every polynomial trajectory, provided the required
factorials are nonzero. The independent variable has weight zero.
-/
set_option autoImplicit false
namespace ProximityGap.PolynomialFlow
open MvPolynomial Finset
noncomputable section
variable {F σ : Type*} [Field F] [Fintype σ]

/-- The derivation defined by a polynomial vector field. -/
def flow (V : σ → MvPolynomial σ F) :
    Derivation F (MvPolynomial σ F) (MvPolynomial σ F) :=
  ∑ i, V i • pderiv i

theorem flow_apply (V : σ → MvPolynomial σ F) (p : MvPolynomial σ F) :
    flow V p = ∑ i, V i * pderiv i p := by
  simp [flow]

theorem flow_X (V : σ → MvPolynomial σ F) (i : σ) : flow V (X i) = V i := by
  classical
  rw [flow_apply]
  simp [pderiv_X, Pi.single_apply]

/-- A weighted vector field of increment c raises every polynomial grade by c. -/
theorem flow_degree (V : σ → MvPolynomial σ F) (w : σ → ℕ) (c : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree w ≤ w i + c) (p : MvPolynomial σ F) :
    (flow V p).weightedTotalDegree w ≤ p.weightedTotalDegree w + c := by
  classical
  rw [flow_apply]
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.sum_mem
  intro i _
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  by_cases hi : w i ≤ p.weightedTotalDegree w
  · apply (weightedTotalDegree_mul_le _ _ _).trans
    have h := weightedTotalDegree_pderiv_le_sub w i p
    exact (Nat.add_le_add (hV i) h).trans (by omega)
  · rw [pderiv_eq_zero_of_weightedTotalDegree_lt w i p (by omega), mul_zero]
    simp [weightedTotalDegree_zero]

/-- Polynomial substitution commutes with the flow on any genuine trajectory. -/
theorem specialize_flow (V : σ → MvPolynomial σ F) (z : σ → Polynomial F)
    (hz : ∀ i, (z i).derivative = aeval z (V i)) (p : MvPolynomial σ F) :
    aeval z (flow V p) = (aeval z p).derivative := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      hp, flow_X, aeval_X, ← hz, map_mul, aeval_X, Polynomial.derivative_mul]
    ring

/-- Iterated flow, before dividing by the factorial. -/
def iterated (V : σ → MvPolynomial σ F) (i : σ) (l : ℕ) : MvPolynomial σ F :=
  (flow V)^[l] (X i)

theorem iterated_degree (V : σ → MvPolynomial σ F) (w : σ → ℕ) (c : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree w ≤ w i + c) (i : σ) (l : ℕ) :
    (iterated V i l).weightedTotalDegree w ≤ w i + l * c := by
  induction l with
  | zero =>
    change (X i : MvPolynomial σ F).weightedTotalDegree w ≤ w i + 0 * c
    simpa only [zero_mul, add_zero] using
      (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
        (X_mem_restrictWeightedDegree (R := F) w (w i) i le_rfl))
  | succ l ih =>
    unfold iterated at *
    rw [Function.iterate_succ_apply']
    exact (flow_degree V w c hV _).trans (by
      simpa only [Nat.succ_mul, Nat.add_assoc] using (Nat.add_le_add_right ih c))

theorem specialize_iterated (V : σ → MvPolynomial σ F) (z : σ → Polynomial F)
    (hz : ∀ i, (z i).derivative = aeval z (V i)) (i : σ) (l : ℕ) :
    aeval z (iterated V i l) = Polynomial.derivative^[l] (z i) := by
  induction l with
  | zero => simp [iterated]
  | succ l ih =>
    unfold iterated at *
    rw [Function.iterate_succ_apply', specialize_flow V z hz, ih,
      Function.iterate_succ_apply']

/-- The exact polynomial Taylor coefficient. In small characteristic the
factorial guard in the representation theorem is essential. -/
def coefficient (V : σ → MvPolynomial σ F) (i : σ) (l : ℕ) : MvPolynomial σ F :=
  C ((l.factorial : F)⁻¹) * iterated V i l

theorem coefficient_degree (V : σ → MvPolynomial σ F) (w : σ → ℕ) (c : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree w ≤ w i + c) (i : σ) (l : ℕ) :
    (coefficient V i l).weightedTotalDegree w ≤ w i + l * c := by
  unfold coefficient
  exact (weightedTotalDegree_mul_le _ _ _).trans (by
    simpa only [weightedTotalDegree_C, zero_add] using iterated_degree V w c hV i l)

theorem eval_coefficient (V : σ → MvPolynomial σ F) (z : σ → Polynomial F)
    (hz : ∀ i, (z i).derivative = aeval z (V i)) (i : σ) (ξ : F) (l : ℕ)
    (hl : (l.factorial : F) ≠ 0) :
    aeval (fun i => (z i).eval ξ) (coefficient V i l) =
      (Polynomial.taylor ξ (z i)).coeff l := by
  have he (p : MvPolynomial σ F) :
      aeval (fun i => (z i).eval ξ) p = (aeval z p).eval ξ := by
    have hh : (aeval (fun i => (z i).eval ξ) : MvPolynomial σ F →ₐ[F] F) =
        (Polynomial.aeval ξ).comp (aeval z) := by
      ext i
      simp
    exact AlgHom.congr_fun hh p
  have hh := congrFun (Polynomial.factorial_smul_hasseDeriv (R := F) (k := l)) (z i)
  change l.factorial • Polynomial.hasseDeriv l (z i) = Polynomial.derivative^[l] (z i) at hh
  rw [he, coefficient, map_mul, aeval_C, Polynomial.algebraMap_eq,
    specialize_iterated V z hz, ← hh, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_smul, Polynomial.taylor_coeff, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hl, one_mul]

/-- Include the independent variable, whose velocity is one. -/
def field (V : σ → MvPolynomial (Option σ) F) : Option σ → MvPolynomial (Option σ) F :=
  fun o => o.elim 1 V

def state (z : σ → Polynomial F) : Option σ → Polynomial F := fun o => o.elim Polynomial.X z

/-- A polynomial trajectory of a possibly nonautonomous polynomial vector field. -/
def Trajectory (V : σ → MvPolynomial (Option σ) F) (z : σ → Polynomial F) : Prop :=
  ∀ i, (z i).derivative = aeval (state z) (V i)

/-- Specialize the independent variable to the chosen Taylor center. -/
def chart (ξ : F) (V : σ → MvPolynomial (Option σ) F) (i : σ) (l : ℕ) :
    MvPolynomial σ F :=
  aeval (fun o => o.elim (C ξ) X) (coefficient (field V) (some i) l)

theorem chart_degree (ξ : F) (V : σ → MvPolynomial (Option σ) F) (w : σ → ℕ) (c : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree (fun o : Option σ => o.elim 0 w) ≤ w i + c) (i : σ) (l : ℕ) :
    (chart ξ V i l).weightedTotalDegree w ≤ w i + l * c := by
  refine (weightedTotalDegree_aeval_le_of_le (fun o : Option σ => o.elim 0 w) w _ _ ?_).trans ?_
  · rintro (_ | j)
    · simp [weightedTotalDegree_C]
    · exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
        (X_mem_restrictWeightedDegree w (w j) j le_rfl)
  · apply coefficient_degree
    rintro (_ | j)
    · simpa only [field, Option.elim_none, zero_add, ← C_1, weightedTotalDegree_C] using (Nat.zero_le c)
    · exact hV j

theorem eval_chart (ξ : F) (V : σ → MvPolynomial (Option σ) F)
    (z : σ → Polynomial F) (hz : Trajectory V z) (i : σ) (l : ℕ)
    (hl : (l.factorial : F) ≠ 0) :
    aeval (fun i => (z i).eval ξ) (chart ξ V i l) =
      (Polynomial.taylor ξ (z i)).coeff l := by
  have hfield : ∀ j, ((state z) j).derivative = aeval (state z) (field V j) := by
    rintro (_ | j)
    · simp [state, field]
    · exact hz j
  have he : (aeval (fun i => (z i).eval ξ)).comp (aeval (fun o => o.elim (C ξ) X)) =
      (aeval (fun j => (state z j).eval ξ) : MvPolynomial (Option σ) F →ₐ[F] F) := by
    ext1 j
    cases j <;> simp [state]
  change ((aeval (fun i => (z i).eval ξ)).comp
    (aeval (fun o => o.elim (C ξ) X))) (coefficient (field V) (some i) l) = _
  rw [he]
  exact eval_coefficient (field V) (state z) hfield (some i) ξ l hl

/-- Equal initial states force equality of every observed polynomial of degree below k. -/
theorem component_eq_of_initial_eq (ξ : F) (V : σ → MvPolynomial (Option σ) F)
    {z t : σ → Polynomial F} (hz : Trajectory V z) (ht : Trajectory V t)
    (i : σ) {k : ℕ} (hzk : (z i).degree < k) (htk : (t i).degree < k)
    (hchar : ∀ l < k, (l.factorial : F) ≠ 0)
    (he : (fun j => (z j).eval ξ) = (fun j => (t j).eval ξ)) : z i = t i := by
  apply Polynomial.taylor_injective ξ
  ext l
  by_cases hl : l < k
  · rw [← eval_chart ξ V z hz i l (hchar l hl),
      ← eval_chart ξ V t ht i l (hchar l hl), he]
  · rw [Polynomial.coeff_eq_zero_of_degree_lt, Polynomial.coeff_eq_zero_of_degree_lt]
    · simpa only [Polynomial.degree_taylor] using htk.trans_le (Nat.cast_le.mpr (by omega))
    · simpa only [Polynomial.degree_taylor] using hzk.trans_le (Nat.cast_le.mpr (by omega))

#print axioms flow_apply
#print axioms flow_X
#print axioms flow_degree
#print axioms specialize_flow
#print axioms iterated_degree
#print axioms specialize_iterated
#print axioms coefficient_degree
#print axioms eval_coefficient
#print axioms chart_degree
#print axioms eval_chart
#print axioms component_eq_of_initial_eq
end
end ProximityGap.PolynomialFlow
