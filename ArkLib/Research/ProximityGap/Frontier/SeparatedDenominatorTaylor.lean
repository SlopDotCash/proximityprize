/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PolynomialFlowTaylor

/-! # Charge the separant by its own grade

If a polynomial vector field V represents S times differentiation, and V raises
grade by c while S has grade s, the denominator-cleared derivative recurrence
raises grade by c+s. The two prices need not coincide. These identities hold
on polynomial trajectories even at zeros of S; division is used only by a
later chart consumer on the regular locus.
-/
set_option autoImplicit false
namespace ProximityGap.SeparatedDenominatorTaylor
open MvPolynomial Finset PolynomialFlow
noncomputable section
variable {F σ : Type*} [Field F] [Fintype σ]

def numerator (V : σ → MvPolynomial σ F) (S : MvPolynomial σ F) (i : σ) :
    ℕ → MvPolynomial σ F
  | 0 => X i
  | l + 1 => S * flow V (numerator V S i l) -
      C (2 * l : F) * numerator V S i l * flow V S

/-- The vector field and denominator spend independent grade budgets. -/
theorem numerator_degree (V : σ → MvPolynomial σ F) (S : MvPolynomial σ F)
    (w : σ → ℕ) (c s : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree w ≤ w i + c)
    (hS : S.weightedTotalDegree w ≤ s) (i : σ) (l : ℕ) :
    (numerator V S i l).weightedTotalDegree w ≤ w i + l * (c + s) := by
  induction l with
  | zero =>
    exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (X_mem_restrictWeightedDegree w _ i (by omega))
  | succ l ih =>
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sub_mem
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      have hp := weightedTotalDegree_mul_le w S (flow V (numerator V S i l))
      have hd := flow_degree V w c hV (numerator V S i l)
      have he : w i + (l+1)*(c+s) = s + (w i+l*(c+s)+c) := by ring
      rw [he]
      exact hp.trans (Nat.add_le_add hS (hd.trans (Nat.add_le_add_right ih c)))
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      have hp := weightedTotalDegree_mul_le w (C (2*l:F) * numerator V S i l) (flow V S)
      have hc := weightedTotalDegree_mul_le w (C (2*l:F)) (numerator V S i l)
      rw [weightedTotalDegree_C, zero_add] at hc
      have hd := flow_degree V w c hV S
      have he : w i+(l+1)*(c+s) = (w i+l*(c+s))+(s+c) := by ring
      rw [he]
      exact hp.trans (Nat.add_le_add (hc.trans ih) (hd.trans (Nat.add_le_add_right hS c)))

/-- Chain rule for a vector field equal to S times the actual velocity. -/
theorem specialize_scaled_flow (V : σ → MvPolynomial σ F) (S : MvPolynomial σ F)
    (z : σ → Polynomial F)
    (hz : ∀ i, aeval z (V i) = aeval z S * (z i).derivative) (p : MvPolynomial σ F) :
    aeval z (flow V p) = aeval z S * (aeval z p).derivative := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      hp, flow_X, hz, aeval_X, map_mul, aeval_X, Polynomial.derivative_mul]
    ring

private theorem mul_derivative_pow (P : Polynomial F) (m : ℕ) :
    P * (P ^ m).derivative = Polynomial.C (m : F) * P ^ m * P.derivative := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_pow_succ, pow_succ]
    push_cast
    ring

/-- A polynomial identity for every order. No division and no regularity
hypothesis are used in this statement. -/
theorem specialize_numerator (V : σ → MvPolynomial σ F) (S : MvPolynomial σ F)
    (z : σ → Polynomial F)
    (hz : ∀ i, aeval z (V i) = aeval z S * (z i).derivative) (i : σ) (l : ℕ) :
    aeval z (numerator V S i l) = (aeval z S) ^ (2*l) * Polynomial.derivative^[l] (z i) := by
  induction l with
  | zero => simp [numerator]
  | succ l ih =>
    rw [numerator, map_sub, map_mul, map_mul, map_mul, aeval_C, Polynomial.algebraMap_eq,
      specialize_scaled_flow V S z hz, specialize_scaled_flow V S z hz, ih,
      Polynomial.derivative_mul, Function.iterate_succ_apply']
    have hh := mul_derivative_pow (aeval z S) (2*l)
    have he : 2*(l+1) = 2*l+1+1 := by omega
    rw [he, pow_succ, pow_succ]
    push_cast at hh
    linear_combination (aeval z S) * Polynomial.derivative^[l] (z i) * hh

/-- Put the first L coefficients over a common denominator S^(2*(L-1)). -/
def common (V : σ → MvPolynomial σ F) (S : MvPolynomial σ F) (i : σ)
    (L j : ℕ) : MvPolynomial σ F :=
  C ((j.factorial : F)⁻¹) * numerator V S i j * S ^ (2 * (L - 1 - j))

/-- The common coefficient cost is max(w_i,c+s), provided s<=c. -/
theorem common_degree (V : σ → MvPolynomial σ F) (S : MvPolynomial σ F)
    (w : σ → ℕ) (c s : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree w ≤ w i + c)
    (hS : S.weightedTotalDegree w ≤ s) (hsc : s ≤ c)
    (i : σ) {L j : ℕ} (hj : j < L) :
    (common V S i L j).weightedTotalDegree w ≤ L * max (w i) (c+s) := by
  unfold common
  have hp := weightedTotalDegree_mul_le w (C ((j.factorial:F)⁻¹) * numerator V S i j)
    (S ^ (2*(L-1-j)))
  have hc := weightedTotalDegree_mul_le w (C ((j.factorial:F)⁻¹)) (numerator V S i j)
  rw [weightedTotalDegree_C, zero_add] at hc
  have hn := numerator_degree V S w c s hV hS i j
  have hd := (weightedTotalDegree_pow_le w S (2*(L-1-j))).trans (Nat.mul_le_mul_left _ hS)
  apply (hp.trans (Nat.add_le_add (hc.trans hn) hd)).trans
  have hjs : j + (L-1-j) = L-1 := by omega
  have hm : 2*s ≤ c+s := by omega
  have he : j*(c+s) + 2*(L-1-j)*s ≤ (L-1)*(c+s) := by
    calc
      _ = j*(c+s) + (L-1-j)*(2*s) := by ring
      _ ≤ j*(c+s) + (L-1-j)*(c+s) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _
      _ = _ := by rw [← Nat.add_mul, hjs]
  calc
    w i + j*(c+s) + 2*(L-1-j)*s ≤ w i + (L-1)*(c+s) := by omega
    _ ≤ max (w i) (c+s) + (L-1)*max (w i) (c+s) :=
      Nat.add_le_add (le_max_left _ _) (Nat.mul_le_mul_left _ (le_max_right _ _))
    _ = L*max (w i) (c+s) := by
      rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ L)]

#print axioms numerator_degree
#print axioms specialize_scaled_flow
#print axioms specialize_numerator
#print axioms common_degree
end
end ProximityGap.SeparatedDenominatorTaylor
