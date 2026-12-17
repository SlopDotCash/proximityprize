/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonProfile
import ArkLib.Research.ProximityGap.Frontier.TraceMessageCharge

/-! # Exact drops and hit costs of the finite Newton diagram

A sufficiently divisible denominator makes the right-endpoint
minimizer an exact representative of each mesh interval. At every
drop the multiplicity times its rational location is integral.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.NewtonSylvester

variable {K : Type*} [Field K] {F : K[X][X]} {a y : K} {S : ℕ} {x : ℕ → ℕ}

/-- An interval of width one contains no strictly interior multiple
of the spacing. -/
private theorem snap {d S t b c j k : ℕ} (hd : d = j-k) (hjk : k < j) (hdiv : d ∣ S)
    (hl : S*b+t*j ≤ S*c+t*k) (hr : S*c+(t+1)*k < S*b+(t+1)*j) :
    S*c = S*b + t*d := by
  have hpos : 0 < d := by omega
  have h₁ : t*j = t*d + t*k := by rw [← mul_add]; congr 1; omega
  have h₂ : (t+1)*j = (t+1)*d + (t+1)*k := by rw [← mul_add]; congr 1; omega
  have hlo : S*b+t*d ≤ S*c := by omega
  have hhi : S*c < S*b+(t+1)*d := by omega
  obtain ⟨e,he⟩ := hdiv
  rw [he, mul_assoc, mul_assoc, Nat.mul_comm t d, ← Nat.left_distrib] at hlo
  rw [he, mul_assoc, mul_assoc, Nat.mul_comm (t+1) d, ← Nat.left_distrib] at hhi
  have h₃ := Nat.le_of_mul_le_mul_left hlo hpos
  have h₄ := Nat.lt_of_mul_lt_mul_left hhi
  rw [he, mul_assoc, mul_assoc, Nat.mul_comm t d, ← Nat.left_distrib]
  congr 1
  omega

/-- A drop at the common endpoint has exactly its advertised
parameter cost, including when the two indices are identical. -/
theorem Diagram.step (h : Diagram F a S x)
    (hmesh : ∀ d, 0 < d → d ≤ F.natDegree → d ∣ S) (i : ℕ) :
    S * (F.coeff (x (i+1))).rootMultiplicity a =
      S * (F.coeff (x i)).rootMultiplicity a + (i+1)*(x i - x (i+1)) := by
  have hm : x (i+1) ≤ x i := h.antitone (Nat.le_succ _)
  rcases hm.eq_or_lt with he | hlt
  · rw [he, Nat.sub_self, mul_zero, add_zero]
  have hu := h.bound i
  exact snap rfl hlt (hmesh _ (by omega) (by omega))
    (h.least i _ (h.nonzero (i+1))) (h.last (i+1) _ (h.nonzero i) hlt)

theorem Diagram.drop_integral (h : Diagram F a S x)
    (hmesh : ∀ d, 0 < d → d ≤ F.natDegree → d ∣ S) (i : ℕ) :
    S ∣ (i+1)*(x i - x (i+1)) := by
  have hs := h.step hmesh i
  refine ⟨(F.coeff (x (i+1))).rootMultiplicity a - (F.coeff (x i)).rootMultiplicity a, ?_⟩
  rw [Nat.mul_sub S]
  omega

private theorem Diagram.initial (h : Diagram F a S x) (_hS : 0 < S)
    (hd : F.natDegree ≤ S)
    (hp : ∃ j, F.coeff j ≠ 0 ∧ (F.coeff j).rootMultiplicity a = 0) :
    S * (F.coeff (x 0)).rootMultiplicity a = 0 := by
  obtain ⟨j,hj,hz⟩ := hp
  have h₁ := h.least 0 j hj
  have h₂ := h.last 0 j hj
  have h₃ := le_natDegree_of_ne_zero hj
  simp only [cost, zero_add, one_mul, hz, mul_zero] at h₁ h₂
  by_cases hx : (F.coeff (x 0)).rootMultiplicity a = 0
  · rw [hx, mul_zero]
  · have h₄ := Nat.mul_le_mul_left S (show 1 ≤ (F.coeff (x 0)).rootMultiplicity a by omega)
    rw [mul_one] at h₄
    omega

/-- Scaled parameter exponent on each open face, expressed solely
in terms of the earlier drops. -/
theorem Diagram.parameter (h : Diagram F a S x) (hS : 0 < S)
    (hd : F.natDegree ≤ S) (hmesh : ∀ d, 0 < d → d ≤ F.natDegree → d ∣ S)
    (hp : ∃ j, F.coeff j ≠ 0 ∧ (F.coeff j).rootMultiplicity a = 0) (t : ℕ) :
    S * (F.coeff (x t)).rootMultiplicity a =
      ∑ i ∈ range t, (i+1) * (x i - x (i+1)) := by
  induction t with
  | zero => simpa using h.initial hS hd hp
  | succ t ih => rw [h.step hmesh t, ih, sum_range_succ]

/-- A genuine message evaluation pays the full clipped area. -/
theorem evaluation_at_hit {f : K[X]}
    (h : Diagram (taylor (C y) F) a S x) (hhit : f.eval a = y)
    (hne : F.eval f ≠ 0) :
    ∑ i ∈ range S, x i ≤ S * (F.eval f).rootMultiplicity a := by
  by_contra! hlt
  let m := (F.eval f).rootMultiplicity a + 1
  have hd : X ^ m ∣ taylor a (F.eval f) := by
    apply TraceBands.Forward.hit_dvd hhit
    intro u j hu
    let P := (taylor (C y) F).coeff j
    have hp : P ≠ 0 := by
      intro hz
      change (taylor a P).coeff u ≠ 0 at hu
      simp [hz] at hu
    have hu' : P.rootMultiplicity a ≤ u := by
      obtain ⟨R,he⟩ := pow_rootMultiplicity_dvd P a
      have ht : X ^ P.rootMultiplicity a ∣ taylor a P := by
        refine ⟨taylor a R, ?_⟩
        conv_lhs =>
          rw [he,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
      by_contra! hh
      exact hu (X_pow_dvd_iff.mp ht _ hh)
    have h₁ : ∑ i ∈ range S, (x i - j) ≤ S * P.rootMultiplicity a := by
      simpa using h.prefix j S j hp le_rfl
    have h₂ : ∑ i ∈ range S, x i ≤ (∑ i ∈ range S, (x i - j)) + S*j := by
      calc
        _ ≤ ∑ i ∈ range S, (x i - j + j) := sum_le_sum fun i _ => by omega
        _ = _ := by rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    have h₃ := Nat.mul_le_mul_left S hu'
    have h₄ : S * (F.eval f).rootMultiplicity a < S * (u+j) := by
      rw [mul_add]
      omega
    exact Nat.lt_of_mul_lt_mul_left h₄
  have hz := TraceCentre.content_term (a := a) hne (q := 1) (by simp)
  rw [mul_one] at hz
  exact hz (X_pow_dvd_iff.mp hd _ (Nat.lt_succ_self _))

#print axioms Diagram.drop_integral
#print axioms Diagram.parameter
#print axioms evaluation_at_hit

end ProximityGap.NewtonSylvester
