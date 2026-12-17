/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeConditionedPipeline

/-! # Quadratic ownership bounds for actual mixed Hasse interpolation

The existing conditioned surface charges each pair of core owners by
`drop^2 * (s+1)`. This module allows any pointwise quadratic majorant of
its exact local row count. The first and second ownership moments supply
an actual nonzero interpolation surface, in every characteristic.
The construction reuses the mixed-Hasse and ownership APIs of
`SecondPrimeResidualAccounting`; it changes their numerical row estimate.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.QuadraticOwnershipSurface
open Finset Polynomial
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline
open SecondPrimeQuarticInterpolation HalfSuccessorJetInterpolation

/-- An integer quadratic majorant, with the linear saving on the left. -/
structure Envelope where
  scale : ℕ
  offset : ℕ
  slope : ℕ
  pair : ℕ

/-- The full numerical conditions for an actual conditioned interpolant. -/
def Room (k : Shape) (E : Envelope) (n d t c p : ℕ) : Prop :=
  0 < k.weight t d p ∧ k.drop * p ≤ k.r ∧ k.r ≤ k.s + 1 ∧ 0 < E.scale ∧
  (∀ m < p + 1, E.scale * rows k.s (k.r - k.drop * m) + E.slope * m ≤
    E.offset + E.pair * m ^ 2) ∧
  n * E.offset + E.pair * (p * c + p * (p - 1) * d) <
    E.scale * cols k.s k.b d (k.weight t d p) + E.slope * (p * c)

instance (k : Shape) (E : Envelope) (n d t c p : ℕ) :
    Decidable (Room k E n d t c p) := by unfold Room; infer_instance

/-- Integer cubic majorant underlying the sharper envelopes. It is valid
between every pair of adjacent integers, including outside that pair. -/
theorem cubic_majorant (m a p : ℕ) (hmp : m ≤ p) :
    (m : ℤ)^3 + (((2*a+1)*p+a*(a+1) : ℕ) : ℤ)*m ≤
      ((p+2*a+1 : ℕ) : ℤ)*m^2 + (p*a*(a+1) : ℕ) := by
  have hadj : 0 ≤ ((m : ℤ)-a)*((m : ℤ)-a-1) := by
    by_cases hm : m ≤ a
    · have h1 : (m : ℤ)-a ≤ 0 := by omega
      have h2 : (m : ℤ)-a-1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have h1 : 0 ≤ (m : ℤ)-a := by omega
      have h2 : 0 ≤ (m : ℤ)-a-1 := by omega
      exact mul_nonneg h1 h2
  have hprod := mul_nonneg hadj (show 0 ≤ (p : ℤ)-m by omega)
  push_cast
  nlinarith only [hprod]

/-- A strict quadratic row budget constructs the surface, with all sections
of sufficient agreement and bounded core ownership as actual roots. -/
theorem exists_surface_count {K : Type} [Field K] {ι : Type*} [Fintype ι] (dom : ι ↪ K)
    (u v : ι → K) {r b s drop d t w p c : ℕ} (E : Envelope) (own : ι → ℕ) (hown : ∀ x, own x ≤ p)
    (hsum : ∑ x, own x = p * c) (hsq : ∑ x, own x ^ 2 ≤ p * c + p * (p - 1) * d)
    (hw : 0 < w) (hdrop : drop * p ≤ r) (hrs : r ≤ s + 1) (hwt : w ≤ r * t - p * drop * d)
    (hscale : 0 < E.scale)
    (hlocal : ∀ m ≤ p, E.scale * rows s (r - drop * m) + E.slope * m ≤
      E.offset + E.pair * m ^ 2)
    (hcount : Fintype.card ι * E.offset + E.pair * (p * c + p * (p - 1) * d) <
      E.scale * cols s b d w + E.slope * (p * c)) :
    ∃ Q : K[X][X][X], Q ≠ 0 ∧
      (∀ j i x, ((Q.coeff j).coeff i).coeff x ≠ 0 → j ≤ b ∧ i + j ≤ s ∧ x + j * d < w) ∧
      ∀ z : K, ∀ q : K[X], q.natDegree ≤ d → ∀ S : Finset ι, t ≤ S.card →
        ∑ x ∈ S, own x ≤ p * d →
        (∀ x ∈ S, q.eval (dom x) = u x + z * v x) → Q.eval₂ (evalRingHom (C z)) q = 0 := by
  classical
  have hm (x : ι) : drop * own x ≤ r := (Nat.mul_le_mul_left _ (hown x)).trans hdrop
  have hroom : Fintype.card ((x : ι) × JetRows s (r - drop * own x)) <
      Fintype.card (Monomials s b d w) := by
    rw [Fintype.card_sigma, card_cols]
    simp_rw [card_rows]
    have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hlocal (own x) (hown x))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at total
    rw [hsum] at total
    have sq := Nat.mul_le_mul_left E.pair hsq
    have count : E.scale * (∑ x, rows s (r - drop * own x)) <
        E.scale * cols s b d w := by omega
    exact (Nat.mul_lt_mul_left hscale).mp count
  obtain ⟨a, ha, _, hf⟩ := exists_order_surface dom u v (fun x => r - drop * own x) hw
    (fun x => (Nat.sub_le _ _).trans hrs) hroom
  refine ⟨surface a, surface_ne_zero ha, fun _ _ _ hq => surface_support a hq, ?_⟩
  intro z q hq S hS hov ag
  rw [surface_eval]
  apply hf z q hq S _ ag
  have add := Finset.sum_congr (s₁ := S) rfl (fun x _ => Nat.sub_add_cancel (hm x))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at add
  simp only [Finset.sum_const, smul_eq_mul] at add
  have low := Nat.mul_le_mul_left r hS
  have high := Nat.mul_le_mul_left drop hov
  rw [Nat.mul_comm S.card r] at add
  have rearrange : drop * (p * d) = p * drop * d := by ring
  omega

#print axioms cubic_majorant
#print axioms exists_surface_count
end ArkLib.ProximityGap.Frontier.QuadraticOwnershipSurface
