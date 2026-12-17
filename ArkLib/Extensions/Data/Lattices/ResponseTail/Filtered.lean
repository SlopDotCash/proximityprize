/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (2aaefea460bb28c211da2976c1739ae6a6e44cad).
-/
module

public import ArkLib.Extensions.Data.Lattices.ResponseTail.Ring
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Response tails under uniform sampling and filtering

For fixed weights, uniform signs give the response bound of [DBKVBGLZT26, Appendix K.1,
Lemma K.3]. A filter can correlate signs with each other and with the support. We bound the
number of bad draws before filtering and divide by a lower bound on the accepted set size.
The resulting bound loses a factor of $1/ρ$ when the filter accepts a fraction at least $ρ$.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices

open Finset Real
open scoped BigOperators

/-- If every bad accepted draw satisfies `P`, the uniform probability of a bad draw in `A`
is at most the ambient indicator bound for `P` divided by the acceptance lower bound `ρ`. -/
theorem pr_bad_accepted_le {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A : Finset Ω) [SampleableType ↥A] (bad P : Ω → Prop) [DecidablePred P]
    (hbad : ∀ z ∈ A, bad z → P z) {ρ ε : ℝ} (hρ : 0 < ρ)
    (hA : ρ * Fintype.card Ω ≤ A.card)
    (hP : (𝔼 z, if P z then (1 : ℝ) else 0) ≤ ε) :
    Pr{let z ← $ᵗ ↥A}[bad z.val] ≤ ENNReal.ofReal (ε / ρ) := by
  classical
  rw [SampleableType.prEvent_uniformSample_eq_ofReal, Fintype.card_coe, univ_eq_attach,
    filter_attach bad, card_map, card_attach]
  have hsub : A.filter bad ⊆ univ.filter P := by
    intro z hz
    obtain ⟨hzA, hb⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, hbad z hzA hb⟩
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hP
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((univ.filter P).card : ℝ) / (ρ * Fintype.card Ω) :=
      div_le_div₀ (by positivity) (Nat.cast_le.mpr (card_le_card hsub)) (by positivity) hA
    _ ≤ _ := by
      rw [mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right hP hρ.le

variable {ι : Type} [Fintype ι] {U : Type*} [Fintype U] {V t : ℝ}

/-- A single uniform sign vector drives every output. Each row has squared norm at most `V`. -/
theorem pr_exists_abs_signedSum_gt_le [SampleableType (ι → Bool)] (a : U → ι → ℝ)
    (ha : ∀ j, ∑ i, a j i ^ 2 ≤ V) (hV : 0 < V) (ht : 0 ≤ t) :
    Pr{let s ← $ᵗ (ι → Bool)}[∃ j, t < |signedSum (a j) s|] ≤
      ENNReal.ofReal (2 * Fintype.card U * exp (-(t ^ 2) / (2 * V))) := by
  classical
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  have h := prob_exists_abs_signedSum_gt_le a ha hV ht
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  exact ENNReal.ofReal_le_ofReal h

/-- Draw uniformly from the accepted support and sign pairs. The squared norm bound holds
for every support and output. Acceptance can depend on the entire pair. -/
theorem pr_exists_abs_signedSum_gt_le_of_accepted [DecidableEq ι]
    {S : Type} [Fintype S] [Nonempty S]
    (A : Finset (S × (ι → Bool))) [SampleableType ↥A] {ρ : ℝ} (hρ : 0 < ρ)
    (hA : ρ * Fintype.card (S × (ι → Bool)) ≤ A.card)
    (a : S → U → ι → ℝ) (ha : ∀ x j, ∑ i, a x j i ^ 2 ≤ V) (hV : 0 < V) (ht : 0 ≤ t) :
    Pr{let z ← $ᵗ ↥A}[∃ j, t < |signedSum (a z.val.1 j) z.val.2|] ≤
      ENNReal.ofReal (2 * Fintype.card U * exp (-(t ^ 2) / (2 * V)) / ρ) :=
  pr_bad_accepted_le A _ (fun z ↦ ∃ j, t < |signedSum (a z.1 j) z.2|)
    (fun _ _ h ↦ h) hρ hA (prob_exists_abs_signedSum_gt_le_of_uniform a ha hV ht)

/-- For a uniform accepted draw, bound the probability that any centered coefficient of
the ring response exceeds `t` in magnitude. Each challenge block has squared norm at most
`κ`, and each source coefficient has magnitude at most `β`. -/
theorem pr_exists_abs_signedResponse_gt_le_of_accepted
    {S B : Type} [Fintype S] [Nonempty S] [Fintype B] [DecidableEq B]
    {α : ℕ} {ρ κ β : ℝ} (m : ℕ) [Fact m.Prime]
    (A : Finset (S × (B × Fin (2 ^ α) → Bool))) [SampleableType ↥A] (hρ : 0 < ρ)
    (hA : ρ * Fintype.card (S × (B × Fin (2 ^ α) → Bool)) ≤ A.card)
    (c : S → B → Fin (2 ^ α) → ℤ) (x : B → Fin (2 ^ α) → ℤ)
    (hc : ∀ r b, ∑ i, (c r b i : ℝ) ^ 2 ≤ κ)
    (hx : ∀ b i, |(x b i : ℝ)| ≤ β)
    (hV : 0 < Fintype.card B * κ * β ^ 2) (ht : 0 ≤ t) :
    Pr{let z ← $ᵗ ↥A}[∃ u : Fin (2 ^ α),
      t < |(((signedResponse m (c z.val.1) x z.val.2).1.coeff u.val).valMinAbs : ℝ)|] ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ α *
        exp (-(t ^ 2) / (2 * (Fintype.card B * κ * β ^ 2))) / ρ) := by
  let shift (u : Fin (2 ^ α)) (b : B) (v : Fin (2 ^ α)) :=
    negacyclicShift (fun i ↦ (x b i : ℝ)) v u
  have hshift (u : Fin (2 ^ α)) (b : B) (v : Fin (2 ^ α)) : |shift u b v| ≤ β := by
    unfold shift negacyclicShift
    split <;> simpa using hx b (u - v)
  let a (r : S) (u : Fin (2 ^ α)) (p : B × Fin (2 ^ α)) :=
    (c r p.1 p.2 : ℝ) * shift u p.1 p.2
  have ha (r : S) (u : Fin (2 ^ α)) : ∑ p, a r u p ^ 2 ≤ Fintype.card B * κ * β ^ 2 :=
    sum_sq_mul_le_card_mul (fun b v ↦ (c r b v : ℝ)) (shift u) (hc r) (hshift u)
  have h := pr_exists_abs_signedSum_gt_le_of_accepted A hρ hA a ha hV ht
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  refine (prEvent_mono _ _ _ ?_).trans h
  rintro z ⟨u, hu⟩
  exact ⟨u, hu.trans_le (abs_valMinAbs_signedResponse_le m (c z.val.1) x z.val.2 u)⟩

end ArkLib.Lattices
