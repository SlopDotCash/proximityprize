/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Lean.Elab.Tactic.Omega

/-! # Dimension loss for bounded-degree rational-pencil chains

The endpoint bound counts every independent endpoint, rather than merely
bounding the length of one nonzero chain. No separability is assumed.
-/

noncomputable section
namespace ProximityGap.PrizeHeightloss
open Polynomial Module Submodule
variable {K : Type*} [Field K]

/-- The polynomial starting points of length `l` chains for multiplication by `a/b`. -/
def chain (V : Submodule K K[X]) (a b : K[X]) : ℕ → Submodule K K[X]
  | 0 => V
  | l + 1 => V ⊓ ((chain V a b l).map (LinearMap.mulLeft K b)).comap
      (LinearMap.mulLeft K a)

theorem chain_le (V : Submodule K K[X]) (a b : K[X]) (l : ℕ) :
    chain V a b l ≤ V := by
  cases l with
  | zero => exact le_rfl
  | succ l => exact inf_le_left

/-- Multiplication identifies a chain step with an actual intersection of images. -/
theorem chain_step_map (V : Submodule K K[X]) (a b : K[X]) (l : ℕ) :
    (chain V a b (l + 1)).map (LinearMap.mulLeft K a) =
      V.map (LinearMap.mulLeft K a) ⊓
        (chain V a b l).map (LinearMap.mulLeft K b) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv.1, rfl⟩, hv.2⟩
  · rintro ⟨⟨v, hv, rfl⟩, hb⟩
    exact ⟨v, ⟨hv, hb⟩, rfl⟩

/-- Actual polynomial pencil growth controls every chain codimension. -/
theorem chain_loss (V : Submodule K K[X]) [FiniteDimensional K V]
    (a b : K[X]) (ha : a ≠ 0) (hb : b ≠ 0) (c : ℕ)
    (hg : finrank K ((V.map (LinearMap.mulLeft K a) ⊔
      V.map (LinearMap.mulLeft K b) : Submodule K K[X])) ≤ finrank K V + c) (l : ℕ) :
    finrank K V ≤ finrank K (chain V a b l) + c * l := by
  have ia : Function.Injective (LinearMap.mulLeft K a) := fun _ _ h => mul_left_cancel₀ ha h
  have ib : Function.Injective (LinearMap.mulLeft K b) := fun _ _ h => mul_left_cancel₀ hb h
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    let W := chain V a b l
    let _ : FiniteDimensional K W := Submodule.finiteDimensional_of_le (chain_le V a b l)
    have hmono : W.map (LinearMap.mulLeft K b) ≤ V.map (LinearMap.mulLeft K b) :=
      Submodule.map_mono (chain_le V a b l)
    have hm := Submodule.finrank_mono (sup_le_sup_left hmono (V.map (LinearMap.mulLeft K a)))
    have hid := (V.map (LinearMap.mulLeft K a)).finrank_sup_add_finrank_inf_eq
      (W.map (LinearMap.mulLeft K b))
    have hVa := (Submodule.equivMapOfInjective (LinearMap.mulLeft K a) ia V).finrank_eq
    have hWb := (Submodule.equivMapOfInjective (LinearMap.mulLeft K b) ib W).finrank_eq
    have hCa := (Submodule.equivMapOfInjective (LinearMap.mulLeft K a) ia
      (chain V a b (l + 1))).finrank_eq
    rw [chain_step_map] at hCa
    dsimp only [W] at hm hid hWb
    change finrank K V ≤ finrank K (chain V a b (l + 1)) + c * (l + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Chain starting points are divisible by the entire denominator power. -/
theorem chain_dvd (V : Submodule K K[X]) (a b : K[X])
    (hab : IsCoprime a b) (l : ℕ) {v : K[X]} (hv : v ∈ chain V a b l) :
    b ^ l ∣ v := by
  induction l generalizing v with
  | zero => simp
  | succ l ih =>
    obtain ⟨w, hw, heq⟩ := hv.2
    change b * w = a * v at heq
    have hd : b ^ (l + 1) ∣ a * v := by
      rw [← heq, pow_succ']
      exact mul_dvd_mul_left b (ih hw)
    exact (hab.symm.pow_left).dvd_of_dvd_mul_left hd

/-- A subspace of degree less than `n` has dimension at most `n`. -/
theorem finrank_le_of_degree (W : Submodule K K[X]) (n : ℕ)
    (hW : W ≤ degreeLT K n) : finrank K W ≤ n := by
  have h := Submodule.finrank_mono hW
  have hd : finrank K (degreeLT K n) = n := by
    rw [finrank_eq_card_basis (degreeLT.basis K n), Fintype.card_fin]
  exact hd ▸ h

/-- Independent multiples spend degree as well as one dimension each.
The subtraction is truncated; this includes the zero-space case. -/
theorem divisible_space_bound (W : Submodule K K[X]) (P : K[X]) (hP : P ≠ 0)
    (e : ℕ) (hdeg : ∀ v ∈ W, v.natDegree ≤ e)
    (hdvd : ∀ v ∈ W, P ∣ v) : finrank K W ≤ e + 1 - P.natDegree := by
  let Q := W.comap (LinearMap.mulLeft K P)
  have hQ : Q ≤ degreeLT K (e + 1 - P.natDegree) := by
    intro q hq
    by_cases hz : q = 0
    · simp [hz]
    have h := hdeg (P * q) hq
    rw [natDegree_mul hP hz] at h
    apply mem_degreeLT.mpr
    rw [← natDegree_lt_iff_degree_lt hz]
    omega
  have heq : Q.map (LinearMap.mulLeft K P) = W := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hv
      obtain ⟨q, rfl⟩ := hdvd v hv
      exact ⟨q, hv, rfl⟩
  have hi : Function.Injective (LinearMap.mulLeft K P) := fun _ _ h => mul_left_cancel₀ hP h
  have hf := (Submodule.equivMapOfInjective (LinearMap.mulLeft K P) hi Q).finrank_eq
  rw [heq] at hf
  exact hf ▸ finrank_le_of_degree Q _ hQ

/-- The all-degree capacity bound on rational-pencil chains. -/
theorem chain_capacity (V : Submodule K K[X]) (a b : K[X]) (hb : b ≠ 0)
    (hab : IsCoprime a b) (e : ℕ) (hdeg : ∀ v ∈ V, v.natDegree ≤ e) (l : ℕ) :
    finrank K (chain V a b l) ≤ e + 1 - l * b.natDegree := by
  have h := divisible_space_bound (chain V a b l) (b ^ l) (pow_ne_zero l hb) e
    (fun v hv => hdeg v (chain_le V a b l hv))
    (fun _ hv => chain_dvd V a b hab l hv)
  simpa only [natDegree_pow, Nat.mul_comm] using h

/-- A uniform, unconditional lower constraint on actual pencil growth.
Orient the pencil so that the denominator has the larger degree. -/
theorem pencil_growth_capacity (V : Submodule K K[X]) [FiniteDimensional K V]
    (a b : K[X]) (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (e c : ℕ) (hdeg : ∀ v ∈ V, v.natDegree ≤ e)
    (hg : finrank K ((V.map (LinearMap.mulLeft K a) ⊔
      V.map (LinearMap.mulLeft K b) : Submodule K K[X])) ≤ finrank K V + c) (l : ℕ) :
    finrank K V ≤ c * l + (e + 1 - l * b.natDegree) := by
  have h₁ := chain_loss V a b ha hb c hg l
  have h₂ := chain_capacity V a b hb hab e hdeg l
  omega

#print axioms chain_step_map
#print axioms chain_loss
#print axioms divisible_space_bound
#print axioms chain_capacity
#print axioms pencil_growth_capacity
end ProximityGap.PrizeHeightloss
