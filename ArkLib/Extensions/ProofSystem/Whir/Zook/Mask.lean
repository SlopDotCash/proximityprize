/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: František Silváši, Proximity Prize Contributors

Adapted from NethermindEth/ArkLibFri at 20d8b00d1aa47d366829a6a5281b9de9fda4dbd3.
-/
module

public import ArkLib.Data.CodingTheory.Basic.LinearCode
public import ArkLib.Data.Probability.Instances

/-!
# WHIR row masks and linear forms

The mask uses ordered suffix products and a right action on the message.
The linear form evaluates that mask when the two scalars at each entry commute.
Neither the row encoder nor its relation assumes a hiding or soundness bound.
-/

@[expose] public section

namespace Whir.Zook

open scoped RightActions

variable {R M ι A St D Row Col : Type} {ℓ r t k dₘ dₛ : ℕ}

/-- A state selects a matrix. This interface carries no bound on evaluation cost. -/
abbrev SuccinctLinearForm (St : Type) (t ℓ : ℕ) (M : Type) :=
  St → Matrix (Fin t) (Fin ℓ) M

section Module

variable [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]

/-- Evaluate a matrix of module elements against a column of ring elements. -/
def lcMatVec [Fintype Col] (W : Matrix Row Col M) (v : Col → R) : Row → M :=
  fun j ↦ ∑ i, W j i <• v i

/-- Right multiplication of a row of module elements by a scalar matrix. -/
def lcVecMat [Fintype Row] (v : Row → M) (Z : Matrix Row Col R) : Col → M :=
  fun j ↦ ∑ i, v i <• Z i j

/-- A nonzero scalar vector is unlikely to be killed by the sampled matrix. -/
def IsZeroEvaderR (R : Type) [Semiring R] [Module Rᵐᵒᵖ M] [SampleableType D]
    (ze : D → Matrix (Fin t) (Fin ℓ) M) (ε : ENNReal) : Prop :=
  ∀ v : Fin ℓ → R, v ≠ 0 → Pr{let ρ ←$ᵗ D}[lcMatVec (ze ρ) v = 0] ≤ ε

/-- The corresponding condition for a nonzero module vector. -/
def IsZeroEvaderM (M : Type) [AddCommMonoid M] [Module Rᵐᵒᵖ M] [SampleableType D]
    (ze : D → Matrix (Fin ℓ) (Fin t) R) (ε : ENNReal) : Prop :=
  ∀ v : Fin ℓ → M, v ≠ 0 → Pr{let ρ ←$ᵗ D}[lcVecMat v (ze ρ) = 0] ≤ ε

/-- Number of entries indexed by a message position and a power. -/
abbrev maskSize (dₘ dₛ : ℕ) := dₘ * (dₛ - 1)

/-- Combine masks with suffix products in increasing index order, including the empty suffix. -/
def suffixMask {p : ℕ} (σ : Fin (k + 1) → Fin p → R) (X : Fin k → R) : Fin p → R :=
  fun u ↦ ∑ i, σ i u * (((List.finRange k).filter fun j ↦ i.val ≤ j.val).map X).prod

/-- The constant coefficient has weight one, including when there are no variables. -/
def powerWeight (e : ℕ) (X : Fin k → R) : R :=
  if e = 0 then 1 else ∑ j, X j ^ e

/-- The mask polynomial in grouped coordinates. -/
def maskValue (σ : Fin (k + 1) → Fin (maskSize dₘ dₛ) → R) (m : Fin dₘ → M) (X : Fin k → R) : M :=
  ∑ u, m u <• ∑ e : Fin (dₛ - 1), suffixMask σ X (finProdFinEquiv (u, e)) * powerWeight e X

/-- The same weights as a single state-dependent row. -/
def maskForm (R : Type) [Semiring R] [Module Rᵐᵒᵖ M] (k dₘ dₛ : ℕ) :
    SuccinctLinearForm ((Fin k → R) × (Fin dₘ → M)) 1 (maskSize dₘ dₛ) M :=
  fun (X, m) ↦ Matrix.of fun _ ue ↦
    let (u, e) := finProdFinEquiv.symm ue
    m u <• powerWeight e X

/-- A Boolean row selects the corresponding suffix mask. -/
def rowMask {p : ℕ} (σ : Fin (k + 1) → Fin p → R) (b : Fin (2 ^ k)) : Fin p → R :=
  suffixMask σ fun j ↦ ((finFunctionFinEquiv.symm b j : ℕ) : R)

/-- Interleave the codeword symbols of the separate encoded rows. -/
def interleavedEncoding (enc : (Fin ℓ → R) × (Fin r → R) → ι → A)
    (rows : Fin (2 ^ k) → Fin ℓ → R) (rand : Fin (2 ^ k) → Fin r → R) :
    ι → Fin (2 ^ k) → A :=
  fun i b ↦ enc (rows b, rand b) i

/-- Append each row's own seed after its share of the common mask. -/
def maskedEncoding {p : ℕ} (enc : (Fin ℓ → R) × (Fin (p + r) → R) → ι → A)
    (rows : Fin (2 ^ k) → Fin ℓ → R) (σ : Fin (k + 1) → Fin p → R)
    (seed : Fin (2 ^ k) → Fin r → R) : ι → Fin (2 ^ k) → A :=
  interleavedEncoding enc rows fun b ↦ Fin.append (rowMask σ b) (seed b)

/-- Check the encoded word and the linear claim against the same witness. -/
def exactRelation (enc : (Fin ℓ → R) × (Fin r → R) → ι → A)
    (sl : SuccinctLinearForm St 1 ℓ M)
    (x : (M × St) × (ι → A)) (w : (Fin ℓ → R) × (Fin r → R)) : Prop :=
  x.2 = enc w ∧ lcMatVec (sl x.1.2) w.1 0 = x.1.1

/-- Keep the claim fixed and permit a nearby encoded word. -/
def closeRelation [Fintype ι] [Nonempty ι] [DecidableEq A]
    (enc : (Fin ℓ → R) × (Fin r → R) → ι → A) (sl : SuccinctLinearForm St 1 ℓ M)
    (δ : ℚ≥0) (x : (M × St) × (ι → A)) (w : ((Fin ℓ → R) × (Fin r → R)) × (ι → A)) : Prop :=
  δᵣ(x.2, w.2) ≤ δ ∧ exactRelation enc sl (x.1, w.2) w.1

/-- Every row of a masked encoding determines the corresponding input pair
when the encoder is injective. No injectivity of the mask parametrization is needed. -/
theorem masked_row_eq_iff {p : ℕ}
    (enc : (Fin ℓ → R) × (Fin (p + r) → R) → ι → A) (h : Function.Injective enc)
    (rows rows' : Fin (2 ^ k) → Fin ℓ → R) (σ τ : Fin (k + 1) → Fin p → R)
    (s t : Fin (2 ^ k) → Fin r → R) (b : Fin (2 ^ k)) :
    (∀ i, maskedEncoding enc rows σ s i b = maskedEncoding enc rows' τ t i b) ↔
      rows b = rows' b ∧ rowMask σ b = rowMask τ b ∧ s b = t b := by
  constructor
  · intro H
    have eq := h (a₁ := (rows b, Fin.append (rowMask σ b) (s b)))
      (a₂ := (rows' b, Fin.append (rowMask τ b) (t b))) (funext H)
    have e := congrArg Prod.snd eq
    refine ⟨congrArg Prod.fst eq, funext fun j ↦ ?_, funext fun j ↦ ?_⟩
    · simpa using congrFun e (Fin.castAdd r j)
    · simpa using congrFun e (Fin.natAdd p j)
  · rintro ⟨e, f, g⟩ i
    simp only [maskedEncoding, interleavedEncoding, e, f, g]

/-- Remove the auxiliary codeword in the close relation. The original witness
must explain the claimed linear value even at positive decoding radius. -/
theorem exists_close_iff [Fintype ι] [Nonempty ι] [DecidableEq A]
    (enc : (Fin ℓ → R) × (Fin r → R) → ι → A) (sl : SuccinctLinearForm St 1 ℓ M)
    (δ : ℚ≥0) (x : (M × St) × (ι → A)) (w : (Fin ℓ → R) × (Fin r → R)) :
    (∃ y, closeRelation enc sl δ x (w, y)) ↔
      δᵣ(x.2, enc w) ≤ δ ∧ lcMatVec (sl x.1.2) w.1 0 = x.1.1 := by
  constructor
  · rintro ⟨y, h, eq, claim⟩
    change y = enc w at eq
    subst y
    exact ⟨h, claim⟩
  · exact fun ⟨h, claim⟩ ↦ ⟨enc w, h, rfl, claim⟩

/-- Since the action is on the right, applying the form multiplies the power
before the suffix. Entrywise commutation is sufficient to swap that order. -/
theorem maskForm_apply_of_commute
    (σ : Fin (k + 1) → Fin (maskSize dₘ dₛ) → R) (m : Fin dₘ → M) (X : Fin k → R)
    (h : ∀ u : Fin dₘ, ∀ e : Fin (dₛ - 1),
      Commute (powerWeight e X) (suffixMask σ X (finProdFinEquiv (u, e)))) :
    lcMatVec (maskForm R k dₘ dₛ (X, m)) (suffixMask σ X) 0 =
      maskValue (dₛ := dₛ) σ m X := by
  unfold lcMatVec maskValue
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin dₘ × Fin (dₛ - 1) ≃ _),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.op_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [maskForm, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [← mul_smul, ← MulOpposite.op_mul, (h u e).eq]

end Module

/-- Over a commutative semiring the grouped polynomial and the succinct row agree. -/
theorem maskForm_apply [CommSemiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
    (σ : Fin (k + 1) → Fin (maskSize dₘ dₛ) → R) (m : Fin dₘ → M) (X : Fin k → R) :
    lcMatVec (maskForm R k dₘ dₛ (X, m)) (suffixMask σ X) 0 =
      maskValue (dₛ := dₛ) σ m X :=
  maskForm_apply_of_commute (dₛ := dₛ) σ m X fun _ _ ↦ mul_comm _ _

end Whir.Zook
