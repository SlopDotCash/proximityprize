/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaTaylorRestoration

/-! # Extracting one Taylor coefficient simultaneously at all sites

Keep direction variables independent while using a new univariate
parameter to separate the diagonal from the strictly triangular terms.
Several monomials may have the same weight. Their direction monomials
distinguish them even in the highest coefficient. -/

set_option autoImplicit false

namespace ProximityGap.McaTriangularLayer

open Polynomial
noncomputable section

variable {R σ : Type*} [CommRing R]

/-- A coefficient at a specified upper bound on the degree. -/
def Top (p : R[X]) (n : ℕ) (a : R) : Prop := p.natDegree ≤ n ∧ p.coeff n = a

theorem Top.mul {p q : R[X]} {i j : ℕ} {a b : R}
    (hp : Top p i a) (hq : Top q j b) : Top (p * q) (i + j) (a * b) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]

theorem Top.pow {p : R[X]} {i : ℕ} {a : R} (hp : Top p i a) (m : ℕ) :
    Top (p ^ m) (i * m) (a ^ m) := by
  induction m with
  | zero => simp [Top]
  | succ m ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact ih.mul hp

theorem Top.prod {s : Finset σ} {p : σ → R[X]} {w : σ → ℕ} {a : σ → R}
    (h : ∀ i, Top (p i) (w i) (a i)) :
    Top (∏ i ∈ s, p i) (∑ i ∈ s, w i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Top]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

def grade (w : σ → ℕ) (d : σ →₀ ℕ) := ∑ i ∈ d.support, w i * d i

variable (φ : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R))
    (T : R) (w j : σ → ℕ)
    (hc : ∀ a, φ (MvPolynomial.C a) = C (MvPolynomial.C a))
    (hx : ∀ i, Top (φ (MvPolynomial.X i)) (w i)
      (MvPolynomial.C (T ^ j i) * MvPolynomial.X i))

include hc hx in
theorem diagonal (d : σ →₀ ℕ) (a : R) :
    Top (φ (MvPolynomial.monomial d a)) (grade w d)
      (MvPolynomial.monomial d (a * T ^ grade j d)) := by
  have h := Top.prod (s := d.support) fun i => (hx i).pow (d i)
  have h' : Top (φ (MvPolynomial.C a)) 0 (MvPolynomial.C a) := by simp [hc, Top]
  have ha := h'.mul h
  rw [zero_add] at ha
  simp only [mul_pow, ← pow_mul, ← map_pow, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_pow_eq_pow_sum, MvPolynomial.prod_X_pow_eq_monomial,
    ← map_mul, MvPolynomial.C_mul_monomial, mul_one] at ha
  exact ha

include hc hx in
theorem read_top (p : MvPolynomial σ R) (d : σ →₀ ℕ) (hd : d ∈ p.support)
    (h : ∀ u ∈ p.support, grade w u ≤ grade w d) :
    ((φ p).coeff (grade w d)).coeff d =
      p.coeff d * T ^ grade j d := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, finsetSum_coeff, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single_of_mem d hd]
  · rw [(diagonal φ T w j hc hx d _).2, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro u hu hne
    have htop := diagonal φ T w j hc hx u (p.coeff u)
    rcases (h u hu).eq_or_lt with he | hl
    · rw [← he, htop.2]
      simp [MvPolynomial.coeff_monomial, hne]
    · rw [coeff_eq_zero_of_natDegree_lt (htop.1.trans_lt hl)]
      simp

/-- Coordinate zero is the scalar. Coordinates one through four are
the value and the first three divided jets. -/
abbrev Dir := Fin 5

def countJet (i : Dir) : ℕ := if i.val = 0 then 0 else 1

def prev (i : Dir) : Dir := ⟨i.val - 1, by omega⟩

/-- Substitute ξ, slope * ξ + T U₀, U₀ + T U₁, U₁ + T U₂, U₂ + T U₃. -/
def change (t slope : R) : MvPolynomial Dir R →+* MvPolynomial Dir R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    if i.val = 0 then MvPolynomial.X i else
      MvPolynomial.C t * MvPolynomial.X i +
        MvPolynomial.C (if i.val = 1 then slope else 1) * MvPolynomial.X (prev i)

def scale : MvPolynomial Dir R →+* Polynomial (MvPolynomial Dir R) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun i => C (MvPolynomial.X i) * X ^ i.val

@[simp] theorem scale_C (a : R) :
    scale (MvPolynomial.C a) = C (MvPolynomial.C a) := by
  simp [scale]

@[simp] theorem scale_X (i : Dir) :
    scale (MvPolynomial.X i : MvPolynomial Dir R) = C (MvPolynomial.X i) * X ^ i.val := by
  simp [scale]

theorem change_C (t slope a : R) :
    (scale.comp (change t slope)) (MvPolynomial.C a) = C (MvPolynomial.C a) := by
  simp [change]

theorem change_X (t slope : R) (i : Dir) :
    Top ((scale.comp (change t slope)) (MvPolynomial.X i)) i.val
      (MvPolynomial.C (t ^ countJet i) * MvPolynomial.X i) := by
  by_cases h : i.val = 0
  · have hi : i = 0 := Fin.ext h
    subst i
    simp [Top, change, countJet]
  · have hp : (prev i).val < i.val := by simp [prev]; omega
    simp only [RingHom.comp_apply, change, MvPolynomial.eval₂Hom_X',
      map_add, map_mul, scale_C, scale_X, countJet, h, ↓reduceIte, pow_one, ← mul_assoc]
    simp only [← map_mul C]
    refine ⟨natDegree_add_le _ _ |>.trans (max_le (natDegree_C_mul_X_pow_le _ _)
      ((natDegree_C_mul_X_pow_le _ _).trans hp.le)), ?_⟩
    simp only [coeff_add, coeff_C_mul_X_pow, hp.ne', ↓reduceIte, add_zero]

/-- Extract the same coefficient for every slope. -/
theorem divide (t slope : R) (p : MvPolynomial Dir R) (m : ℕ)
    (hit : MvPolynomial.C (t ^ m) ∣ change t slope p)
    (d : Dir →₀ ℕ) (hd : d ∈ p.support)
    (h : ∀ u ∈ p.support, grade Fin.val u ≤ grade Fin.val d) :
    t ^ m ∣ p.coeff d * t ^ grade countJet d := by
  rw [← read_top _ _ _ _ (change_C t slope) (change_X t slope) p d hd h]
  obtain ⟨q, hq⟩ := hit
  rw [RingHom.comp_apply, hq, map_mul, scale_C, coeff_C_mul, MvPolynomial.coeff_C_mul]
  exact dvd_mul_right _ _

open McaTaylorRestoration (expand)

/-- Full contact followed by restoration, for coefficients polynomial
in the site variable. Slopes can be chosen independently at every hit.
The input inequalities are uniform over the support of each layer. -/
theorem restore_on_chart {F : Type*} [Field F] (sites : Finset F)
    (a : Dir → F[X]) (slope : F → F[X]) (j : Dir)
    {f g : MvPolynomial Dir F[X]} (hf : f ≠ 0) (i μ D m : ℕ) (hD : D ≤ sites.card)
    (bounds : ∀ r < μ + i, ∀ d ∈ ((expand a (f ^ i * g)).coeff r).support,
      grade countJet d ≤ r ∧
        (((expand a (f ^ i * g)).coeff r).coeff d).natDegree + grade countJet d * D +
          (μ + i - 1) * (sites.card - D) < m * sites.card)
    (chart : ∀ r < μ + i, ∀ x ∈ sites, MvPolynomial.C ((X - C x) ^ m) ∣
      change (X - C x) (slope x) ((expand a (f ^ i * g)).coeff r)) :
    X ^ μ ∣ expand a ((MvPolynomial.pderiv j f) ^ i * g) := by
  apply McaTaylorRestoration.restore_from_contact sites a j hf i μ D m hD
  intro r hr _ hn
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image _ (grade (Fin.val : Dir → ℕ))
    (MvPolynomial.support_nonempty.mpr hn)
  have ⟨hrd, hw⟩ := bounds r hr d hd
  refine ⟨_, _, MvPolynomial.mem_support_iff.mp hd, hrd, hw, ?_⟩
  intro x hx
  exact divide _ _ _ _ (chart r hr x hx) d hd hmax

end
end ProximityGap.McaTriangularLayer
