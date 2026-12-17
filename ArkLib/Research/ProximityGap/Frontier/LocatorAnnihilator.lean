/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

/-!
# Squarefree annihilators of locator checks

Work in the module after quotienting by all the received-line relations.
The descent uses a functional on a quotient vector space, so even a persistent
joint component needs no genericity or reducedness assumption.
-/
noncomputable section
open Finset Polynomial
namespace ProximityGap.LocatorAnnihilator

variable {K I D J R M : Type} [Field K] [Fintype D]
  [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

/-- Agreement with a linear code on a given set. -/
def fits (G : I → D → K) (s : Finset I) (w : I → K) : Prop :=
  ∃ t : D → K, ∀ i ∈ s, ∑ j, G i j * t j = w i

/-- Nonjoint labels. The second row cannot be explained on the same sites. -/
def bad (G : I → D → K) (u v : I → K) (A : ℕ) (a : K) : Prop :=
  ∃ s : Finset I, A ≤ s.card ∧ fits G s (fun i => u i + v i * a) ∧ ¬ fits G s v

/-- Locator evaluations outside the candidate support. -/
def outside (R : Type) [CommRing R] [Module R M] (L : I → M) (s : Finset I) : Submodule R M :=
  Submodule.span R {x | ∃ i, i ∉ s ∧ L i = x}

private theorem erase_step (L : I → M) (g : I → R) (rel : ∀ i, g i • L i = 0)
    [DecidableEq I] (s : Finset I) (i : I) (x : M) (hx : x ∈ outside R L (s.erase i)) :
    g i • x ∈ outside R L s := by
  induction hx using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨j,hj,rfl⟩ := hm
    by_cases h : j = i
    · subst j
      rw [rel]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨j, fun hj' => hj (mem_erase.mpr ⟨h,hj'⟩), rfl⟩)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul a m _ h => rw [smul_comm]; exact Submodule.smul_mem _ a h

/-- An abstract row-check presentation. In the full locator module, the small-set
condition is interpolation, and the last two identities are parity checks. -/
structure Presentation (G : I → D → K) (u v : I → K) (A : ℕ)
    (L : I → M) (z : R) (τ : J → M) where
  t : D → R
  rel : ∀ i, ((∑ j, G i j • t j) - algebraMap K R (u i) - v i • z) • L i = 0
  few : ∀ s : Finset I, s.card < A → ∀ j, τ j ∈ outside R L s
  joint : ∀ s, fits G s v → ∀ j, τ j ∈ outside R L s
  hit : ∀ s a, fits G s (fun i => u i + v i * a) →
    ∀ j, (z - algebraMap K R a) • τ j ∈ outside R L s

variable {G : I → D → K} {u v : I → K} {A : ℕ}
    {L : I → M} {z : R} {τ : J → M}

section
variable [Finite I]

/-- A vanishing polynomial needs only simple roots, even at labels with extra hits. -/
theorem kills_of_vanish (P : Presentation G u v A L z τ) (p : K[X])
    (hp : ∀ a, bad G u v A a → p.eval a = 0) (j : J) :
    aeval z p • τ j = 0 := by
  classical
  let _ := Fintype.ofFinite I
  let q := aeval z p • τ j
  let g := fun i => (∑ d, G i d • P.t d) - algebraMap K R (u i) - v i • z
  have descend (s : Finset I) : q ∈ outside R L s := by
    refine Finset.strongInductionOn s ?_
    intro s ih
    by_cases hs : s.card < A
    · exact Submodule.smul_mem _ _ (P.few s hs j)
    by_cases hv : fits G s v
    · exact Submodule.smul_mem _ _ (P.joint s hv j)
    by_contra hn
    let N := (outside R L s).restrictScalars K
    have hq : N.mkQ q ≠ 0 := fun h => hn ((Submodule.Quotient.mk_eq_zero N).mp h)
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hq
    let ψ := φ.comp N.mkQ
    have hψ : ψ q = 1 := hφ
    have hfit : fits G s (fun i => u i + v i * ψ (z • q)) := by
      refine ⟨fun d => ψ (P.t d • q), ?_⟩
      intro i hi
      have hmem : g i • q ∈ N := erase_step L g P.rel s i q
        (ih _ (erase_ssubset hi))
      have hh : ψ (g i • q) = 0 := by
        change φ (N.mkQ _) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hmem, map_zero]
      simp only [g, sub_smul, sum_smul, smul_assoc, IsScalarTower.algebraMap_smul,
        map_sub, map_sum, map_smul, hψ, smul_eq_mul, mul_one] at hh
      exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hh)
    have hb : bad G u v A (ψ (z • q)) := ⟨s, le_of_not_gt hs, hfit, hv⟩
    obtain ⟨r,hr⟩ := (Polynomial.dvd_iff_isRoot.mpr (hp _ hb))
    apply hn
    unfold q
    rw [hr, mul_comm, map_mul, map_sub, aeval_X, aeval_C, mul_smul]
    exact Submodule.smul_mem _ _ (P.hit _ _ hfit j)
  have hzero : outside R L univ = ⊥ := by
    simp [outside]
  have H := descend univ
  rw [hzero] at H
  exact H

/-- An evaluation functional retaining one nonjoint check. -/
def detects (z : R) (τ : J → M) (a : K) : Prop :=
  ∃ (j : J) (φ : M →ₗ[K] K), φ (τ j) ≠ 0 ∧ ∀ m, φ (z • m) = a * φ m

/-- Equality of the annihilator with the vanishing ideal of the bad scalars. -/
theorem kills_iff (P : Presentation G u v A L z τ)
    (hd : ∀ a, bad G u v A a → detects z τ a) (p : K[X]) :
    (∀ j, aeval z p • τ j = 0) ↔ ∀ a, bad G u v A a → p.eval a = 0 := by
  refine ⟨?_, kills_of_vanish P p⟩
  intro hk a ha
  obtain ⟨j,φ,hj,hφ⟩ := hd a ha
  have H (r : K[X]) : φ (aeval z r • τ j) = r.eval a * φ (τ j) := by
    induction r using Polynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, add_smul, map_add, hp, hq, eval_add, add_mul]
    | monomial n b ih =>
      rw [pow_succ', mul_left_comm, map_mul, aeval_X, mul_smul, hφ, ih,
        eval_mul (p := X), eval_X, mul_assoc]
  have he := H p
  rw [hk j, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hj

/-- The monic generator for a finite exact census. -/
theorem kills_iff_product_dvd (P : Presentation G u v A L z τ)
    (hd : ∀ a, bad G u v A a → detects z τ a) (p : K[X])
    (B : Finset K) (hB : ∀ a, a ∈ B ↔ bad G u v A a) :
    (∀ j, aeval z p • τ j = 0) ↔ (∏ a ∈ B, (X - C a)) ∣ p := by
  rw [kills_iff P hd]
  constructor
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    · exact fun a ha => Polynomial.dvd_iff_isRoot.mpr (h a ((hB a).mp ha))
  · intro h a ha
    exact Polynomial.dvd_iff_isRoot.mp
      ((Finset.dvd_prod_of_mem (fun x => X - C x) ((hB a).mpr ha)).trans h)

end

variable [Fintype I]

/-- A vector-valued parity row applied to a word. -/
def syndrome (Q : I → M) (w : I → K) : M := ∑ i, w i • Q i

private theorem fits_syndrome (Q : I → M) (w : I → K) (s : Finset I)
    (hQ : ∀ i, ∀ s : Finset I, i ∉ s → Q i ∈ outside R L s)
    (hG : ∀ d, ∑ i, G i d • Q i = 0) (h : fits G s w) :
    syndrome Q w ∈ outside R L s := by
  obtain ⟨t, ht⟩ := h
  have hz : ∑ i, (∑ d, G i d * t d) • Q i = 0 := by
    simp only [sum_smul]
    rw [sum_comm]
    apply sum_eq_zero
    intro d _
    simp_rw [mul_comm (G _ d) (t d), mul_smul, ← smul_sum, hG, smul_zero]
  unfold syndrome
  rw [← sub_zero (∑ i, w i • Q i), ← hz, ← sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ s
  · rw [ht i hi, sub_self]; exact Submodule.zero_mem _
  · exact Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _ (hQ i s hi))
      (Submodule.smul_of_tower_mem _ _ (hQ i s hi))

/-- Build the support identities from dual-code rows, per-site relations and
the interpolation rank of the missed sites. -/
def fromParity (t : D → R) (z : R) (weights : J → I → K)
    (rel : ∀ i, ((∑ d, G i d • t d) - algebraMap K R (u i) - v i • z) • L i = 0)
    (hG : ∀ j d, ∑ i, G i d • (weights j i • L i) = 0)
    (hspan : ∀ s : Finset I, s.card < A → ∀ i, L i ∈ outside R L s) :
    Presentation G u v A L z (fun j => syndrome (fun i => weights j i • L i) v) where
  t := t
  rel := rel
  few := by
    intro s hs j
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _
      (Submodule.smul_of_tower_mem _ _ (hspan s hs i))
  joint := by
    intro s hs j
    exact fits_syndrome _ v s (fun i _ hi => Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩)) (hG j) hs
  hit := by
    intro s a hs j
    let Q := fun i => weights j i • L i
    have hf := fits_syndrome (L := L) (R := R) Q _ s
      (fun i _ hi => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
      (hG j) hs
    have he : syndrome Q u + z • syndrome Q v = 0 := by
      unfold syndrome
      rw [smul_sum, ← sum_add_distrib]
      calc
        _ = ∑ i, (∑ d, G i d • t d) • Q i := by
          apply sum_congr rfl
          intro i _
          have hq : ((∑ d, G i d • t d) - algebraMap K R (u i) - v i • z) • Q i = 0 := by
            unfold Q
            rw [smul_comm, rel, smul_zero]
          rw [sub_smul, sub_smul, IsScalarTower.algebraMap_smul, smul_assoc,
            sub_eq_zero, sub_eq_iff_eq_add'] at hq
          rw [smul_comm z (v i), hq]
        _ = 0 := by
          simp only [sum_smul]
          rw [sum_comm]
          apply sum_eq_zero
          intro d _
          have hz : ∑ i, G i d • Q i = 0 := hG j d
          simp_rw [smul_assoc, smul_comm (G _ d) (t d), ← smul_sum, hz, smul_zero]
    have hadd : syndrome Q (fun i => u i + v i * a) = syndrome Q u + a • syndrome Q v := by
      simp only [syndrome, add_smul, sum_add_distrib, mul_comm _ a, mul_smul, smul_sum]
    rw [hadd] at hf
    have hd := (outside R L s).sub_mem ((show syndrome Q u + z • syndrome Q v ∈
      outside R L s from he.symm ▸ (outside R L s).zero_mem)) hf
    rw [add_sub_add_left_eq_sub] at hd
    rw [sub_smul, IsScalarTower.algebraMap_smul]
    exact hd

/-- For threshold `A = k + g`, a support on `h` sites has this many
degree-`k+1` locator monomials. It contributes zero below threshold. -/
def weight (g k h : ℕ) : ℕ := (h + 1 - g).choose (k + 1)

theorem weight_below {g k h : ℕ} (hh : h < k + g) : weight g k h = 0 :=
  Nat.choose_eq_zero_of_lt (by omega : h + 1 - g < k + 1)

/-- Deleting a site and contracting through it preserves the full
price, even when a support crosses the threshold. -/
theorem weight_succ (g k h : ℕ) :
    weight g (k + 1) (h + 1) = weight g (k + 1) h + weight g k h := by
  by_cases he : g ≤ h + 1
  · unfold weight
    rw [show h + 1 + 1 - g = h + 1 - g + 1 by omega, Nat.choose_succ_succ, add_comm]
  · rw [weight_below (by omega : h + 1 < k + 1 + g),
      weight_below (by omega : h < k + 1 + g), weight_below (by omega : h < k + g)]

/-- The lower bound on detecting forms in one deletion-contraction step.
Here `n j` is the size of a head after removing the site. `through j`
says whether that head used the site. Only those heads contribute to
the contracted problem. All sums are finite, even over infinite fields. -/
theorem weight_step {g k h a b c : ℕ} (s : Finset I) (n : I → ℕ) (through : I → Bool)
    (del : weight g (k + 1) h ≤ a + ∑ j ∈ s, weight g (k + 1) (n j))
    (con : weight g k h ≤ b + ∑ j ∈ s, if through j then weight g k (n j) else 0)
    (hc : a + b ≤ c) :
    weight g (k + 1) (h + 1) ≤
      c + ∑ j ∈ s, weight g (k + 1) (n j + if through j then 1 else 0) := by
  have e : (∑ j ∈ s, weight g (k + 1) (n j + if through j then 1 else 0)) =
      (∑ j ∈ s, weight g (k + 1) (n j)) +
      ∑ j ∈ s, if through j then weight g k (n j) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases ht : through j <;> simp [weight_succ]
  rw [e, weight_succ]
  omega

/-- Counts of nonzero detecting blocks control the degree of a squarefree
annihilator. The pricing assumption can include blocks from infinity. -/
theorem weighted_count {u : Finset I} (f : I → J) (cost : I → ℕ)
    [DecidableEq J] (g k n extra : ℕ)
    (pos : ∀ i ∈ u, 0 < cost i)
    (charge : (∑ i ∈ u, cost i) + extra ≤ weight g k n) :
    (u.image f).card + extra ≤ weight g k n := by
  have h : u.card ≤ ∑ i ∈ u, cost i := by
    simpa using Finset.sum_le_sum (s := u) (f := fun _ => 1) (g := cost) pos
  exact le_trans (Nat.add_le_add_right (le_trans Finset.card_image_le h) _) charge

#print axioms weight_step
#print axioms weighted_count

#print axioms ProximityGap.LocatorAnnihilator.kills_iff_product_dvd
#print axioms ProximityGap.LocatorAnnihilator.fromParity
end ProximityGap.LocatorAnnihilator
