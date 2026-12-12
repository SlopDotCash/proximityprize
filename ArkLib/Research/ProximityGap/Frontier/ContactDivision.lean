/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.MixedJetDescent
import ArkLib.Research.ProximityGap.Frontier.SaturatedContact

/-!
# Simultaneous division without a contact allowance

The coarse primary degree saves the full message degree per derivative.
At any trajectory with a nontrivial polynomial variation, this pays for
all the contact of a regular factor. At other factors a nonzero evaluation
pays by root counting. We combine these estimates with triangular mixed
derivative descent, allowing the contact remaining after division to vary
from site to site.
-/

noncomputable section
namespace ProximityGap.ContactDivision
open MvPolynomial Finset MixedJetDescent SaturatedContact

variable {F : Type*} [Field F]
  {E : Finset F} {y : F → F} {p : Polynomial F}
  {D d m h L δ : ℕ} {g : F → ℕ}

local notation "Poly" => Polynomial F
local notation "Eqn" => MvPolynomial ℕ (Polynomial F)
local notation "T" x:max => (Polynomial.X - Polynomial.C x)

/-- Coarse degree bound, using dimension D+1. No allowance depends on the jet order. -/
theorem zero_allowance {A : ℕ → Poly}
    (chain : ∀ x ∈ E, Chain A d x (g x)) (nz : A d ≠ 0)
    (degree : (A d).natDegree + D ≤ δ)
    (nonzero : LinearMap.ker (variation A d (D + 1)) ≠ ⊥) :
    (∑ x ∈ E, g x) + Module.finrank F (LinearMap.ker (variation A d (D + 1))) ≤ δ + 1 ∧
      ∑ x ∈ E, g x ≤ δ := by
  have b := (sharp (Δ := δ) chain nz (by omega) nonzero).1
  have s := contact_sum chain nz
  have : Module.Finite F (Polynomial.degreeLT F (D + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (D + 1)).symm
  have pos : 0 < Module.finrank F (LinearMap.ker (variation A d (D + 1))) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr nonzero)
  constructor <;> omega

/-- Truncated subtractions allow even a site where the removed contact exceeds m. -/
theorem root_test {q : Poly} {j : ℕ} (nz : q ≠ 0)
    (charge : ∑ x ∈ E, g x ≤ δ)
    (orders : ∀ x ∈ E, (T x) ^ (m - g x - j) ∣ q)
    (degree : q.natDegree < L - δ - j * D)
    (length : j ≤ h) (cutoff : L + h * (E.card - D) ≤ m * E.card) : False := by
  have b := sum_le_sum (s := E) fun x hx => show
      m ≤ g x + j + q.rootMultiplicity x by
    have := (Polynomial.le_rootMultiplicity_iff nz).mpr (orders x hx)
    omega
  rw [sum_const, Nat.nsmul_eq_mul, sum_add_distrib, sum_add_distrib,
    sum_const, Nat.nsmul_eq_mul, Nat.mul_comm E.card m, Nat.mul_comm E.card j] at b
  have := Polynomial.sum_rootMultiplicity_le_natDegree (W := q) E
  have step := Nat.mul_le_mul_right (E.card - D) length
  rw [Nat.mul_sub] at step
  omega

private theorem weight {l : List ℕ} (valid : Valid d l) : l.sum ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := valid i (by simp)
    have := ih fun j hj => valid j (List.mem_cons_of_mem _ hj)
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- All mixed partials through h vanish on the trajectory. The reduced equation
has strict cutoff L − δ and local contact at least m − g(x). -/
theorem reduced_vanish {R : Eqn}
    (agrees : ∀ x ∈ E, p.eval x = y x) (hp : p.natDegree ≤ D)
    (support : Below D (L - δ) R) (charge : ∑ x ∈ E, g x ≤ δ)
    (contact : ∀ x ∈ E, C ((T x) ^ (m - g x)) ∣ chart d (T x) (Polynomial.C (y x)) R)
    (cutoff : L + h * (E.card - D) ≤ m * E.card)
    (l : List ℕ) (valid : Valid d l) (len : l.length ≤ h) :
    eval (jets d p) (mixed l R) = 0 := by
  have jd (i) : (jets d p i).natDegree ≤ D := by
    unfold jets
    split
    · exact (Polynomial.natDegree_hasseDeriv_le p i).trans (by omega)
    · simp
  suffices aux : ∀ t : ℕ, ∀ r, Valid d r → r.length = l.length →
      l.length * d ≤ r.sum + t → eval (jets d p) (mixed r R) = 0 from
    aux (l.length * d) l valid rfl (by omega)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro r hr he ht
    by_contra nz
    refine root_test nz charge ?_ ((support.derivatives r).degree jd nz) (he.le.trans len) cutoff
    intro x hx
    by_cases a : r.length ≤ m - g x
    · have lift : Lifts d (T x) (Polynomial.C (y x)) (jets d p) := by
        rw [← agrees x hx]
        exact jets_lift p x d
      refine mixed_contact (Polynomial.X_sub_C_ne_zero x) (contact x hx) lift hr a ?_
      intro u hu eq high
      have b := weight hu
      rw [eq, he] at b
      exact ih (t - 1) (by omega) u hu (eq.trans he) (by omega)
    · rw [Nat.sub_eq_zero_of_le (by omega : m - g x ≤ r.length), pow_zero]
      exact one_dvd _

/-- Specialized partials of an individual factor. -/
def partials (d : ℕ) (p : Poly) (H : Eqn) (i : ℕ) : Poly :=
  eval (jets d p) (pderiv i H)

private theorem evaluate_chart {x : F} (agree : p.eval x = y x) (d : ℕ) :
    ∃ u : ℕ → Poly, ∀ H : Eqn,
      eval u (chart d (T x) (Polynomial.C (y x)) H) = eval (jets d p) H := by
  obtain ⟨u, hu⟩ := jets_lift p x d
  rw [← agree]
  refine ⟨u, fun H => ?_⟩
  have e : (eval u).comp (chart d (T x) (Polynomial.C (p.eval x))) = eval (jets d p) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [chart]
    · intro i
      simp [chart, hu]
  rw [← RingHom.comp_apply, e]

/-- The forward contact itself gives both the ordinary root order and all the
congruences required by the sharp separant theorem. -/
theorem specialize {x : F} {H : Eqn} (agree : p.eval x = y x)
    (contact : C ((T x) ^ m) ∣ chart d (T x) (Polynomial.C (y x)) H) :
    (T x) ^ m ∣ eval (jets d p) H ∧ Chain (partials d p H) d x m := by
  obtain ⟨u, hu⟩ := evaluate_chart agree d
  have main := map_dvd (eval u) contact
  rw [eval_C, hu] at main
  have dir (i : ℕ) (hi : i ≤ d) :
      (T x) ^ m ∣ eval (jets d p) (direction d (T x) i H) := by
    have dv : C ((T x) ^ m) ∣ pderiv i (chart d (T x) (Polynomial.C (y x)) H) := by
      obtain ⟨w, hw⟩ := contact
      rw [hw, pderiv_mul, pderiv_C, zero_mul, zero_add]
      exact dvd_mul_right _ _
    rw [derivative_chart hi] at dv
    have e := map_dvd (eval u) dv
    rw [eval_C, hu] at e
    exact e
  refine ⟨main, ?_, ?_⟩
  · intro i hi
    simpa [direction, hi, partials] using dir i hi.le
  · simpa [direction, partials] using dir d le_rfl

/-- Every solved factor must be regular with a nonzero polynomial variation.
Unsolved factors are covered directly by evaluating the equation. -/
theorem factor_charge {H : Eqn}
    (agrees : ∀ x ∈ E, p.eval x = y x) (hp : p.natDegree ≤ D)
    (support : Below D (δ + 1) H)
    (contact : ∀ x ∈ E, C ((T x) ^ g x) ∣ chart d (T x) (Polynomial.C (y x)) H)
    (solved : eval (jets d p) H = 0 → partials d p H d ≠ 0 ∧
      LinearMap.ker (variation (partials d p H) d (D + 1)) ≠ ⊥) :
    ∑ x ∈ E, g x ≤ δ := by
  have jd (i) : (jets d p i).natDegree ≤ D := by
    unfold jets
    split
    · exact (Polynomial.natDegree_hasseDeriv_le p i).trans (by omega)
    · simp
  have spec (x) (hx : x ∈ E) := specialize (agrees x hx) (contact x hx)
  by_cases h : eval (jets d p) H = 0
  · obtain ⟨nz, nonzero⟩ := solved h
    have deg : (partials d p H d).natDegree < δ + 1 - D := (support.deriv d).degree jd nz
    exact (zero_allowance (fun x hx => (spec x hx).2) nz (by omega) nonzero).2
  · have b := sum_le_sum (s := E) fun x hx =>
      (Polynomial.le_rootMultiplicity_iff h).mpr (spec x hx).1
    exact (b.trans (Polynomial.sum_rootMultiplicity_le_natDegree E)).trans
      (Nat.le_of_lt_succ (support.degree jd h))

section Orders
variable {R : Type*} [CommRing R] [IsDomain R] {t u v : R} {n : ℕ}

/-- A local order witnessed by a cofactor prime to the parameter. -/
def ExactOrder (t u : R) (n : ℕ) : Prop := ∃ w, u = t ^ n * w ∧ ¬t ∣ w

omit [IsDomain R] in
theorem ExactOrder.dvd (hu : ExactOrder t u n) : t ^ n ∣ u := by
  obtain ⟨w, hw, _⟩ := hu
  exact ⟨w, hw⟩

theorem ExactOrder.remove (hu : ExactOrder t u n) (pr : Prime t) (h : t ^ m ∣ u * v) :
    t ^ (m - n) ∣ v := by
  by_cases le : n ≤ m
  · obtain ⟨w, rfl, hw⟩ := hu
    apply pr.pow_dvd_of_dvd_mul_left _ hw
    apply (mul_dvd_mul_iff_left (pow_ne_zero n pr.ne_zero)).mp
    rw [← pow_add, Nat.add_sub_of_le le, ← mul_assoc]
    exact h
  · rw [Nat.sub_eq_zero_of_le (by omega : m ≤ n), pow_zero]
    exact one_dvd _

omit [IsDomain R] in
theorem ExactOrder.product {ι : Type*} {s : Finset ι} {f : ι → R} {c : ι → ℕ}
    (pr : Prime t) (e : ι → ℕ) (h : ∀ i ∈ s, ExactOrder t (f i) (c i)) :
    ExactOrder t (∏ i ∈ s, (f i) ^ e i) (∑ i ∈ s, e i * c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, pr.not_dvd_one⟩
  | @insert i s hi ih =>
    obtain ⟨w, hw, nw⟩ := h i (mem_insert_self _ _)
    obtain ⟨z, hz, nz⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨w ^ e i * z, ?_, fun bad =>
      (pr.dvd_or_dvd bad).elim (fun b => nw (pr.dvd_of_dvd_pow b)) nz⟩
    rw [prod_insert hi, sum_insert hi, hw, hz, mul_pow, pow_add, Nat.mul_comm (e i),
      pow_mul, mul_mul_mul_comm]
end Orders

/-- Divide by a single product, with arbitrary exponents. Both the product
and the reduced equation are fixed before the trajectory and its hits are
chosen. The support input is the coarse bound after subtracting the product
degree. At an unsolved factor no regularity or variation is needed. -/
theorem simultaneous {ι : Type*} (s : Finset ι) (H : ι → Eqn) (e Δ : ι → ℕ)
    (G : ι → F → ℕ) (R : Eqn)
    (support : Below D (L - ∑ i ∈ s, e i * Δ i) R)
    (factors : ∀ i ∈ s, Below D (Δ i + 1) (H i))
    (exact_order : ∀ i ∈ s, ∀ x ∈ E, ExactOrder (C (T x))
      (chart d (T x) (Polynomial.C (y x)) (H i)) (G i x))
    (primary : ∀ x ∈ E, C ((T x) ^ m) ∣ chart d (T x) (Polynomial.C (y x))
      ((∏ i ∈ s, H i ^ e i) * R))
    (cutoff : L + h * (E.card - D) ≤ m * E.card)
    (agrees : ∀ x ∈ E, p.eval x = y x) (hp : p.natDegree ≤ D)
    (solved : ∀ i ∈ s, eval (jets d p) (H i) = 0 → partials d p (H i) d ≠ 0 ∧
      LinearMap.ker (variation (partials d p (H i)) d (D + 1)) ≠ ⊥)
    (l : List ℕ) (valid : Valid d l) (len : l.length ≤ h) :
    eval (jets d p) (mixed l R) = 0 := by
  have paid (i) (hi : i ∈ s) : ∑ x ∈ E, G i x ≤ Δ i := by
    refine factor_charge agrees hp (factors i hi) ?_ (solved i hi)
    intro x hx
    rw [map_pow]
    exact (exact_order i hi x hx).dvd
  refine reduced_vanish (g := fun x => ∑ i ∈ s, e i * G i x)
    agrees hp support ?_ ?_ cutoff l valid len
  · rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (paid i hi)
  · intro x hx
    have pr : Prime (C (T x) : Eqn) :=
      (MvPolynomial.prime_C_iff ℕ).mpr (Polynomial.prime_X_sub_C x)
    have prod := ExactOrder.product (f := fun i => chart d (T x) (Polynomial.C (y x)) (H i))
      (c := fun i => G i x) pr e (fun i hi => exact_order i hi x hx)
    have dv := primary x hx
    simp only [map_pow, map_mul, map_prod] at dv
    rw [map_pow]
    exact prod.remove pr dv

#print axioms zero_allowance
#print axioms reduced_vanish
#print axioms specialize
#print axioms simultaneous
end ProximityGap.ContactDivision
