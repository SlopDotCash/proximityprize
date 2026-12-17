/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! # Independent fixed Hasse rows at distinct points

Formalizes the simultaneous jet-interpolation step in
`docs/research/proximity-gap/core-multiplicity-mca.md`, "Tangent determinants with fixed jets".
The proof uses separating coordinate differences and descending induction on jet order,
without division in a truncated jet algebra. It permits unequal multiplicities, any finite
number of variables, and every field characteristic.

`rows_linearIndependent` is the main result: if `∑ i, q i ≤ s + 1`, any finite selection of
Hasse rows of orders strictly below `q i` at distinct points is independent on the degree-`s`
monomials. For two variables and uniform order `q`, this is the fixed-row independence input
in the P2 polar determinant. It does not assert a nonlinear component cap or an MCA cutoff.
-/

set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
namespace ArkLib.ProximityGap.Frontier.FixedHasseRows
variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]

/-- Total order of a multivariate exponent. -/
def order (α : σ →₀ ℕ) : ℕ := ∑ v, α v

/-- Translation `X ↦ X + a`; its coefficients are Hasse evaluations. -/
def shift (a : σ → K) : MvPolynomial σ K →+* MvPolynomial σ K :=
  eval₂Hom C (fun v => X v + C (a v))

omit [Fintype σ] in
@[simp] theorem shift_X (a : σ → K) (v : σ) : shift a (X v) = X v + C (a v) := by
  simp [shift]
omit [Fintype σ] in
@[simp] theorem shift_C (a : σ → K) (c : K) : shift a (C c) = C c := by
  simp [shift]

omit [Fintype σ] in
/-- The constant translated coefficient is evaluation at the center. -/
theorem coeff_zero_shift (a : σ → K) (f : MvPolynomial σ K) :
    (shift a f).coeff 0 = eval a f := by
  have hh : constantCoeff.comp (shift a) = eval a := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro v; simp
  exact congrArg (fun h : MvPolynomial σ K →+* K => h f) hh

/-- A monomial centered at the supplied point. -/
def centered (a : σ → K) (α : σ →₀ ℕ) : MvPolynomial σ K :=
  ∏ v, (X v - C (a v)) ^ α v

/-- Translation sends a centered monomial to the ordinary monomial. -/
theorem shift_centered (a : σ → K) (α : σ →₀ ℕ) :
    shift a (centered a α) = monomial α 1 := by
  classical
  simp only [centered, map_prod, map_pow, map_sub, shift_X, shift_C, add_sub_cancel_right]
  rw [← Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [MvPolynomial.monomial_eq]

/-- Centering does not increase the total degree of a monomial. -/
theorem centered_degree (a : σ → K) (α : σ →₀ ℕ) :
    (centered a α).totalDegree ≤ order α := by
  apply (totalDegree_finsetProd _ _).trans
  apply sum_le_sum
  intro v _
  exact (totalDegree_pow _ _).trans (by
    have hh : (X v - C (a v) : MvPolynomial σ K).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left (α v) hh)

/-- Hasse evaluation defined by a translated coefficient, with no factorials. -/
def hasse (a : σ → K) (α : σ →₀ ℕ) (f : MvPolynomial σ K) : K :=
  (shift a f).coeff α

/-- Proper coordinatewise inclusion strictly increases total order. -/
theorem order_strict {α β : σ →₀ ℕ} (hle : α ≤ β) (hne : α ≠ β) : order α < order β := by
  apply Finset.sum_lt_sum (fun v _ => hle v)
  have hn : ∃ v, α v ≠ β v := by
    by_contra! h
    exact hne (Finsupp.ext h)
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, mem_univ _, lt_of_le_of_ne (hle v) hv⟩

omit [Fintype σ] in
/-- A product of coordinate differences isolates one head and vanishes to
the requested order at every other head. -/
theorem exists_separator [DecidableEq ι] (p : ι → σ → K) (hp : Function.Injective p)
    (q : ι → ℕ) (i : ι) :
    ∃ g : MvPolynomial σ K,
      g.totalDegree ≤ ∑ j ∈ univ.erase i, q j ∧ eval (p i) g ≠ 0 ∧
      ∀ j, j ≠ i → ∃ v : σ, X v ^ q j ∣ shift (p j) g := by
  classical
  have hex (j : ι) : ∃ l : MvPolynomial σ K,
      l.totalDegree ≤ 1 ∧ eval (p i) l ≠ 0 ∧
      (j ≠ i → ∃ v : σ, shift (p j) l = X v) := by
    by_cases hji : j = i
    · exact ⟨1, by simp, by simp, fun hn => (hn hji).elim⟩
    · have hne : p i ≠ p j := fun h => hji (hp h).symm
      have hv : ∃ v, p i v ≠ p j v := by
        by_contra! h; exact hne (funext h)
      obtain ⟨v, hv⟩ := hv
      refine ⟨X v - C (p j v), (totalDegree_sub _ _).trans (by simp), ?_, ?_⟩
      · simpa using sub_ne_zero.mpr hv
      · intro _; exact ⟨v, by simp⟩
  choose l hdeg hne hshift using hex
  let g : MvPolynomial σ K := ∏ j ∈ univ.erase i, l j ^ q j
  refine ⟨g, ?_, ?_, ?_⟩
  · apply (totalDegree_finsetProd _ _).trans
    apply sum_le_sum
    intro j _
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (q j) (hdeg j))
  · simp only [g, map_prod, map_pow, prod_ne_zero_iff]
    exact fun j _ => pow_ne_zero _ (hne j)
  · intro j hj
    obtain ⟨v, hv⟩ := hshift j hj
    refine ⟨v, ?_⟩
    have hd : l j ^ q j ∣ g := dvd_prod_of_mem _ (mem_erase.mpr ⟨hj, mem_univ j⟩)
    obtain ⟨f, hf⟩ := hd
    refine ⟨shift (p j) f, ?_⟩
    rw [hf, map_mul, map_pow, hv]

/-- A coordinate power kills every coefficient of smaller total order. -/
theorem coeff_eq_zero_of_X_pow_dvd {g : MvPolynomial σ K} {v : σ} {q : ℕ}
    (hd : X v ^ q ∣ g) (β : σ →₀ ℕ) (hb : order β < q) : g.coeff β = 0 := by
  classical
  obtain ⟨f, rfl⟩ := hd
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  have hβ : β v ≤ order β := Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_univ v)
  have hnot : ¬ Finsupp.single v q ≤ β := by
    intro hh
    have := hh v
    simp only [Finsupp.single_eq_same] at this
    omega
  simp [hnot]

/-- Distinct points with orders `q i` impose independent Hasse conditions on
polynomials of degree at most `s` whenever `∑ i, q i ≤ s + 1`.
The finite set `J` may contain any subset of the allowed jets. -/
theorem coefficients_eq_zero (p : ι → σ → K) (hp : Function.Injective p)
    (q : ι → ℕ) {s : ℕ} (hs : (∑ i, q i) ≤ s + 1)
    (J : Finset (ι × (σ →₀ ℕ))) (hJ : ∀ u ∈ J, order u.2 < q u.1)
    (c : ι × (σ →₀ ℕ) → K)
    (rel : ∀ f : MvPolynomial σ K, f.totalDegree ≤ s →
      ∑ u ∈ J, c u * hasse (p u.1) u.2 f = 0) :
    ∀ u ∈ J, c u = 0 := by
  classical
  have aux : ∀ h : ℕ, ∀ u ∈ J, q u.1 - order u.2 = h → c u = 0 := by
    intro h
    induction h using Nat.strong_induction_on with
    | ind h ih =>
      intro u hu heq
      obtain ⟨g, hgdeg, hgne, hgvan⟩ := exists_separator p hp q u.1
      let f := g * centered (p u.1) u.2
      have hf : f.totalDegree ≤ s := by
        have hh := totalDegree_mul g (centered (p u.1) u.2)
        have hc := centered_degree (p u.1) u.2
        have hsum := sum_erase_add univ q (mem_univ u.1)
        have hsmall := hJ u hu
        dsimp only [f]
        omega
      have hh := rel f hf
      have diag : hasse (p u.1) u.2 f = eval (p u.1) g := by
        simp [hasse, f, shift_centered, coeff_mul_monomial', coeff_zero_shift]
      have off (v : ι × (σ →₀ ℕ)) (hv : v ∈ J) (hne : v ≠ u) :
          c v * hasse (p v.1) v.2 f = 0 := by
        by_cases hhead : v.1 = u.1
        · have hexp : u.2 ≠ v.2 := by
            intro eq
            exact hne (Prod.ext hhead eq.symm)
          by_cases hle : u.2 ≤ v.2
          · have hlt := order_strict hle hexp
            have hsmall := hJ v hv
            have hqi := congrArg q hhead
            have hc : c v = 0 := ih (q v.1 - order v.2) (by omega) v hv rfl
            rw [hc, zero_mul]
          · have hz : hasse (p v.1) v.2 f = 0 := by
              simp [hasse, f, hhead, shift_centered, coeff_mul_monomial', hle]
            rw [hz, mul_zero]
        · obtain ⟨x, hx⟩ := hgvan v.1 hhead
          have hd : X x ^ q v.1 ∣ shift (p v.1) f := by
            rw [map_mul]
            exact dvd_mul_of_dvd_left hx _
          have hz := coeff_eq_zero_of_X_pow_dvd hd v.2 (hJ v hv)
          exact mul_eq_zero_of_right _ hz
      rw [sum_eq_single_of_mem u hu off, diag] at hh
      exact (mul_eq_zero.mp hh).resolve_right hgne
  intro u hu
  exact aux _ u hu rfl

/-- Hasse evaluation row on all monomials of total degree at most `s`. -/
def row (s : ℕ) (a : σ → K) (α : σ →₀ ℕ)
    (β : {β : σ →₀ ℕ // order β ≤ s}) : K := hasse a α (monomial β.val 1)

/-- The actual Hasse rows, including any subset of the prescribed jets, are
linearly independent. Columns are the monomials of total degree at most `s`. -/
theorem rows_linearIndependent (p : ι → σ → K) (hp : Function.Injective p)
    (q : ι → ℕ) {s : ℕ} (hs : (∑ i, q i) ≤ s + 1)
    (J : Finset (ι × (σ →₀ ℕ))) (hJ : ∀ u ∈ J, order u.2 < q u.1) :
    LinearIndependent K (fun u : J => row s (p u.val.1) u.val.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc u
  let c' (v : ι × (σ →₀ ℕ)) : K := if h : v ∈ J then c ⟨v, h⟩ else 0
  have rel : ∀ f : MvPolynomial σ K, f.totalDegree ≤ s →
      ∑ v ∈ J, c' v * hasse (p v.1) v.2 f = 0 := by
    intro f hf
    rw [← J.sum_coe_sort]
    simp only [c', dite_eq_left (Subtype.property _)]
    have expand (a : σ → K) (α : σ →₀ ℕ) :
        hasse a α f = ∑ β ∈ f.support, f.coeff β * hasse a α (monomial β 1) := by
      conv_lhs => rw [f.as_sum]
      simp only [hasse, map_sum, coeff_sum]
      apply sum_congr rfl
      intro β _
      have hm : monomial β (f.coeff β) = C (f.coeff β) * monomial β 1 := by
        rw [C_mul_monomial, mul_one]
      rw [hm, map_mul, shift_C, coeff_C_mul]
    simp_rw [expand, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro β hβ
    have hb : order β ≤ s := by
      have h := (le_totalDegree hβ).trans hf
      simpa [order, Finsupp.sum_fintype] using h
    have hz := congrFun hc ⟨β, hb⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hz
    calc
      _ = f.coeff β * ∑ v : J, c v * hasse (p v.val.1) v.val.2 (monomial β 1) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        ring
      _ = 0 := by rw [hz, mul_zero]
  have hh := coefficients_eq_zero p hp q hs J hJ c' rel u.val u.property
  simpa [c', u.property] using hh

/-- Uniform-order form used by the fixed-jet P2 determinant. -/
theorem uniform_rows_linearIndependent (p : ι → σ → K) (hp : Function.Injective p)
    (q : ℕ) {s : ℕ} (hs : Fintype.card ι * q ≤ s + 1)
    (J : Finset (ι × (σ →₀ ℕ))) (hJ : ∀ u ∈ J, order u.2 < q) :
    LinearIndependent K (fun u : J => row s (p u.val.1) u.val.2) := by
  apply rows_linearIndependent p hp (fun _ => q) _ J hJ
  simpa using hs

#print axioms uniform_rows_linearIndependent
#print axioms rows_linearIndependent
#print axioms coefficients_eq_zero
#print axioms shift_centered
#print axioms centered_degree
end ArkLib.ProximityGap.Frontier.FixedHasseRows
