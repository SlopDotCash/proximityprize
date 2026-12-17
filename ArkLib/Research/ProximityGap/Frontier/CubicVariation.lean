/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Contact from the cleared reverse evaluation

For variation order j and weight cap w, a specialization killing all positive
slots forces an extra power of T in the top coefficient up to cutoff w + j.
The cubic estimate is the case (j, w) = (3, 8).
-/

noncomputable section
namespace ProximityGap.CubicVariation

open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The denominator-cleared value of a polynomial of degree at most w
at −1/T. This sum also makes sense when T is not invertible. -/
def cleared (T : R) (w : ℕ) (Q : R[X]) : R :=
  ∑ i ∈ range (w + 1), Q.coeff i * T ^ (w - i) * (-1) ^ i

/-- The cleared sum agrees with actual evaluation after mapping to any ring
in which the negative reciprocal exists. -/
theorem map_cleared (φ : R →+* S) {T : R} {r : S} (hr : φ T * r = -1)
    {w : ℕ} {Q : R[X]} (hw : Q.natDegree ≤ w) :
    φ (cleared T w Q) = φ T ^ w * Q.eval₂ φ r := by
  rw [cleared, map_sum, eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hw), mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, ← hr, mul_pow,
    show φ T ^ w = φ T ^ (w - i) * φ T ^ i by rw [← pow_add, h]]
  ring

variable {T K : R} {g j w : ℕ} {Q : R[X]}

/-- All the lower summands have at least one spare power of T. -/
theorem top_dvd (hc : ∀ i ≤ w, T ^ g ∣ Q.coeff i)
    (he : T ^ (w + j) ∣ cleared T w Q) :
    T ^ max g (min (g + 1) (w + j)) ∣ Q.coeff w := by
  let b := min (g + 1) (w + j)
  have low : T ^ b ∣ ∑ i ∈ range w, Q.coeff i * T ^ (w - i) * (-1) ^ i := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := mem_range.mp hi
    apply dvd_mul_of_dvd_left
    apply (pow_dvd_pow T (min_le_left (g + 1) (w + j))).trans
    rw [pow_add]
    exact mul_dvd_mul (hc i hi'.le) (pow_dvd_pow T (Nat.sub_pos_of_lt hi'))
  have hall := (pow_dvd_pow T (min_le_right (g + 1) (w + j))).trans he
  rw [cleared, sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hall
  have htop : T ^ b ∣ Q.coeff w :=
    (isUnit_neg_one.pow w).dvd_mul_right.mp ((dvd_add_right low).mp hall)
  rcases le_total g b with h | h
  · rwa [max_eq_right h]
  · rw [max_eq_left h]
    exact hc w le_rfl

/-- Cancel the top coefficient's j displaced factors without a loss when the
desired exponent truncates to zero. -/
theorem sharp [IsDomain R] (hT : T ≠ 0) (hc : ∀ i ≤ w, T ^ g ∣ Q.coeff i)
    (he : T ^ (w + j) ∣ cleared T w Q) (hk : Q.coeff w = T ^ j * K) :
    T ^ (max g (min (g + 1) (w + j)) - j) ∣ K := by
  have h := top_dvd hc he
  rw [hk] at h
  by_cases hj : j ≤ max g (min (g + 1) (w + j))
  · apply (mul_dvd_mul_iff_left (pow_ne_zero j hT)).mp
    rwa [← pow_add, Nat.add_sub_of_le hj]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hj)]

/-- At weight eight the loss is two below contact eleven and three thereafter. -/
theorem cubic [IsDomain R] (hT : T ≠ 0) (hc : ∀ i ≤ 8, T ^ g ∣ Q.coeff i)
    (he : T ^ 11 ∣ cleared T 8 Q) (hk : Q.coeff 8 = T ^ 3 * K) :
    T ^ (g - 2 - if 11 ≤ g then 1 else 0) ∣ K := by
  have h := sharp (j := 3) hT hc he hk
  convert h using 2
  split <;> omega

variable {ι : Type*}

/-- The displacement of a slot of derivative order i, as a polynomial in z. -/
def displacement (T : R) : ℕ → R[X]
  | 0 => C T
  | i + 1 => X ^ i * (1 + C T * X)

/-- Coefficient of V^j after displacing every jet slot. The inner variable
is z and the outer variable is V. -/
def variation (T : R) (slot : ι → ℕ) (J : ι → R) (G : MvPolynomial ι R) (j : ℕ) : R[X] :=
  (MvPolynomial.eval₂Hom (C.comp C)
    (fun i => C (C (J i)) + C (displacement T (slot i)) * X) G).coeff j

/-- Hasse coefficient for shifting just the order-zero slots by V. -/
def vertical (slot : ι → ℕ) (J : ι → R) (G : MvPolynomial ι R) : R[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (J i) + if slot i = 0 then X else 0) G

/-- Specialization kills the positive slots and rescales the order-zero
variation by T. -/
theorem specialize (φ : R →+* S) {r : S} (hr : φ T * r = -1)
    (slot : ι → ℕ) (J : ι → R) (G : MvPolynomial ι R) (j : ℕ) :
    (variation T slot J G j).eval₂ φ r = φ ((vertical slot J G).coeff j * T ^ j) := by
  let f := eval₂RingHom φ r
  let a := mapRingHom f
  let b := (mapRingHom φ).comp (eval₂RingHom C (C T * X))
  have hc : a.comp (C.comp C) = b.comp C := by
    apply RingHom.ext
    intro x
    simp [a, b, f]
  have hs (i : ι) :
      a (C (C (J i)) + C (displacement T (slot i)) * X) =
      b (C (J i) + if slot i = 0 then X else 0) := by
    cases slot i with
    | zero => simp [a, b, f, displacement]
    | succ n =>
      have hrC : C (φ T) * C r = (-1 : S[X]) := by rw [← map_mul, hr, map_neg, map_one]
      simp [a, b, f, displacement, hrC]
  have h : a (MvPolynomial.eval₂Hom (C.comp C)
      (fun i => C (C (J i)) + C (displacement T (slot i)) * X) G) =
      b (vertical slot J G) := by
    rw [vertical, MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom, hc, funext hs]
  have he := congrArg (fun p : S[X] => p.coeff j) h
  change ((Polynomial.map f _) : S[X]).coeff j =
    ((Polynomial.map φ ((vertical slot J G).comp (C T * X))) : S[X]).coeff j at he
  rw [coeff_map, coeff_map, comp_C_mul_X_coeff] at he
  exact he

/-- Clearing the specialization gives an identity in the original ring.
An injective map into a ring containing −1/T suffices. -/
theorem cleared_variation (φ : R →+* S) (hinj : Function.Injective φ) {r : S}
    (hr : φ T * r = -1) (slot : ι → ℕ) (J : ι → R) (G : MvPolynomial ι R)
    (hw : (variation T slot J G j).natDegree ≤ w) :
    cleared T w (variation T slot J G j) = T ^ (w + j) * (vertical slot J G).coeff j := by
  apply hinj
  rw [map_cleared φ hr hw, specialize φ hr]
  simp only [pow_add, map_mul, map_pow]
  ring

/-- The sharp bound for an actual displaced jet. The remaining inputs are
the weight cap, coefficientwise contact and the top coefficient formula. -/
theorem variation_contact [IsDomain R] (hT : T ≠ 0) (φ : R →+* S)
    (hinj : Function.Injective φ) {r : S} (hr : φ T * r = -1)
    (slot : ι → ℕ) (J : ι → R) (G : MvPolynomial ι R)
    (hw : (variation T slot J G j).natDegree ≤ w)
    (hc : ∀ i ≤ w, T ^ g ∣ (variation T slot J G j).coeff i)
    (hk : (variation T slot J G j).coeff w = T ^ j * K) :
    T ^ (max g (min (g + 1) (w + j)) - j) ∣ K := by
  apply sharp hT hc _ hk
  rw [cleared_variation φ hinj hr slot J G hw]
  exact dvd_mul_right _ _

/-- Record the leading z coefficient simultaneously at all V orders. The
polynomial L uses V alone, before the rescaling V ↦ TV. -/
private def Top (T : R) (d : ℕ) (P : R[X][X]) (L : R[X]) : Prop :=
  ∀ n, (P.coeff n).natDegree ≤ d ∧ (P.coeff n).coeff d = T ^ n * L.coeff n

private theorem top_const (a : R) : Top T 0 (C (C a)) (C a) := by
  intro n
  cases n <;> simp

private theorem top_mul {d e : ℕ} {P Q : R[X][X]} {L M : R[X]}
    (hp : Top T d P L) (hq : Top T e Q M) : Top T (d + e) (P * Q) (L * M) := by
  intro n
  rw [coeff_mul, coeff_mul L M, finsetSum_coeff, mul_sum]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (Nat.add_le_add (hp i.1).1 (hq i.2).1)
  · apply sum_congr rfl
    intro i hi
    rw [coeff_mul_add_eq_of_natDegree_le (hp i.1).1 (hq i.2).1, (hp i.1).2, (hq i.2).2,
      mul_mul_mul_comm, ← pow_add, mem_antidiagonal.mp hi]

private theorem top_pow {d : ℕ} {P : R[X][X]} {L : R[X]}
    (hp : Top T d P L) (n : ℕ) : Top T (d * n) (P ^ n) (L ^ n) := by
  induction n with
  | zero => simpa using top_const (T := T) (1 : R)
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact top_mul ih hp

private theorem top_prod (s : Finset ι) (d : ι → ℕ) (P : ι → R[X][X]) (L : ι → R[X])
    (h : ∀ i, Top T (d i) (P i) (L i)) :
    Top T (∑ i ∈ s, d i) (∏ i ∈ s, P i) (∏ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using top_const (T := T) (1 : R)
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact top_mul (h i) ih

private theorem top_slot (a T : R) (d : ℕ) :
    Top T d (C (C a) + C (displacement T d) * X) (if d = 0 then C a + X else X) := by
  intro n
  have hd : (displacement T d).natDegree ≤ d ∧ (displacement T d).coeff d = T := by
    cases d with
    | zero => simp [displacement]
    | succ d =>
      rw [show displacement T (d + 1) = X ^ d + C T * X ^ (d + 1) by
        rw [displacement, pow_succ]; ring]
      refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_X_pow_le d).trans (Nat.le_succ d))
        (natDegree_C_mul_X_pow_le T _)), ?_⟩
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt ((natDegree_X_pow_le d).trans_lt
        (Nat.lt_succ_self d)), coeff_C_mul, coeff_X_pow_self, mul_one, zero_add]
  match n with
  | 0 => split <;> simp_all [coeff_C]
  | 1 => split <;> simp [hd.1, hd.2]
  | n + 2 => split <;> simp [coeff_X]

/-- The total derivative weight of a jet monomial. -/
def weight (slot : ι → ℕ) (m : ι →₀ ℕ) : ℕ := ∑ i ∈ m.support, slot i * m i

/-- Keep the weight-w terms and replace positive slots by V and zero slots
by Jᵢ + V. The coefficient of V^j is the bivariate variation K. -/
def symbol (slot : ι → ℕ) (J : ι → R) (G : MvPolynomial ι R) (w : ℕ) : R[X] :=
  ∑ m ∈ G.support, if weight slot m = w then
    C (G.coeff m) * ∏ i ∈ m.support,
      (if slot i = 0 then C (J i) + X else X) ^ m i
    else 0

/-- Compute the top coefficient and the degree cap from a single support bound. -/
theorem variation_top (T : R) (slot : ι → ℕ) (J : ι → R) (G : MvPolynomial ι R)
    (h : ∀ m ∈ G.support, weight slot m ≤ w) (j : ℕ) :
    (variation T slot J G j).natDegree ≤ w ∧
      (variation T slot J G j).coeff w = T ^ j * (symbol slot J G w).coeff j := by
  let P (i : ι) := C (C (J i)) + C (displacement T (slot i)) * X
  let L (i : ι) : R[X] := if slot i = 0 then C (J i) + X else X
  have hm (m : ι →₀ ℕ) (hm : m ∈ G.support) :
      Top T w (C (C (G.coeff m)) * ∏ i ∈ m.support, P i ^ m i)
        (if weight slot m = w then C (G.coeff m) * ∏ i ∈ m.support, L i ^ m i else 0) := by
    have ht := top_mul (top_const (T := T) (G.coeff m))
      (top_prod m.support (fun i => slot i * m i) (fun i => P i ^ m i)
        (fun i => L i ^ m i) (fun i => top_pow (top_slot (J i) T (slot i)) (m i)))
    rw [Nat.zero_add] at ht
    split
    · rename_i he
      rw [← he]
      exact ht
    · rename_i he
      intro k
      exact ⟨(ht k).1.trans (h m hm), by
        rw [coeff_eq_zero_of_natDegree_lt ((ht k).1.trans_lt (lt_of_le_of_ne (h m hm) he)),
          coeff_zero, mul_zero]⟩
  rw [variation, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, symbol,
    finsetSum_coeff, finsetSum_coeff, finsetSum_coeff, mul_sum]
  exact ⟨natDegree_sum_le_of_forall_le _ _ (fun m hmem => (hm m hmem j).1),
    sum_congr rfl (fun m hmem => (hm m hmem j).2)⟩

/-- A forward jet chart with a fixed translation at every slot. -/
def forward (T : R) (base : ℕ → R) : ℕ → MvPolynomial ℕ R
  | 0 => MvPolynomial.C (base 0) + MvPolynomial.C T * MvPolynomial.X 0
  | i + 1 => MvPolynomial.C (base (i + 1)) + MvPolynomial.X i +
      MvPolynomial.C T * MvPolynomial.X (i + 1)

/-- Jet represented by a point u of the forward chart. -/
def jet (T : R) (base u : ℕ → R) : ℕ → R
  | 0 => base 0 + T * u 0
  | i + 1 => base (i + 1) + u i + T * u (i + 1)

/-- Substitute uᵢ + V zⁱ into the forward chart. Divisibility before this
substitution implies coefficientwise contact at every variation order. -/
theorem variation_dvd (slot : ι → ℕ) (base u : ℕ → R) (G : MvPolynomial ι R)
    (hc : MvPolynomial.C (T ^ g) ∣
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => forward T base (slot i)) G)
    (j i : ℕ) : T ^ g ∣ (variation T slot (fun k => jet T base u (slot k)) G j).coeff i := by
  let ρ : MvPolynomial ℕ R →+* R[X][X] := MvPolynomial.eval₂Hom (C.comp C)
    (fun n => C (C (u n)) + C (X ^ n) * X)
  have hρ : ρ.comp MvPolynomial.C = C.comp C := by
    apply RingHom.ext
    intro a
    simp [ρ]
  have hf (d : ℕ) : ρ (forward T base d) =
      C (C (jet T base u d)) + C (displacement T d) * X := by
    cases d <;> simp [forward, jet, displacement, ρ, pow_succ] <;> ring
  have hd := map_dvd ρ hc
  rw [MvPolynomial.map_eval₂Hom, hρ, show ρ (MvPolynomial.C (T ^ g)) = C (C (T ^ g))
    from DFunLike.congr_fun hρ (T ^ g), funext (fun k => hf (slot k))] at hd
  obtain ⟨P, hP⟩ := hd
  unfold variation
  rw [hP, coeff_C_mul, coeff_C_mul]
  exact dvd_mul_right _ _

/-- Full local estimate assuming only monomial weight and forward contact,
with an embedding for evaluation at the negative reciprocal. -/
theorem forward_contact [IsDomain R] (hT : T ≠ 0) (φ : R →+* S)
    (hinj : Function.Injective φ) {r : S} (hr : φ T * r = -1)
    (slot : ι → ℕ) (base u : ℕ → R) (G : MvPolynomial ι R)
    (hw : ∀ m ∈ G.support, weight slot m ≤ w)
    (hc : MvPolynomial.C (T ^ g) ∣
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => forward T base (slot i)) G)
    (j : ℕ) : T ^ (max g (min (g + 1) (w + j)) - j) ∣
      (symbol slot (fun k => jet T base u (slot k)) G w).coeff j := by
  let J (k : ι) := jet T base u (slot k)
  obtain ⟨hdeg, htop⟩ := variation_top T slot J G hw j
  exact variation_contact hT φ hinj hr slot J G hdeg
    (fun i _ => variation_dvd slot base u G hc j i) htop

#print axioms forward_contact
#print axioms variation_top
#print axioms variation_contact
#print axioms cleared_variation
#print axioms cubic
#print axioms map_cleared
end ProximityGap.CubicVariation
