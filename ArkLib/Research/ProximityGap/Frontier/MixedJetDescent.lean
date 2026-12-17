/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic.Ring

/-!
# Mixed jet derivatives from contact

Use triangular coordinates at a site with displacement `T` and received value `y`.
The substitution `Y₀ = y + T U₀`, `Yᵢ = Uᵢ₋₁ + T Uᵢ` for `1 ≤ i ≤ d`
changes differentiation in `Uᵢ` to `T ∂ᵢ + ∂ᵢ₊₁`, dropping the second term at
the last slot. The product of any `j` of these operators preserves contact.
Descending on the sum of the indices then costs just `j` powers of `T` for
every mixed partial, including those involving the lowest jet.

The main theorem takes contact in backward Taylor coordinates and a support
cutoff. It constructs the polynomial lift at each agreeing site and bounds
the degrees of every mixed partial. There is no characteristic bound in the descent step.
The final translation to multiplicity uses nonvanishing of the first `h`
positive integers in the target field.
-/

namespace ProximityGap.MixedJetDescent
open MvPolynomial

noncomputable section

variable {R : Type*} [CommRing R]

/-- Jets are indexed by natural numbers, with slots above `d` specialized to zero. -/
def slot (d : ℕ) (T y : R) : ℕ → MvPolynomial ℕ R
  | 0 => C y + C T * X 0
  | i + 1 => if i < d then X i + C T * X (i + 1) else 0

/-- Triangular contact coordinates. -/
def chart (d : ℕ) (T y : R) := eval₂Hom (C : R →+* MvPolynomial ℕ R) (slot d T y)

/-- One direction in the new coordinates expressed in the original slots. -/
def direction (d : ℕ) (T : R) (i : ℕ) (Q : MvPolynomial ℕ R) :=
  C T * pderiv i Q + if i < d then pderiv (i + 1) Q else 0

private theorem chart_C (d : ℕ) (T y a : R) : chart d T y (C a) = C a := by
  simp [chart]

private theorem chart_X (d : ℕ) (T y : R) (j : ℕ) : chart d T y (X j) = slot d T y j := by
  simp [chart]

/-- Usual backward Taylor chart. Slot zero on the target side is the
undetermined error term with sign chosen as `(-1)^d`. -/
def taylorSlot (d : ℕ) (T y : R) : ℕ → MvPolynomial ℕ R
  | 0 => C y + (∑ i ∈ Finset.range d, C ((-T) ^ i * T) * X (i + 1)) +
      C ((-T) ^ d * T) * X 0
  | i + 1 => if i < d then X (i + 1) else 0

def taylorChart (d : ℕ) (T y : R) :=
  eval₂Hom (C : R →+* MvPolynomial ℕ R) (taylorSlot d T y)

private theorem telescope {d n : ℕ} (hn : n ≤ d) (T y : R) :
    (∑ i ∈ Finset.range n, C ((-T) ^ i * T) * slot d T y (i + 1)) +
      C ((-T) ^ n * T) * X n = C T * X 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < d := hn
    rw [← ih hn'.le, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [slot, ite_eq_left hn', pow_succ, map_mul, map_mul, map_mul, map_neg]
    ring

/-- The triangular contact condition follows by a polynomial substitution
in the usual backward Taylor chart. -/
theorem contact_of_taylor {d m : ℕ} {T y : R} {Q : MvPolynomial ℕ R}
    (h : C (T ^ m) ∣ taylorChart d T y Q) : C (T ^ m) ∣ chart d T y Q := by
  let g : ℕ → MvPolynomial ℕ R
    | 0 => X d
    | i + 1 => slot d T y (i + 1)
  let G := eval₂Hom (C : R →+* MvPolynomial ℕ R) g
  have hC (r : R) : G (C r) = C r := by simp [G]
  have hX (i : ℕ) : G (X i) = g i := by simp [G]
  have e : G.comp (taylorChart d T y) = chart d T y := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [taylorChart, hC, chart_C]
    · intro i
      rw [RingHom.comp_apply, taylorChart, eval₂Hom_X', chart_X]
      cases i with
      | zero =>
        have hs (i : ℕ) : G (C ((-T) ^ i * T) * X (i + 1)) =
            C ((-T) ^ i * T) * slot d T y (i + 1) := by
          rw [map_mul, hC, hX]
        rw [taylorSlot, map_add, map_add, hC, map_sum, map_mul, hC, hX, add_assoc]
        simp only [hs]
        change C y + (_ + C ((-T) ^ d * T) * X d) = _
        rw [telescope le_rfl T y]
        rfl
      | succ i =>
        by_cases hi : i < d
        · simp [taylorSlot, hi, hX, g]
        · simp [taylorSlot, hi, slot]
  have hd := map_dvd G h
  rw [hC, ← RingHom.comp_apply, e] at hd
  exact hd

private theorem direction_mul (d : ℕ) (T : R) (i : ℕ) (Q P : MvPolynomial ℕ R) :
    direction d T i (Q * P) = direction d T i Q * P + Q * direction d T i P := by
  by_cases h : i < d <;> simp only [direction, h, ite_true, ite_false, pderiv_mul] <;> ring

private theorem direction_X {d i : ℕ} (hi : i ≤ d) (T y : R) (j : ℕ) :
    pderiv i (chart d T y (X j)) = chart d T y (direction d T i (X j)) := by
  cases j with
  | zero =>
    by_cases h : i = 0
    · subst i
      simp [direction, chart_X, slot, chart_C]
    · simp [direction, chart_X, slot, Ne.symm h]
  | succ j =>
    by_cases hj : j < d
    · by_cases h : j = i
      · subst j
        simp [direction, chart_X, slot, hj]
      · by_cases hh : j + 1 = i
        · subst i
          simp [direction, chart_X, slot, hj, chart_C]
        · simp [direction, chart_X, slot, hj, h, hh]
    · have hji : j + 1 ≠ i := by omega
      by_cases h : i < d
      · have hne : j ≠ i := by omega
        simp [direction, chart_X, slot, hj, hji, hne]
      · simp [direction, chart_X, slot, hj, hji, h]

/-- Chain rule with polynomial coefficients, including at the two boundary slots. -/
theorem derivative_chart {d i : ℕ} (hi : i ≤ d) (T y : R) (Q : MvPolynomial ℕ R) :
    pderiv i (chart d T y Q) = chart d T y (direction d T i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [chart_C, direction]
  | add Q P hQ hP =>
    have hd : direction d T i (Q + P) = direction d T i Q + direction d T i P := by
      by_cases h : i < d <;> simp only [direction, h, ite_true, ite_false, map_add] <;> ring
    rw [map_add, map_add, hQ, hP, hd, map_add]
  | mul_X Q j hQ =>
    rw [map_mul, pderiv_mul, hQ, direction_X hi, direction_mul, map_add, map_mul, map_mul]

/-- A mixed partial, with repetitions allowed. -/
def mixed : List ℕ → MvPolynomial ℕ R → MvPolynomial ℕ R
  | [], Q => Q
  | i::l, Q => mixed l (pderiv i Q)

/-- The same string of differentiations in contact coordinates, before substitution. -/
def shifted (d : ℕ) (T : R) : List ℕ → MvPolynomial ℕ R → MvPolynomial ℕ R
  | [], Q => Q
  | i::l, Q => shifted d T l (direction d T i Q)

/-- All derivative indices are actual slots. -/
def Valid (d : ℕ) (l : List ℕ) : Prop := ∀ i ∈ l, i ≤ d

private theorem valid_cons {d i : ℕ} {l : List ℕ} :
    Valid d (i::l) ↔ i ≤ d ∧ Valid d l := by
  simp [Valid]

theorem mixed_chart (d : ℕ) (T y : R) (l : List ℕ) (hl : Valid d l) (Q : MvPolynomial ℕ R) :
    mixed l (chart d T y Q) = chart d T y (shifted d T l Q) := by
  induction l generalizing Q with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := valid_cons.mp hl
    rw [mixed, shifted, derivative_chart hi, ih ht]

private theorem mixed_C_mul (l : List ℕ) (a : R) (Q : MvPolynomial ℕ R) :
    mixed l (C a * Q) = C a * mixed l Q := by
  induction l generalizing Q with
  | nil => rfl
  | cons i l ih => rw [mixed, mixed, pderiv_C_mul, ih]

/-- The whole shifted operator preserves the original order of contact. -/
theorem shifted_contact {d m : ℕ} {T y : R} {Q : MvPolynomial ℕ R}
    (h : C (T ^ m) ∣ chart d T y Q) {l : List ℕ} (hl : Valid d l) :
    C (T ^ m) ∣ chart d T y (shifted d T l Q) := by
  obtain ⟨P,hP⟩ := h
  rw [← mixed_chart d T y l hl, hP, mixed_C_mul]
  exact dvd_mul_right _ _

private theorem shifted_add (d : ℕ) (T : R) (l : List ℕ) (Q P : MvPolynomial ℕ R) :
    shifted d T l (Q + P) = shifted d T l Q + shifted d T l P := by
  induction l generalizing Q P with
  | nil => rfl
  | cons i l ih =>
    have hd : direction d T i (Q + P) = direction d T i Q + direction d T i P := by
      by_cases h : i < d <;> simp only [direction, h, ite_true, ite_false, map_add] <;> ring
    rw [shifted, shifted, shifted, hd, ih]

private theorem shifted_C_mul (d : ℕ) (T : R) (l : List ℕ) (a : R) (Q : MvPolynomial ℕ R) :
    shifted d T l (C a * Q) = C a * shifted d T l Q := by
  induction l generalizing Q with
  | nil => rfl
  | cons i l ih =>
    have hd : direction d T i (C a * Q) = C a * direction d T i Q := by
      by_cases h : i < d <;> simp only [direction, h, ite_true, ite_false, pderiv_C_mul] <;> ring
    rw [shifted, shifted, hd, ih]

/-- All off-diagonal terms have larger index sum at the same derivative order. -/
theorem triangular {d : ℕ} (T : R) (f : ℕ → R) (Q : MvPolynomial ℕ R)
    {l : List ℕ} (hl : Valid d l)
    (higher : ∀ r, Valid d r → r.length = l.length → l.sum < r.sum → eval f (mixed r Q) = 0) :
    eval f (shifted d T l Q) = T ^ l.length * eval f (mixed l Q) := by
  induction l generalizing Q with
  | nil => simp [shifted, mixed]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := valid_cons.mp hl
    have tail (j : ℕ) (hij : i ≤ j) (hj : j ≤ d) :
        eval f (shifted d T l (pderiv j Q)) =
            T ^ l.length * eval f (mixed l (pderiv j Q)) := by
      apply ih _ ht
      intro r hr he hs
      exact higher (j::r) (valid_cons.mpr ⟨hj,hr⟩) (by simp [he])
        (by simp only [List.sum_cons]; omega)
    rw [shifted, mixed, List.length_cons, pow_succ]
    by_cases h : i < d
    · have hzero : eval f (mixed l (pderiv (i + 1) Q)) = 0 :=
        higher ((i + 1)::l) (valid_cons.mpr ⟨h,ht⟩) rfl (by simp [List.sum_cons])
      rw [direction, ite_eq_left h, shifted_add, shifted_C_mul, map_add, map_mul,
        eval_C, tail i le_rfl hi, tail (i + 1) (by omega) h, hzero]
      ring
    · rw [direction, ite_eq_right h, add_zero, shifted_C_mul, map_mul, eval_C, tail i le_rfl hi]
      ring

/-- A lift represents the evaluated jets in triangular coordinates over the
coefficient ring itself, without any negative powers of the displacement. -/
def Lifts (d : ℕ) (T y : R) (f : ℕ → R) : Prop :=
  ∃ u : ℕ → R, ∀ i, eval u (slot d T y i) = f i

/-- At a single site, earlier vanishing identities let us cancel all but
one power of the displacement per derivative in any combination of slots. -/
theorem mixed_contact [IsDomain R] {d m : ℕ} {T y : R} {Q : MvPolynomial ℕ R}
    {f : ℕ → R} (hT : T ≠ 0) (h : C (T ^ m) ∣ chart d T y Q) (lift : Lifts d T y f)
    {l : List ℕ} (hl : Valid d l) (hm : l.length ≤ m)
    (higher : ∀ r, Valid d r → r.length = l.length → l.sum < r.sum → eval f (mixed r Q) = 0) :
    T ^ (m - l.length) ∣ eval f (mixed l Q) := by
  obtain ⟨u,hu⟩ := lift
  have e : (eval u).comp (chart d T y) = eval f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [chart_C]
    · intro i
      simp [chart_X, hu]
  have hd := map_dvd (eval u) (shifted_contact h hl)
  rw [eval_C, ← RingHom.comp_apply, e, triangular T f Q hl higher] at hd
  have pe : T ^ m = T ^ l.length * T ^ (m - l.length) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [pe] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hT)).mp hd

private theorem sum_le {d : ℕ} {l : List ℕ} (hl : Valid d l) : l.sum ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := valid_cons.mp hl
    have := ih ht
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

variable {F : Type*} [Field F]

/-- Order of contact at every point of a finite set forces a univariate
polynomial below the total degree threshold to vanish. -/
private theorem vanish {s : Finset F} {q : Polynomial F} {r : ℕ}
    (h : ∀ x ∈ s, (Polynomial.X - Polynomial.C x) ^ r ∣ q)
    (hd : q.natDegree < r * s.card) : q = 0 := by
  have hdvd : (∏ x ∈ s, (Polynomial.X - Polynomial.C x) ^ r) ∣ q := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) h
    exact (Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α := F)) hab).pow
  rw [Finset.prod_pow] at hdvd
  by_contra hq
  have hle := Polynomial.natDegree_le_of_dvd hdvd hq
  rw [Polynomial.natDegree_pow,
    Polynomial.natDegree_finsetProd_X_sub_C_eq_card s (fun a => a)] at hle
  exact (not_lt_of_ge hle) hd

/-- Vanishing of *all* mixed partials of a fixed order, by descending on the
sum of indices. The degree bound can be imposed only on nonzero evaluations. -/
theorem mixed_vanish {d m j : ℕ} {s : Finset F} {y : F → Polynomial F}
    {f : ℕ → Polynomial F} {Q : MvPolynomial ℕ (Polynomial F)}
    (contact : ∀ x ∈ s, C ((Polynomial.X - Polynomial.C x) ^ m) ∣
      chart d (Polynomial.X - Polynomial.C x) (y x) Q)
    (lift : ∀ x ∈ s, Lifts d (Polynomial.X - Polynomial.C x) (y x) f)
    (hm : j ≤ m)
    (degree : ∀ r, Valid d r → r.length = j → eval f (mixed r Q) ≠ 0 →
      (eval f (mixed r Q)).natDegree < (m - j) * s.card)
    (l : List ℕ) (hl : Valid d l) (hj : l.length = j) :
    eval f (mixed l Q) = 0 := by
  suffices aux : ∀ t : ℕ, ∀ r : List ℕ, Valid d r → r.length = j →
      j * d ≤ r.sum + t → eval f (mixed r Q) = 0 from
    aux (j * d) l hl hj (by omega)
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro r hr hlen ht
    by_cases h0 : eval f (mixed r Q) = 0
    · exact h0
    refine vanish (r := m - j) (s := s) ?_ (degree r hr hlen h0)
    intro x hx
    rw [← hlen]
    apply mixed_contact (Polynomial.X_sub_C_ne_zero x) (contact x hx) (lift x hx)
      hr (by omega)
    intro r' hr' he hs
    have hb := sum_le hr'
    rw [he, hlen] at hb
    exact ih (t - 1) (by omega) r' hr' (he.trans hlen) (by omega)

/-- Hasse jets through order `d`. -/
def jets (d : ℕ) (p : Polynomial F) (i : ℕ) :=
  if i ≤ d then Polynomial.hasseDeriv i p else 0

private theorem hasse_mul_X (p : Polynomial F) (i : ℕ) :
    Polynomial.hasseDeriv (i + 1) (p * Polynomial.X) =
      Polynomial.hasseDeriv i p + Polynomial.hasseDeriv (i + 1) p * Polynomial.X := by
  ext n
  rw [Polynomial.coeff_add, Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff,
    ← Nat.add_assoc, Polynomial.coeff_mul_X]
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.coeff_mul_X, Polynomial.hasseDeriv_coeff, Nat.choose_succ_succ',
      Nat.cast_add, add_mul, show n + 1 + i = n + (i + 1) from by omega]

/-- Polynomial coordinates simultaneously for all Hasse derivatives. -/
private theorem hasse_coordinates (p : Polynomial F) (x : F) :
    ∃ u : ℕ → Polynomial F,
      Polynomial.C (p.eval x) + (Polynomial.X - Polynomial.C x) * u 0 = p ∧
      ∀ i, u i + (Polynomial.X - Polynomial.C x) * u (i + 1) =
        Polynomial.hasseDeriv (i + 1) p := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro i
    rw [Polynomial.hasseDeriv_C (i + 1) a (by omega)]
    simp
  | add p q hp hq =>
    obtain ⟨u,hu0,hu⟩ := hp
    obtain ⟨v,hv0,hv⟩ := hq
    refine ⟨fun i => u i + v i, ?_, ?_⟩
    · rw [Polynomial.eval_add, map_add]
      exact (by
        calc
          _ = (Polynomial.C (p.eval x) + (Polynomial.X - Polynomial.C x) * u 0) +
              (Polynomial.C (q.eval x) + (Polynomial.X - Polynomial.C x) * v 0) := by ring
          _ = _ := by rw [hu0, hv0])
    · intro i
      rw [map_add, ← hu i, ← hv i]
      ring
  | monomial n a ih =>
    obtain ⟨u,hu0,hu⟩ := ih
    let q := Polynomial.C a * Polynomial.X ^ n
    let v : ℕ → Polynomial F
      | 0 => u 0 * Polynomial.X + Polynomial.C (q.eval x)
      | i + 1 => u (i + 1) * Polynomial.X + u i
    rw [pow_succ, ← mul_assoc]
    refine ⟨v, ?_, ?_⟩
    · change Polynomial.C ((q * Polynomial.X).eval x) +
        (Polynomial.X - Polynomial.C x) * (u 0 * Polynomial.X + Polynomial.C (q.eval x)) =
        q * Polynomial.X
      rw [Polynomial.eval_mul, Polynomial.eval_X, map_mul]
      calc
        _ = (Polynomial.C (q.eval x) + (Polynomial.X - Polynomial.C x) * u 0) *
              Polynomial.X := by ring
        _ = _ := congrArg (· * Polynomial.X) hu0
    · intro i
      rw [hasse_mul_X, ← hu i]
      cases i with
      | zero =>
        rw [Polynomial.hasseDeriv_zero', ← hu0]
        dsimp [v, q]
        ring
      | succ i =>
        rw [← hu i]
        dsimp [v]
        ring

/-- At every agreement the triangular chart lifts the actual jets. -/
theorem jets_lift (p : Polynomial F) (x : F) (d : ℕ) :
    Lifts d (Polynomial.X - Polynomial.C x) (Polynomial.C (p.eval x)) (jets d p) := by
  obtain ⟨u,hu0,hu⟩ := hasse_coordinates p x
  refine ⟨u, ?_⟩
  intro i
  cases i with
  | zero => simpa [jets, slot, Polynomial.hasseDeriv_zero'] using hu0
  | succ i =>
    by_cases hi : i < d
    · simpa [jets, slot, hi, Nat.succ_le_iff] using hu i
    · simp [jets, slot, hi]

/-- The ordinary coarse support with strict cutoff `L`, generated by taking
sums and multiplying by jet variables of cost `D`. Coefficients are univariate
polynomials. Zero is allowed even at the empty cutoff. -/
inductive Below (D : ℕ) : ℕ → MvPolynomial ℕ (Polynomial F) → Prop
  | zero {L : ℕ} : Below D L 0
  | coeff {L : ℕ} (a : Polynomial F) (h : a.natDegree < L) : Below D L (C a)
  | add {L : ℕ} {P Q} : Below D L P → Below D L Q → Below D L (P + Q)
  | jet {L : ℕ} {P} (i : ℕ) : Below D L P → Below D (L + D) (P * X i)

namespace Below

variable {D L : ℕ} {Q : MvPolynomial ℕ (Polynomial F)}

private theorem empty (h : Below D L Q) (hL : L = 0) : Q = 0 := by
  induction h with
  | zero => rfl
  | coeff a ha => omega
  | add _ _ hp hq => rw [hp hL, hq hL, add_zero]
  | jet i _ hp => rw [hp (by omega), zero_mul]

/-- Differentiating in any one jet saves its full coarse cost. -/
theorem deriv (h : Below D L Q) (i : ℕ) : Below D (L - D) (pderiv i Q) := by
  induction h with
  | zero =>
    rw [map_zero]
    exact .zero
  | coeff a _ =>
    rw [pderiv_C]
    exact .zero
  | add _ _ hp hq =>
    rw [map_add]
    exact .add hp hq
  | @jet L P j hP ih =>
    rw [Nat.add_sub_cancel, pderiv_mul]
    apply Below.add
    · by_cases hD : D ≤ L
      · simpa only [Nat.sub_add_cancel hD] using ih.jet j
      · rw [ih.empty (by omega), zero_mul]
        exact .zero
    · by_cases hij : i = j
      · subst i
        rw [pderiv_X_self, mul_one]
        exact hP
      · rw [pderiv_X_of_ne (Ne.symm hij), mul_zero]
        exact .zero

theorem derivatives (h : Below D L Q) (l : List ℕ) :
    Below D (L - l.length * D) (mixed l Q) := by
  induction l generalizing L Q with
  | nil => simpa [mixed] using h
  | cons i l ih =>
    rw [mixed, List.length_cons, Nat.succ_mul, Nat.add_comm, ← Nat.sub_sub]
    exact ih (h.deriv i)

/-- The coarse cutoff controls degree after substitution. -/
theorem degree (h : Below D L Q) {f : ℕ → Polynomial F} (hf : ∀ i, (f i).natDegree ≤ D)
    (hn : eval f Q ≠ 0) : (eval f Q).natDegree < L := by
  induction h with
  | zero => simp at hn
  | coeff a ha => simpa using ha
  | @add L P Q _ _ hp hq =>
    rw [map_add] at hn ⊢
    by_cases hP : eval f P = 0
    · rw [hP, zero_add] at hn ⊢
      exact hq hn
    by_cases hQ : eval f Q = 0
    · rw [hQ, add_zero] at hn ⊢
      exact hp hn
    exact Polynomial.natDegree_add_le _ _ |>.trans_lt (max_lt (hp hP) (hq hQ))
  | jet i _ hp =>
    rw [map_mul, eval_X] at hn ⊢
    have := hp (left_ne_zero_of_mul hn)
    exact Polynomial.natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le this (hf i))

private theorem jet_pow (h : Below D L Q) (i n : ℕ) :
    Below D (L + n * D) (Q * X i ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, Nat.succ_mul, ← Nat.add_assoc]
    exact ih.jet i

private theorem jets_prod {d : ℕ} (h : Below D L Q) (s : Finset (Fin (d + 1)))
    (e : Fin (d + 1) →₀ ℕ) :
    Below D (L + (∑ i ∈ s, e i) * D) (Q * ∏ i ∈ s, X i.val ^ e i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Nat.add_comm (e i),
      Nat.add_mul, ← Nat.add_assoc, mul_comm (X i.val ^ e i), ← mul_assoc]
    exact ih.jet_pow i.val (e i)

/-- The generated cutoff follows directly from the usual coefficient support bound. -/
theorem of_support {d : ℕ} {P : MvPolynomial (Fin (d + 1)) (Polynomial F)}
    (hs : ∀ e ∈ P.support, (P.coeff e).natDegree + (∑ i, e i) * D < L) :
    Below D L (rename Fin.val P) := by
  classical
  rw [P.as_sum, map_sum]
  suffices aux : ∀ s : Finset (Fin (d + 1) →₀ ℕ), s ⊆ P.support →
      Below D L (∑ e ∈ s, rename Fin.val (monomial e (P.coeff e))) from
    aux P.support (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sum_empty]
    exact .zero
  | @insert e s he ih =>
    intro hsub
    rw [Finset.sum_insert he]
    refine .add ?_ (ih (fun _ h => hsub (Finset.mem_insert_of_mem h)))
    have hle := hs e (hsub (Finset.mem_insert_self _ _))
    have hc : Below D (L - (∑ i, e i) * D) (C (P.coeff e)) :=
      .coeff _ (by omega)
    have hp := hc.jets_prod Finset.univ e
    rw [Nat.sub_add_cancel (by omega : (∑ i, e i) * D ≤ L)] at hp
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, rename_C, map_prod]
    simpa only [map_pow, rename_X] using hp

end Below

/-- From a single contact certificate to all derivatives up to order `h`.
Taking `D = k-1` and `A = s.card` gives the cutoff
`L + h*(A-k+1) ≤ m*A` when `k ≤ A`. -/
theorem all_mixed_vanish {d m h D L : ℕ} {s : Finset F} {y : F → F}
    {p : Polynomial F} {Q : MvPolynomial ℕ (Polynomial F)}
    (contact : ∀ x ∈ s, C ((Polynomial.X - Polynomial.C x) ^ m) ∣
      taylorChart d (Polynomial.X - Polynomial.C x) (Polynomial.C (y x)) Q)
    (agrees : ∀ x ∈ s, p.eval x = y x) (hp : p.natDegree ≤ D)
    (support : Below D L Q) (hm : h ≤ m) (cutoff : L + h * (s.card - D) ≤ m * s.card)
    (l : List ℕ) (hl : Valid d l) (hlen : l.length ≤ h) :
    eval (jets d p) (mixed l Q) = 0 := by
  refine mixed_vanish (j := l.length) (m := m) (s := s) (y := fun x => Polynomial.C (y x))
    (fun x hx => contact_of_taylor (contact x hx)) ?_ (hlen.trans hm) ?_ l hl rfl
  · intro x hx
    rw [← agrees x hx]
    exact jets_lift p x d
  · intro r _ hr hn
    have hdeg (i : ℕ) : (jets d p i).natDegree ≤ D := by
      unfold jets
      split
      · exact (Polynomial.natDegree_hasseDeriv_le p i).trans (by omega)
      · simp
    refine ((support.derivatives r).degree hdeg hn).trans_le ?_
    have hu := Nat.mul_le_mul_right (s.card - D) hlen
    rw [hr, Nat.sub_mul]
    rw [Nat.mul_sub] at hu
    omega

section Translate
variable {K : Type*} [Field K] {σ : Type*}

private theorem pderiv_translate (x : σ → K) (i : σ) (P : MvPolynomial σ K) :
    pderiv i (bind₁ (fun j => X j + C (x j)) P) =
      bind₁ (fun j => X j + C (x j)) (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hp hq => simp [hp, hq]
  | mul_X P j hp =>
    by_cases hij : j = i
    · subst j
      simp [hp]
    · simp [hp, hij]

private theorem coeff_zero_translate (x : σ → K) (P : MvPolynomial σ K) :
    (bind₁ (fun j => X j + C (x j)) P).coeff 0 = eval x P := by
  rw [← constantCoeff_eq, ← eval_zero, ← aeval_eq_eval, aeval_bind₁]
  simp [aeval_eq_eval]

/-- Over a field where the positive integers through `h` are nonzero,
vanishing of the partials through order `h` kills each translated coefficient
of total degree at most `h`. The coefficient map need not be surjective. -/
theorem translate_coeff_vanish {d h : ℕ} (θ : R →+* K) (f : ℕ → R)
    (Q : MvPolynomial (Fin (d + 1)) R)
    (char : ∀ t : ℕ, 0 < t → t ≤ h → (t : K) ≠ 0)
    (hv : ∀ l, Valid d l → l.length ≤ h → eval f (mixed l (rename Fin.val Q)) = 0)
    (e : Fin (d + 1) →₀ ℕ) (he : (∑ i, e i) ≤ h) :
    (bind₁ (fun i => X i + C (θ (f i.val))) (MvPolynomial.map θ Q)).coeff e = 0 := by
  classical
  by_cases hz : e = 0
  · subst e
    have hv0 : eval f (rename Fin.val Q) = 0 := hv [] (by simp [Valid]) (by simp)
    rw [eval_rename] at hv0
    rw [coeff_zero_translate, eval_map]
    exact (eval₂_comp θ (f ∘ Fin.val) Q).symm.trans (by rw [hv0, map_zero])
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra! hzero
    exact hz (Finsupp.ext hzero)
  let b := e - Finsupp.single i 1
  have hb : b + Finsupp.single i 1 = e := by
    apply tsub_add_cancel_of_le
    intro j
    by_cases hj : i = j
    · subst j
      simpa using Nat.one_le_iff_ne_zero.mpr hi
    · simp [hj]
  have hbdeg : (∑ j, b j) + 1 = ∑ j, e j := by
    conv_rhs => rw [← hb]
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  have hbi : b i ≤ ∑ j, b j :=
    Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hbK : (b i : K) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact char _ (by omega) (by omega)
  have hv' : ∀ l, Valid d l → l.length ≤ h - 1 →
      eval f (mixed l (rename Fin.val (pderiv i Q))) = 0 := by
    intro l hl hlen
    rw [← pderiv_rename Fin.val_injective i Q]
    exact hv (i.val::l) (valid_cons.mpr ⟨Nat.le_of_lt_succ i.isLt, hl⟩)
      (by rw [List.length_cons]; omega)
  have hz' := translate_coeff_vanish (h := h - 1) θ f (pderiv i Q)
    (fun t ht ht' => char t ht (by omega)) hv' b (by omega)
  rw [← pderiv_map, ← pderiv_translate, coeff_pderiv, hb] at hz'
  exact (mul_eq_zero.mp hz').resolve_right hbK
termination_by h
decreasing_by omega

/-- A point in the finite jet space after extending the coefficient ring.
In particular `θ` can be the inclusion into the rational function field. -/
def jetPoint (d : ℕ) (θ : Polynomial F →+* K) (p : Polynomial F) (i : Fin (d + 1)) :=
  θ (Polynomial.hasseDeriv i.val p)

/-- The translated-support condition used for Frobenius compression,
with the finite set of slots `Fin (d+1)` and the equation over `K`. -/
theorem translated_order {d m h D L : ℕ} {s : Finset F} {y : F → F}
    {p : Polynomial F} {Q : MvPolynomial (Fin (d + 1)) (Polynomial F)}
    (θ : Polynomial F →+* K)
    (char : ∀ t : ℕ, 0 < t → t ≤ h → (t : K) ≠ 0)
    (contact : ∀ x ∈ s, C ((Polynomial.X - Polynomial.C x) ^ m) ∣
      taylorChart d (Polynomial.X - Polynomial.C x) (Polynomial.C (y x))
        (rename Fin.val Q))
    (agrees : ∀ x ∈ s, p.eval x = y x) (hp : p.natDegree ≤ D)
    (support : ∀ e ∈ Q.support, (Q.coeff e).natDegree + (∑ i, e i) * D < L) (hm : h ≤ m)
    (cutoff : L + h * (s.card - D) ≤ m * s.card) :
    ∀ e ∈ (bind₁ (fun i => X i + C (jetPoint d θ p i)) (MvPolynomial.map θ Q)).support,
      h + 1 ≤ ∑ i, e i := by
  intro e he
  by_contra! he'
  have hv := all_mixed_vanish contact agrees hp (Below.of_support support) hm cutoff
  have hzero := translate_coeff_vanish θ (jets d p) Q char hv e (by omega)
  have ej : jetPoint d θ p = fun i : Fin (d + 1) => θ (jets d p i.val) := by
    funext i
    simp [jetPoint, jets, Nat.le_of_lt_succ i.isLt]
  rw [ej] at he
  exact mem_support_iff.mp he hzero

end Translate
end
end ProximityGap.MixedJetDescent

#print axioms ProximityGap.MixedJetDescent.triangular
#print axioms ProximityGap.MixedJetDescent.shifted_contact
#print axioms ProximityGap.MixedJetDescent.mixed_vanish
#print axioms ProximityGap.MixedJetDescent.contact_of_taylor
#print axioms ProximityGap.MixedJetDescent.jets_lift
#print axioms ProximityGap.MixedJetDescent.all_mixed_vanish
#print axioms ProximityGap.MixedJetDescent.translated_order
