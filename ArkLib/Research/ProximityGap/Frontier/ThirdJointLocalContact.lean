/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointGradeCount

/-! # Joint-cap product relations in the physical local chart

This is the scalar-parameter bridge for the seven supported product identities.
The reduction argument follows `LayeredTriangularContact`, with the additional
joint high-slot support bound retained throughout multiplication.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointLocalContact
open MvPolynomial Finset Module ThirdTaylorParent ThirdJointProductWitness
noncomputable section
variable {R : Type*} [CommRing R]

structure Chart (R : Type*) where
  T : R
  V : R
  B : R
  C : R
  E : R

def col (q : Chart R) (e : Exp) : R :=
  (q.T * (q.V-q.T*q.B+q.T^2*q.C-q.T^3*q.E))^(e 0) *
    q.V^(e 1) * q.B^(e 2) * q.C^(e 3)

theorem col_add (q : Chart R) (e f : Exp) : col q (e+f) = col q e * col q f := by
  simp only [col, Finsupp.add_apply, pow_add]
  ring

/-- Replacement support, with two resources and a strict initial key. -/
def Later (e : Exp) (b k : ℕ) (f : Exp) : Prop :=
  f 0+f 1+f 2+f 3 = e 0+e 1+e 2+e 3 ∧
  e 1+2*e 2+3*e 3 ≤ f 1+2*f 2+3*f 3 ∧
  f 1+2*f 2+3*f 3 ≤ e 1+2*e 2+3*e 3+b ∧
  f 2+f 3 ≤ e 2+e 3+k ∧ key e < key f

instance (e f : Exp) (b k : ℕ) : Decidable (Later e b k f) := by
  unfold Later; infer_instance

theorem Later.left {e f : Exp} {b k : ℕ} (h : Later e b k f)
    (g : Exp) (b' k' : ℕ) : Later (e+g) (b+b') (k+k') (f+g) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try { simp only [Finsupp.add_apply]; have := h; unfold Later at this; omega }
  simpa only [map_add, add_comm] using add_lt_add_right h.2.2.2.2 (key g)

theorem Later.right {e f : Exp} {b k : ℕ} (h : Later e b k f)
    (g : Exp) (b' k' : ℕ) : Later (g+e) (b'+b) (k'+k) (g+f) := by
  simpa only [add_comm] using h.left g b' k'

theorem Later.both {e f g h : Exp} {b k b' k' : ℕ}
    (hf : Later e b k f) (hh : Later g b' k' h) :
    Later (e+g) (b+b') (k+k') (f+h) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try { simp only [Finsupp.add_apply]; unfold Later at hf hh; omega }
  simpa only [map_add] using add_lt_add hf.2.2.2.2 hh.2.2.2.2

inductive Tail (q : Chart R) (e : Exp) (b k : ℕ) : R → Prop
  | zero : Tail q e b k 0
  | term (f : Exp) (n : ℕ) : Later e b k f → Tail q e b k (q.T^n * col q f)
  | add {v w : R} : Tail q e b k v → Tail q e b k w → Tail q e b k (v+w)
  | neg {v : R} : Tail q e b k v → Tail q e b k (-v)

variable {q : Chart R} {e f : Exp} {b k b' k' : ℕ} {v w : R}

private theorem Tail.mul_col (hv : Tail q e b k v) (f : Exp) (b' k' : ℕ) :
    Tail q (e+f) (b+b') (k+k') (v * col q f) := by
  induction hv with
  | zero => rw [zero_mul]; exact .zero
  | term a n ha => rw [mul_assoc, ← col_add]; exact .term _ _ (ha.left _ _ _)
  | add _ _ i j => rw [add_mul]; exact .add i j
  | neg _ i => rw [neg_mul]; exact .neg i

private theorem Tail.col_mul (hw : Tail q f b' k' w) (e : Exp) (b k : ℕ) :
    Tail q (e+f) (b+b') (k+k') (col q e * w) := by
  simpa only [add_comm, mul_comm] using hw.mul_col e b k

private theorem Tail.mul (hv : Tail q e b k v) (hw : Tail q f b' k' w) :
    Tail q (e+f) (b+b') (k+k') (v*w) := by
  induction hv with
  | zero => rw [zero_mul]; exact .zero
  | term a n ha =>
    induction hw with
    | zero => rw [mul_zero]; exact .zero
    | term a' n' ha' =>
      rw [mul_mul_mul_comm, ← pow_add, ← col_add]
      exact .term _ _ (ha.both ha')
    | add _ _ i j => rw [mul_add]; exact .add i j
    | neg _ i => rw [mul_neg]; exact .neg i
  | add _ _ i j => rw [add_mul]; exact .add i j
  | neg _ i => rw [neg_mul]; exact .neg i

def Witness (q : Chart R) (e : Exp) (b k g : ℕ) : Prop :=
  ∃ v, Tail q e b k v ∧ q.T^g ∣ col q e + v

private theorem Witness.base (q : Chart R) (e : Exp) (b k : ℕ) :
    Witness q e b k (e 0) := by
  refine ⟨0, .zero, ?_⟩
  rw [add_zero, col, mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_right _ _) _) _) _

private theorem Witness.mul {g g' : ℕ}
    (hv : Witness q e b k g) (hw : Witness q f b' k' g') :
    Witness q (e+f) (b+b') (k+k') (g+g') := by
  obtain ⟨v,hv,dv⟩ := hv
  obtain ⟨w,hw,dw⟩ := hw
  refine ⟨v*col q f + col q e*w + v*w,
    .add (.add (hv.mul_col _ _ _) (hw.col_mul _ _ _)) (hv.mul hw), ?_⟩
  rw [col_add, pow_add, show col q e*col q f+(v*col q f+col q e*w+v*w) =
    (col q e+v)*(col q f+w) by ring]
  exact mul_dvd_mul dv dw

private theorem parentd (q : Chart R) :
    Witness q (exponent 1 0 0 0) 1 0 2 := by
  refine ⟨-(q.T ^ 1 * col q (exponent 0 1 0 0)), (.neg (.term (exponent 0 1 0 0) 1 (by decide))), -1
      * q.T ^ 2 * q.E + 1 * q.T * q.C - 1 * q.B, ?_⟩
  simp [col, exponent]
  ring

private theorem parente (q : Chart R) :
    Witness q (exponent 1 0 0 0) 2 1 3 := by
  refine ⟨-(q.T ^ 1 * col q (exponent 0 1 0 0)) + (q.T ^ 2 * col q (exponent 0 0 1 0)), (.add (.neg
      (.term (exponent 0 1 0 0) 1 (by decide))) (.term (exponent 0 0 1 0) 2 (by decide))), -1 * q.T
      * q.E + 1 * q.C, ?_⟩
  simp [col, exponent]
  ring

private theorem parentf (q : Chart R) :
    Witness q (exponent 1 0 0 0) 3 1 4 := by
  refine ⟨-(q.T ^ 1 * col q (exponent 0 1 0 0)) + (q.T ^ 2 * col q (exponent 0 0 1 0)) + -(q.T ^ 3 *
      col q (exponent 0 0 0 1)), (.add (.add (.neg (.term (exponent 0 1 0 0) 1 (by decide))) (.term
      (exponent 0 0 1 0) 2 (by decide))) (.neg (.term (exponent 0 0 0 1) 3 (by decide)))), -1 * q.E,
      ?_⟩
  simp [col, exponent]
  ring

private theorem parentP (q : Chart R) :
    Witness q (exponent 1 1 0 0) 1 1 3 := by
  refine ⟨(q.T ^ 1 * col q (exponent 1 0 1 0)) + -(q.T ^ 1 * col q (exponent 0 2 0 0)), (.add (.term
      (exponent 1 0 1 0) 1 (by decide)) (.neg (.term (exponent 0 2 0 0) 1 (by decide)))), -1 * q.T ^
      2 * q.B * q.E - 1 * q.T * q.V * q.E + 1 * q.T * q.B * q.C + 1 * q.V * q.C - 1 * q.B ^ 2, ?_⟩
  simp [col, exponent]
  ring

private theorem parentQ (q : Chart R) :
    Witness q (exponent 1 1 0 0) 2 1 4 := by
  refine ⟨-(q.T ^ 2 * col q (exponent 1 0 0 1)) + (q.T ^ 2 * col q (exponent 0 1 1 0)) + -(q.T ^ 1 *
      col q (exponent 0 2 0 0)), (.add (.add (.neg (.term (exponent 1 0 0 1) 2 (by decide))) (.term
      (exponent 0 1 1 0) 2 (by decide))) (.neg (.term (exponent 0 2 0 0) 1 (by decide)))), 1 * q.T ^
      2 * q.C * q.E - 1 * q.T * q.C ^ 2 - 1 * q.V * q.E + 1 * q.B * q.C, ?_⟩
  simp [col, exponent]
  ring

private theorem parentR (q : Chart R) :
    Witness q (exponent 1 0 1 0) 2 1 4 := by
  refine ⟨-(q.T ^ 1 * col q (exponent 0 1 1 0)) + -(q.T ^ 2 * col q (exponent 0 1 0 1)) + (q.T ^ 1 *
      col q (exponent 1 0 0 1)) + (q.T ^ 2 * col q (exponent 0 0 2 0)), (.add (.add (.add (.neg
      (.term (exponent 0 1 1 0) 1 (by decide))) (.neg (.term (exponent 0 1 0 1) 2 (by decide))))
      (.term (exponent 1 0 0 1) 1 (by decide))) (.term (exponent 0 0 2 0) 2 (by decide))), -1 * q.T
      * q.C * q.E - 1 * q.B * q.E + 1 * q.C ^ 2, ?_⟩
  simp [col, exponent]
  ring

private theorem parentT (q : Chart R) :
    Witness q (exponent 1 2 0 0) 1 1 4 := by
  refine ⟨-(q.T ^ 1 * col q (exponent 2 0 0 1)) + -(q.T ^ 0 * col q (exponent 2 0 1 0)) + (q.T ^ 1 *
      col q (exponent 1 1 1 0)) + (q.T ^ 1 * col q (exponent 1 1 1 0)) + -(q.T ^ 1 * col q (exponent
      0 3 0 0)), (.add (.add (.add (.add (.neg (.term (exponent 2 0 0 1) 1 (by decide))) (.neg
      (.term (exponent 2 0 1 0) 0 (by decide)))) (.term (exponent 1 1 1 0) 1 (by decide))) (.term
      (exponent 1 1 1 0) 1 (by decide))) (.neg (.term (exponent 0 3 0 0) 1 (by decide)))), -1 * q.T
      ^ 5 * q.C * q.E ^ 2 - 1 * q.T ^ 4 * q.B * q.E ^ 2 + 2 * q.T ^ 4 * q.C ^ 2 * q.E - 1 * q.T ^ 3
      * q.C ^ 3 + 2 * q.T ^ 2 * q.V * q.C * q.E - 2 * q.T ^ 2 * q.B ^ 2 * q.E + 1 * q.T ^ 2 * q.B *
      q.C ^ 2 - 2 * q.T * q.V * q.C ^ 2 + 1 * q.T * q.B ^ 2 * q.C - 1 * q.V ^ 2 * q.E + 2 * q.V *
      q.B * q.C - 1 * q.B ^ 3, ?_⟩
  simp [col, exponent]
  ring

private theorem exponent_add (s i j l s' i' j' l' : ℕ) :
    exponent s i j l + exponent s' i' j' l' = exponent (s+s') (i+i') (j+j') (l+l') := by
  ext a
  fin_cases a <;> simp [exponent]

/-- Every product certificate holds in the physical parameter chart. -/
theorem realize {s i j b k g : ℕ} (h : ThirdJointContactGain.Attains s i j b k g)
    (l : ℕ) (q : Chart R) : Witness q (exponent s i j l) b k (s+g) := by
  induction h with
  | zero s i j b k => simpa [exponent] using Witness.base q (exponent s i j l) b k
  | d h ih =>
    have hh := ih.mul (parentd q)
    simp only [exponent_add, Nat.add_zero] at hh
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  | e h ih =>
    have hh := ih.mul (parente q)
    simp only [exponent_add, Nat.add_zero] at hh
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  | f h ih =>
    have hh := ih.mul (parentf q)
    simp only [exponent_add, Nat.add_zero] at hh
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  | conic h ih =>
    have hh := ih.mul (parentP q)
    simp only [exponent_add, Nat.add_zero] at hh
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  | second h ih =>
    have hh := ih.mul (parentQ q)
    simp only [exponent_add, Nat.add_zero] at hh
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  | mixed h ih =>
    have hh := ih.mul (parentR q)
    simp only [exponent_add, Nat.add_zero] at hh
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  | cubic h ih =>
    have hh := ih.mul (parentT q)
    simp only [exponent_add, Nat.add_zero] at hh
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

open ThirdTaylorParentBand ThirdJointGradeCount

private def remaining (t W K : ℕ) (e : Exp) : ℕ :=
  ((band t 0 W K).filter fun a => key e < key a).card

private theorem decreases {t W K : ℕ} {e f : Exp}
    (hf : f ∈ band t 0 W K) (hlt : key e < key f) :
    remaining t W K f < remaining t W K e := by
  classical
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro a ha
    have hh := mem_filter.mp ha
    exact mem_filter.mpr ⟨hh.1, hlt.trans hh.2⟩
  · intro heq
    have hh : f ∈ (band t 0 W K).filter (fun a => key e < key a) :=
      mem_filter.mpr ⟨hf,hlt⟩
    rw [← heq] at hh
    exact (lt_irrefl _) (mem_filter.mp hh).2

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

private theorem Tail.map_mem (hv : Tail q e b k v) (f : R →+ M)
    (S : Submodule F M) (n : ℕ)
    (step : ∀ a, Later e b k a → ∀ l : ℕ, f (q.T^l * col q a) ∈ S) :
    f (q.T^n*v) ∈ S := by
  induction hv with
  | zero => rw [mul_zero,map_zero]; exact S.zero_mem
  | term a l ha => rw [← mul_assoc,← pow_add]; exact step a ha _
  | add _ _ i j => rw [mul_add,map_add]; exact S.add_mem i j
  | neg _ i => rw [mul_neg,map_neg]; exact S.neg_mem i

/-- Physical columns for an arbitrary profile, with unrestricted scalar powers. -/
def output (V : ℕ) (W K : ℕ → ℕ) (q : Chart R) (f : R →+ M) : Set M :=
  {y | ∃ t ≤ V, ∃ e ∈ band t 0 (W t) (K t), ∃ n : ℕ, f (q.T^n * col q e) = y}

/-- Product rank for nonrectangular grade choices in any physical chart.
No field-size, characteristic, rank-oracle or polynomial-kernel premise occurs. -/
theorem rank_le_profile (m V : ℕ) (W K : ℕ → ℕ) (q : Chart R) (f : R →+ M)
    (hf : ∀ P : R, q.T^m ∣ P → f P = 0) :
    finrank F (Submodule.span F (output V W K q f)) ≤ profile m V W K := by
  classical
  let J := Σ t : Fin (V+1), Σ e : ↥(band t.val 0 (W t.val) (K t.val)),
    Fin (deficit m (W t.val) (K t.val) e.val)
  let vec : J → M := fun j => f (q.T^j.2.2.val * col q j.2.1.val)
  let S := Submodule.span F (Set.range vec)
  have red (t : ℕ) (ht : t ≤ V) (e : Exp) (he : e ∈ band t 0 (W t) (K t))
      (n : ℕ) : f (q.T^n * col q e) ∈ S := by
    induction hn : remaining t (W t) (K t) e using Nat.strong_induction_on generalizing e n with
    | ind d ih =>
      by_cases h : n < deficit m (W t) (K t) e
      · exact Submodule.subset_span ⟨⟨⟨t,by omega⟩,⟨e,he⟩,⟨n,h⟩⟩,rfl⟩
      let b := W t-(e 1+2*e 2+3*e 3)
      let k := K t-(e 2+e 3)
      let g := ThirdJointContactGain.gain (e 0) (e 1) (e 2) b k
      have hw := realize (ThirdJointContactGain.attain (e 0) (e 1) (e 2) b k) (e 3) q
      have heq : exponent (e 0) (e 1) (e 2) (e 3) = e := by
        ext i; fin_cases i <;> simp [exponent]
      rw [heq] at hw
      obtain ⟨v,hv,dv⟩ := hw
      have kill : f (q.T^n*(col q e+v)) = 0 := by
        apply hf
        apply dvd_trans (pow_dvd_pow q.T (show m ≤ n+(e 0+g) by
          dsimp [deficit] at h
          dsimp [g,b,k]
          omega))
        rw [pow_add]
        exact mul_dvd_mul (dvd_refl _) dv
      rw [mul_add,map_add] at kill
      rw [eq_neg_of_add_eq_zero_left kill]
      apply S.neg_mem
      apply hv.map_mem f S n
      intro a ha l
      have hab : a ∈ band t 0 (W t) (K t) := by
        have hh := (mem_band _ _ _ _ _).mp he
        apply (mem_band _ _ _ _ _).mpr
        dsimp [Later,b,k] at ha
        omega
      exact ih _ ((decreases hab ha.2.2.2.2).trans_eq hn) a hab l rfl
  have hs : Submodule.span F (output V W K q f) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,e,he,n,rfl⟩
    exact red t ht e he n
  let _ : Module.Finite F S := Module.Finite.span_of_finite F (Set.finite_range vec)
  refine (Submodule.finrank_mono hs).trans ((finrank_range_le_card (R := F) vec).trans ?_)
  simp only [J,Fintype.card_sigma,Fintype.card_fin]
  simp only [sum_coe_sort]
  change (∑ t : Fin (V+1), count m t.val (W t.val) (K t.val)) ≤ profile m V W K
  rw [Fin.sum_univ_eq_sum_range (fun t => count m t (W t) (K t)) (V+1)]
  exact le_rfl

#print axioms realize
#print axioms rank_le_profile
end
end ProximityGap.ThirdJointLocalContact
