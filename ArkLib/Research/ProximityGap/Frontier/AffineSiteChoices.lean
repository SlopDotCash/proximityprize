/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib
import ArkLib.Data.CodingTheory.ProximityGenerator.AffineGenerator
import ArkLib.Data.CodingTheory.InterleavedCode
import ArkLib.Data.CodingTheory.ReedSolomon

/-!
# Local affine choices in an operational bad family

Three labels assigned the same local affine function force their interpolant at
that site. A fixed global affine function of the label accounts for at most one
nonjoint label per site. All counts in this file are with replacement.
-/
set_option autoImplicit false
namespace ProximityGap.AffineSiteChoices
open Finset

section Arithmetic

theorem cubic_tangent (a b : ℕ) : 3*b^2*a ≤ a^3+2*b^3 := by
  have h : 0 ≤ ((a:ℤ)-b)^2 * (a + 2*b : ℤ) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have z : 3*(b:ℤ)^2*a ≤ (a:ℤ)^3+2*(b:ℤ)^3 := by linarith
  exact_mod_cast z

/-- Each of the t classes contributes the cube of its size. -/
theorem cubic_mass {t m : ℕ} (ht : 0 < t) (a : Fin t → ℕ) (ha : ∑ j, a j = m) :
    m^3 ≤ t^2 * ∑ j, (a j)^3 := by
  have h := sum_le_sum (s := (univ : Finset (Fin t))) fun j _ => cubic_tangent (t*a j) m
  simp only [mul_pow, sum_add_distrib, ← mul_sum, ha, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin] at h
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [h]

variable {Z : Type*} [Fintype Z] {t : ℕ}

/-- A site covered by t affine choices gives at least this many same-choice triples. -/
theorem collision_mass (ht : 0 < t) (c : Z → Fin t) :
    Fintype.card Z ^ 3 ≤ t^2 *
      ∑ x : Z, ∑ y : Z, ∑ z : Z, if c x = c y ∧ c x = c z then 1 else 0 := by
  classical
  let b (j : Fin t) (x : Z) : ℕ := if c x = j then 1 else 0
  let a (j : Fin t) := ∑ x, b j x
  have ha : ∑ j, a j = Fintype.card Z := by
    unfold a
    rw [sum_comm]
    simp [b]
  have he (x y z : Z) : (if c x = c y ∧ c x = c z then 1 else 0 : ℕ) =
      ∑ j, b j x * b j y * b j z := by
    simp only [b, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, if_true]
    by_cases h : c x = c y <;> by_cases h' : c x = c z <;> simp [h, h', eq_comm]
  have hsum : ∑ x : Z, ∑ y : Z, ∑ z : Z, (if c x = c y ∧ c x = c z then 1 else 0 : ℕ) =
      ∑ j, (a j)^3 := by
    simp_rw [he]
    calc
      _ = ∑ x : Z, ∑ y : Z, ∑ j, ∑ z : Z, b j x * b j y * b j z := by
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        rw [sum_comm]
      _ = ∑ x : Z, ∑ j, ∑ y : Z, ∑ z : Z, b j x * b j y * b j z := by
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
      _ = ∑ j, (a j)^3 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        simp only [← mul_sum, ← sum_mul, a, pow_succ, pow_zero, one_mul]
  rw [hsum]
  exact cubic_mass ht a ha

end Arithmetic

variable {F I V Z : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype Z]

/-- For an explained label, a joint explanation by the proposed global pair
must fail somewhere on the original support. -/
def Nonjoint (C : Submodule F (I → V)) (label : Z → F) (w : Z → I → V)
    (u v : I → V) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∀ x, w x = p + label x • q →
    ∃ i, w x i = u i + label x • v i ∧ (p i ≠ u i ∨ q i ≠ v i)

/-- The same mismatch of two affine functions cannot occur at two labels. -/
theorem determine {a b : F} (h : a ≠ b) {p q u v : V}
    (ha : p + a • q = u + a • v) (hb : p + b • q = u + b • v) :
    p = u ∧ q = v := by
  have hd : (a-b) • q = (a-b) • v := by
    rw [sub_smul, sub_smul]
    calc
      _ = (p + a • q) - (p + b • q) := by abel
      _ = (u + a • v) - (u + b • v) := by rw [ha, hb]
      _ = _ := by abel
  have hq : q = v := by
    simpa [smul_smul, sub_ne_zero.mpr h] using congrArg (fun z : V => (a-b)⁻¹ • z) hd
  exact ⟨add_right_cancel (by simpa [hq] using ha : p + a • v = u + a • v), hq⟩

open Classical in
/-- A global affine trajectory contains at most n of the selected nonjoint labels. -/
theorem trajectory_bound {C : Submodule F (I → V)} {label : Z → F} {w : Z → I → V}
    {u v : I → V} (hz : Function.Injective label) (hn : Nonjoint C label w u v)
    {p q : I → V} (hp : p ∈ C) (hq : q ∈ C) :
    (univ.filter fun x => w x = p + label x • q).card ≤ Fintype.card I := by
  classical
  let T := univ.filter fun x => w x = p + label x • q
  have hh (x : T) := hn p hp q hq x.val (mem_filter.mp x.property).2
  choose site hs using hh
  have hi : Function.Injective site := by
    intro x y hxy
    apply Subtype.ext
    apply hz
    by_contra h
    have hx := (hs x).1
    have hy := (hs y).1
    rw [(mem_filter.mp x.property).2, Pi.add_apply, Pi.smul_apply] at hx
    rw [(mem_filter.mp y.property).2, Pi.add_apply, Pi.smul_apply, ← hxy] at hy
    obtain ⟨hp',hq'⟩ := determine h hx hy
    exact (hs x).2.elim (fun hn' => hn' hp') (fun hn' => hn' hq')
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective site hi

variable {t : ℕ} {C : Submodule F (I → V)} {label : Z → F} {w : Z → I → V}
    {u v : I → V} {K : ℕ} {T : Finset I} {c : I → Z → Fin t}

/-- A choice is local to a site. It need not have coefficients in the code. -/
def Covered (label : Z → F) (w : Z → I → V) (T : Finset I) (c : I → Z → Fin t) : Prop :=
  ∀ i ∈ T, ∀ j, ∃ a b : V, ∀ x, c i x = j → w x i = a + label x • b

/-- Agreement of two codewords on more than K sites forces equality. -/
def Unique (C : Submodule F (I → V)) (K : ℕ) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∀ S : Finset I, (∀ i ∈ S, p i = q i) → K < S.card → p = q

def hits (T : Finset I) (c : I → Z → Fin t) (x y z : Z) :=
  (T.filter fun i => c i x = c i y ∧ c i x = c i z).card

theorem hits_bound (x y z : Z) : hits T c x y z ≤ Fintype.card I :=
  card_le_univ _

theorem total_lower (ht : 0 < t) :
    T.card * Fintype.card Z ^ 3 ≤ t^2 * ∑ x, ∑ y, ∑ z, hits T c x y z := by
  have h := sum_le_sum (s := T) fun i _ => collision_mass ht (c i)
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_comm] at h
  refine h.trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [hits, ← sum_filter, sum_const, smul_eq_mul, mul_one]

theorem interpolate (hz : Function.Injective label) (hw : ∀ x, w x ∈ C)
    {x y : Z} (hxy : x ≠ y) :
    ∃ p ∈ C, ∃ q ∈ C, w x = p + label x • q ∧ w y = p + label y • q := by
  let q := (label y - label x)⁻¹ • (w y - w x)
  have hq : q ∈ C := C.smul_mem _ (C.sub_mem (hw y) (hw x))
  refine ⟨w x - label x • q, C.sub_mem (hw x) (C.smul_mem _ hq), q, hq, ?_, ?_⟩
  · abel
  · have h : (label y - label x) • q = w y - w x := by
      unfold q
      rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (hz.ne hxy.symm)),
        one_smul]
    rw [sub_smul] at h
    calc
      w y = w x + (w y - w x) := by abel
      _ = _ := by rw [← h]; abel

theorem recover (hz : Function.Injective label) (hw : ∀ x, w x ∈ C)
    (hu : Unique C K) (hc : Covered label w T c)
    {x y : Z} (hxy : x ≠ y) {p q : I → V} (hp : p ∈ C) (hq : q ∈ C)
    (hx : w x = p + label x • q) (hy : w y = p + label y • q)
    (z : Z) (h : K < hits T c x y z) : w z = p + label z • q := by
  refine hu _ (hw z) _ (C.add_mem hp (C.smul_mem _ hq)) _ ?_ h
  intro i hi
  obtain ⟨hT, h₁, h₂⟩ := mem_filter.mp hi
  obtain ⟨a,b,hab⟩ := hc i hT (c i x)
  have he := hab x rfl
  have hf := hab y h₁.symm
  rw [hx, Pi.add_apply, Pi.smul_apply] at he
  rw [hy, Pi.add_apply, Pi.smul_apply] at hf
  obtain ⟨ha,hb⟩ := determine (hz.ne hxy) he hf
  rw [hab z h₂.symm, Pi.add_apply, Pi.smul_apply, ha, hb]

theorem pair_upper (hz : Function.Injective label) (hw : ∀ x, w x ∈ C)
    (hn : Nonjoint C label w u v) (hu : Unique C K) (hc : Covered label w T c)
    {x y : Z} (hxy : x ≠ y) :
    ∑ z, hits T c x y z ≤ Fintype.card Z * K + Fintype.card I * Fintype.card I := by
  classical
  obtain ⟨p,hp,q,hq,hx,hy⟩ := interpolate hz hw hxy
  have hh (z : Z) : hits T c x y z ≤ K +
      (if w z = p + label z • q then Fintype.card I else 0) := by
    split_ifs with h
    · exact (hits_bound x y z).trans (Nat.le_add_left _ _)
    · exact le_of_not_gt fun h' =>
        h (recover hz hw hu hc hxy hp hq hx hy z (by simpa using h'))
  have h := sum_le_sum (s := univ) fun z _ => hh z
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    card_univ] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (trajectory_bound hz hn hp hq)) _)

theorem total_upper (hz : Function.Injective label) (hw : ∀ x, w x ∈ C)
    (hn : Nonjoint C label w u v) (hu : Unique C K) (hc : Covered label w T c) :
    ∑ x, ∑ y, ∑ z, hits T c x y z ≤
      (Fintype.card Z * K + Fintype.card I * (Fintype.card I + 1)) *
        Fintype.card Z ^ 2 := by
  classical
  let L := Fintype.card Z
  let n := Fintype.card I
  have h (x y : Z) : ∑ z, hits T c x y z ≤
      L * K + n * n + (if x = y then L * n else 0) := by
    split_ifs with hh
    · have hb := sum_le_sum (s := univ) fun z _ => hits_bound (T := T) (c := c) x y z
      rw [sum_const, smul_eq_mul, card_univ] at hb
      exact hb.trans (Nat.le_add_left _ _)
    · rw [add_zero]
      exact pair_upper hz hw hn hu hc hh
  have h' := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => h x y
  refine h'.trans_eq ?_
  simp [sum_add_distrib, n, L]
  ring

/-- If the number of nonjoint labels exceeds the indicated finite-size loss,
at most t² K sites can be explained by t local affine functions each. -/
theorem site_bound (hz : Function.Injective label) (hw : ∀ x, w x ∈ C)
    (hn : Nonjoint C label w u v) (hu : Unique C K) (hc : Covered label w T c)
    (ht : 0 < t)
    (hL : t^2 * (Fintype.card I * (Fintype.card I + 1)) < Fintype.card Z) :
    T.card ≤ t^2 * K := by
  have h := (total_lower (T := T) (c := c) ht).trans
    (Nat.mul_le_mul_left _ (total_upper hz hw hn hu hc))
  have hp : 0 < Fintype.card Z := lt_of_le_of_lt (Nat.zero_le _) hL
  have h' : T.card * Fintype.card Z ≤ t^2 *
      (Fintype.card Z * K + Fintype.card I * (Fintype.card I + 1)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    nlinarith only [h]
  by_contra! hh
  have h'' := Nat.mul_le_mul_right (Fintype.card Z) (Nat.succ_le_of_lt hh)
  nlinarith only [hL, h', h'']

/-- For the four production dimensions one may use respectively one, two, two
and four choices. -/
theorem production (hz : Function.Injective label) (hw : ∀ x, w x ∈ C)
    (hn : Nonjoint C label w u v) (hu : Unique C K) (hc : Covered label w T c)
    (hI : Fintype.card I = 2^30)
    (hL : 154095187621958656428822154526901524485 < Fintype.card Z)
    (hr : (K = 2^29 - 1 ∧ t = 1) ∨ (K = 2^28 - 1 ∧ t = 2) ∨
          (K = 2^27 - 1 ∧ t = 2) ∨ (K = 2^26 - 1 ∧ t = 4)) :
    T.card ≤ t^2 * K := by
  apply site_bound hz hw hn hu hc
  · rcases hr with h|h|h|h <;> rw [h.2] <;> decide
  · apply lt_trans _ hL
    rw [hI]
    rcases hr with h|h|h|h <;> rw [h.2] <;> decide

#print axioms site_bound
#print axioms production

section Operational

open CoreDefinitions LinearCode LinearTransformations AffineMCALemmas Affine Code

variable {ι 𝔽 A X : Type} [Fintype ι] [Field 𝔽] [AddCommGroup A] [Module 𝔽 A]
  {MC : ModuleCode ι 𝔽 A} {W : Fin 2 → ι → A} {z : X → 𝔽} {δ : ℝ}

/-- Retain the original nonjoint support when selecting each witness. -/
def Witnesses (MC : ModuleCode ι 𝔽 A) (W : Fin 2 → ι → A) (z : X → 𝔽)
    (δ : ℝ) (a : X → ι → A) : Prop :=
  ∀ x, a x ∈ MC ∧ ∃ S : Finset ι,
    (Fintype.card ι : ℝ) * (1 - δ) ≤ S.card ∧
    (∀ i ∈ S, a x i = W 0 i + z x • W 1 i) ∧
    ∃ j, projectedWord (W j) S ∉ projectedCodeSubmod MC S

theorem select_witnesses (h : ∀ x, IsMCA (AffineLineGenerator 𝔽) MC (z x) W δ) :
    ∃ a, Witnesses MC W z δ a := by
  have he (x : X) : ∃ b ∈ MC, ∃ S : Finset ι,
      (Fintype.card ι : ℝ) * (1 - δ) ≤ S.card ∧
      (∀ i ∈ S, b i = W 0 i + z x • W 1 i) ∧
      ∃ j, projectedWord (W j) S ∉ projectedCodeSubmod MC S := by
    obtain ⟨S,hS,hb,hj⟩ := h x
    rw [affineLineGenerator_sum_smul] at hb
    obtain ⟨b,hb',he⟩ := (mem_projectedCodeSubmod_iff MC S _).mp hb
    exact ⟨b,hb',S,hS,fun i hi => (congrFun he ⟨i,hi⟩).symm,hj⟩
  choose a ha using he
  exact ⟨a,ha⟩

theorem Witnesses.nonjoint {a : X → ι → A} (h : Witnesses MC W z δ a) :
    Nonjoint MC z a (W 0) (W 1) := by
  intro p hp q hq x hx
  obtain ⟨_,S,_,hag,j,hj⟩ := h x
  by_contra! he
  apply hj
  apply (mem_projectedCodeSubmod_iff MC S _).mpr
  fin_cases j
  · exact ⟨p,hp,funext fun i => (he i (hag i i.property)).1.symm⟩
  · exact ⟨q,hq,funext fun i => (he i (hag i i.property)).2.symm⟩

theorem rs_unique (D : ι ↪ 𝔽) (κ : Type) (k : ℕ) :
    Unique ((ReedSolomon.code D k) ^⋈ κ) (k - 1) := by
  intro p hp q hq S hag hS
  funext i j
  have he := ReedSolomon.eq_of_agree_of_card_le (hp j) (hq j)
    (show k ≤ S.card by omega) (fun r hr => congrFun (hag r hr) j)
  exact congrFun he i

/-- The cover bound holds for every selection of actual MCA witnesses on
an interleaved RS code. No restriction on the set of other joint supports. -/
theorem operational_rs [Fintype X] {D : ι ↪ 𝔽} {κ : Type} {k : ℕ}
    {a : X → ι → κ → 𝔽} {U : Fin 2 → ι → κ → 𝔽} {S : Finset ι}
    {choices : ι → X → Fin t} (hz : Function.Injective z)
    (h : Witnesses ((ReedSolomon.code D k) ^⋈ κ) U z δ a)
    (hc : Covered z a S choices) (ht : 0 < t)
    (hL : t^2 * (Fintype.card ι * (Fintype.card ι + 1)) < Fintype.card X) :
    S.card ≤ t^2 * (k - 1) :=
  site_bound hz (fun x => (h x).1) h.nonjoint (rs_unique D κ k) hc ht hL

#print axioms select_witnesses
#print axioms operational_rs

end Operational
end ProximityGap.AffineSiteChoices
