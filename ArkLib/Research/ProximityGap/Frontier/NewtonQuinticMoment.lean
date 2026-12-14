/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonQuintic

/-! # The minimum-margin Newton row at 723167700 agreements

For the partition of fifteen as five threes, the odds of a hit need
no evaluation charge. Only the discriminant and content are charged.
We deduce the strict second moment directly from a quintic factor,
a global hit total, and the tight contact hypothesis.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.NewtonSylvester.Quintic

private def cap (b s h : ℕ) := min (3*s+2*h) (3*b+h+3)
private def fee (b s : ℕ) := b*(b-1)+(if b < s then 1 else 0)

/-- The scaled quadratic is nonnegative even on the entire real line
for all states after clipping the content at three. -/
private theorem checked :
    ∀ b s : Fin 6, ∀ h : Fin 4, b.val ≤ s.val →
      (1269633517+100000000*cap b.val s.val h.val)^2 ≤
        4*1944922511*(548267834+33672722*fee b.val s.val+100000000*h.val) := by
  decide +kernel

private theorem base {b s h : ℕ} (hb : b ≤ s) (hs : s ≤ 5) (hh : h ≤ 3) (p : ℝ) :
    100000000 * (p * cap b s h) ≤
      548267834 + (-1269633517)*p + 1944922511*p^2 + 33672722*(fee b s : ℝ) +
      100000000*(h : ℝ) := by
  have ht : (1269633517+100000000*(cap b s h : ℝ))^2 ≤
      4*1944922511*(548267834+33672722*(fee b s : ℝ)+100000000*(h : ℝ)) := by
    exact_mod_cast (checked ⟨b,by omega⟩ ⟨s,by omega⟩ ⟨h,by omega⟩ hb)
  nlinarith only [ht, sq_nonneg (2*1944922511*p - (1269633517+100000000*(cap b s h : ℝ)))]

theorem site {b s h g z : ℕ} {p : ℝ} (hb : b ≤ s) (hs : s ≤ 5)
    (hg : g ≤ 3*s+2*h) (hg' : g ≤ 3*b+h+3)
    (hz : b*(b-1)+(if b < s then 1 else 0) ≤ z) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    100000000 * (p * g) ≤
      548267834 + (-1269633517)*p + 1944922511*p^2 + 33672722*(z : ℝ) +
      100000000*(h : ℝ) := by
  let t := min h 3
  have ht : t ≤ 3 := min_le_right _ _
  have hbase := base hb hs ht p
  have hfee : (fee b s : ℝ) ≤ z := by exact_mod_cast (show fee b s ≤ z from hz)
  have hclip : (g : ℝ) + t ≤ (cap b s t : ℝ) + h := by
    exact_mod_cast (show g + t ≤ cap b s t + h by unfold cap t; omega)
  have hth : (t : ℝ) ≤ h := by exact_mod_cast (min_le_left h 3)
  nlinarith only [hbase, hfee, mul_le_mul_of_nonneg_left hclip hp,
    mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr hth)]

open TraceBands TraceBands.Forward

variable {K : Type*} [Field K]

/-- The limiting half-rate row. Here E is the quintic excess, while
the scalar content contributes its actual degree. The tight lower
bound uses the weight-eight constant four, with no excess ceiling. -/
theorem second_moment {I : Finset K} {B : Key → K[X][X]} {e : Key}
    {c : K[X]} {F : K[X][X]} {E : ℕ} {y : K → K} {g : K → ℕ} {p : K → ℝ}
    (hchar : (637560 : K) ≠ 0) (hw : wt e = 8) (hr : e.r ≤ 1) (hl : len e = 3)
    (hc : c ≠ 0) (hb : B e = C c * F^3)
    (hd : F.natDegree = 5) (hd' : F.derivative.natDegree = F.natDegree-1)
    (hf : DegreeBound F F.natDegree 536870911 E 0)
    (hne : resultant F F.derivative ≠ 0)
    (hn : I.card = 1073741824)
    (hprim : ∀ a ∈ I, F.map (evalRingHom a) ≠ 0)
    (hcontact : ∀ a ∈ I, Contact B a (y a) (g a))
    (hp : ∀ a ∈ I, 0 ≤ p a ∧ p a ≤ 1)
    (hm : ∑ a ∈ I, p a = 723167700)
    (htight : 17 * 536870911 + 723167700 - 4 - 22000000 +
        (c.natDegree : ℝ) + 3 * E ≤ ∑ a ∈ I, p a * g a) :
    455 / 1000 * (I.card : ℝ) < ∑ a ∈ I, (p a)^2 := by
  obtain ⟨P,hdisc,hdeg⟩ := discriminant_factor (by omega : 0 < F.natDegree) hd' hf hne
  have hsite (a : K) (ha : a ∈ I) :
      100000000 * (p a * g a) ≤
        548267834 + (-1269633517)*p a + 1944922511*(p a)^2 +
        33672722 * (P.rootMultiplicity a : ℝ) + 100000000 * (c.rootMultiplicity a : ℝ) := by
    obtain ⟨b,s,hbs,hs,hg,hg',hz⟩ :=
      local_constraints hchar hw hr hl hc hb (hcontact a ha) hd hd' (hprim a ha) hne hdisc
    exact site hbs hs hg hg' hz (hp a ha).1 (hp a ha).2
  have hsum := sum_le_sum (s := I) hsite
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hm, hn] at hsum
  have hC : (∑ a ∈ I, (c.rootMultiplicity a : ℝ)) ≤ c.natDegree := by
    exact_mod_cast TraceCentre.content_charge I c
  rw [hd] at hdeg
  have hP : (∑ a ∈ I, (P.rootMultiplicity a : ℝ)) ≤ 20 * 536870911 + 8 * (E : ℝ) := by
    have hbudget : ∑ a ∈ I, P.rootMultiplicity a ≤ 20 * 536870911 + 8 * E :=
      (TraceCentre.content_charge I P).trans hdeg
    exact_mod_cast hbudget
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  rw [hn]
  norm_num at hsum ⊢
  linarith only [hsum, hC, hP, hE, htight]

#print axioms site
#print axioms second_moment

end ProximityGap.NewtonSylvester.Quintic
