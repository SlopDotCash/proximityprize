/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LocatorAnnihilator
import ArkLib.Research.ProximityGap.RankReview

/-!
# Compatibility with the simultaneous-support operational test

The support predicate used in the annihilator proof works with any generating
basis of the Reed–Solomon submodule. A common pair of words is essential.
-/
noncomputable section
open Code Finset Module ProximityPrize.RankReview
open ProximityGap.ProjectiveQuotientSupport ProximityGap.SimultaneousSupportRank
namespace ProximityGap.LocatorAnnihilator

variable {K I D : Type} [Field K] [Finite K] [Nonempty I] [Fintype D]

/-- Evaluation of a generating basis in an arbitrary coordinate system. -/
def generator {C : Submodule K (I → K)} (b : Basis D K C) (i : I) (d : D) : K :=
  (b d : I → K) i

private theorem fits_iff [Finite I] {C : Submodule K (I → K)} (b : Basis D K C)
    (s : Finset I) (w : I → K) :
    fits (generator b) s w ↔ w ∈ restrictedCode C s := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite K
  rw [show w ∈ restrictedCode C s ↔ ∃ c ∈ C, ∀ i ∈ s, c i = w i from
    quotient_mk_mem_quotientSupportSubmodule_iff C s w]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(b.equivFun.symm t).val, (b.equivFun.symm t).property, fun i hi => ?_⟩
    rw [← ht i hi, b.equivFun_symm_apply]
    simp [generator, mul_comm]
  · rintro ⟨c, hc, he⟩
    refine ⟨b.equivFun ⟨c,hc⟩, fun i hi => ?_⟩
    have h := congrArg (fun y : C => (y : I → K) i) (b.sum_equivFun ⟨c,hc⟩)
    rw [← he i hi]
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, generator, mul_comm] using h

/-- There is a simultaneous rank failure iff one pair has enough nonjoint
labels. This identifies the set used by the squarefree annihilator theorem. -/
theorem rank_iff [Fintype I] (x : I ↪ K) (k B : ℕ) (e : Fin (Fintype.card I + 1))
    (b : Basis D K (ReedSolomon.code x k)) :
    mcaFails x k B e ↔ ∃ (u v : I → K) (T : Finset K), T.card = B + 1 ∧
      ∀ a ∈ T, bad (generator b) u v (Fintype.card I - e.val) a := by
  classical
  let _ := Fintype.ofFinite K
  let C := ReedSolomon.code x k
  constructor
  · rintro ⟨T,hT,S,hsize,hlt⟩
    let W := space C T S
    let J (a : T) := (jointSpace C (S a)).comap W.subtype
    have hne (a : T) : J a ≠ ⊤ := by
      intro ha
      have h := hlt a
      have he : space C T S ≤ jointSpace C (S a) := Submodule.comap_subtype_eq_top.mp ha
      rw [inf_eq_left.mpr he] at h
      exact lt_irrefl _ h
    have hcard : (univ : Finset T).card ≤ Nat.card K := by
      simpa only [card_univ, Fintype.card_coe, Nat.card_eq_fintype_card] using T.card_le_univ
    obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_card_le
      (univ : Finset T) J (fun a _ => hne a) hcard
    refine ⟨w.val.1, w.val.2, T, hT, ?_⟩
    intro a ha
    let g : T := ⟨a, ha⟩
    have hf : w.val.1 + a • w.val.2 ∈ restrictedCode C (S g) :=
      (Submodule.mem_iInf _).mp w.property g
    refine ⟨S g, hsize g, (fits_iff b _ _).mpr ?_, ?_⟩
    · simpa only [Pi.add_def, Pi.smul_def, smul_eq_mul, mul_comm a] using hf
    · intro hv
      have hv' := (fits_iff b _ _).mp hv
      have hu := (restrictedCode C (S g)).sub_mem hf
        ((restrictedCode C (S g)).smul_mem a hv')
      rw [add_sub_cancel_right] at hu
      exact hw g (mem_univ g) ⟨hu, hv'⟩
  · rintro ⟨u,v,T,hT,hbad⟩
    choose S hsize hf hn using fun a : T => hbad a.val a.property
    refine ⟨T,hT,S,hsize,?_⟩
    have hw : (u,v) ∈ space C T S := by
      apply (Submodule.mem_iInf _).mpr
      intro a
      change u + a.val • v ∈ restrictedCode C (S a)
      simpa only [Pi.add_def, Pi.smul_def, smul_eq_mul, mul_comm a.val] using
        (fits_iff b _ _).mp (hf a)
    intro a
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hj := inf_eq_left.mp he hw
    exact hn a ((fits_iff b _ _).mpr hj.2)

/-! ## Numerical consequences of the locator pencil

The geometric argument in `locator-pencil.md` supplies the hypothesis
`M ≤ pencilBound r j b`, where `b` is the generic rank and `j = m - b`.
The following comparisons use only Pascal's identity and central coefficients.
-/

/-- Number of degree-`r` tests on the locus parametrized by the kernel. -/
def pencilBound (r j b : ℕ) : ℕ :=
  (r + j - 1).choose r + b * (r + j - 1).choose (r - 1)

def pencilBudget : ℕ := 154095187621958656428822154526901524485

private theorem pencil_upper {r j b n c : ℕ} (hs : r + j ≤ n + 1) (hb : b ≤ c) :
    pencilBound r j b ≤ (c + 1) * n.choose (n / 2) := by
  have h (a : ℕ) : (r + j - 1).choose a ≤ n.choose (n / 2) :=
    (Nat.choose_le_choose a (by omega : r + j - 1 ≤ n)).trans (Nat.choose_le_middle a n)
  unfold pencilBound
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul hb (h _)) (h _)

/-- Raising the generic rank at fixed locator dimension cannot increase the price. -/
theorem pencil_shift {r : ℕ} (hr : 1 ≤ r) (j b t : ℕ) :
    pencilBound r j (b + t) ≤ pencilBound r (j + t) b := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [show j + t.succ = (j + 1) + t by omega]
    apply le_trans _ (ih (j + 1))
    have he : r + (j + 1) - 1 = (r + j - 1) + 1 := by omega
    have hp : ((r + j - 1) + 1).choose r =
        (r + j - 1).choose (r - 1) + (r + j - 1).choose r := by
      cases r with
      | zero => omega
      | succ r => exact Nat.choose_succ_succ _ r
    have h := Nat.mul_le_mul_left (b + t)
      (Nat.choose_le_choose (r - 1) (show r + j - 1 ≤ (r + j - 1) + 1 by omega))
    unfold pencilBound
    rw [he, hp, show b + t.succ = b + t + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega

private theorem central_prices :
    (16779504 + 1) * Nat.choose 106 53 < pencilBudget ∧
    (6291456 + 1) * Nat.choose 107 53 < pencilBudget ∧
    (2 + 1) * Nat.choose 129 (129 / 2) < pencilBudget := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 53 ≤ 106),
    Nat.choose_eq_factorial_div_factorial (by decide : 53 ≤ 107),
    Nat.choose_eq_factorial_div_factorial (by decide : 129 / 2 ≤ 129)]
  decide +kernel

/-- In order, the half, quarter, eighth and sixteenth rates at the BLS tests.
The two middle cases have the same numerical rank cap. -/
theorem pencil_bls_dimensions {M r j b : ℕ} (hm : pencilBudget < M)
    (hc : M ≤ pencilBound r j b) :
    (b ≤ 553650416 - 536870912 → 108 ≤ r + j) ∧
    (b ≤ 281018368 - 268435456 → 108 ≤ r + j) ∧
    (b ≤ 146800640 - 134217728 → 108 ≤ r + j) ∧
    (b ≤ 73400320 - 67108864 → 109 ≤ r + j) := by
  have h₁ (hb : b ≤ 16779504) : 108 ≤ r + j := by
    by_contra h
    have hcap := hc.trans (pencil_upper (by omega : r + j ≤ 106 + 1) hb)
    exact (not_lt_of_ge (hm.le.trans hcap)) central_prices.1
  refine ⟨h₁, fun hb => h₁ (by omega), fun hb => h₁ (by omega), ?_⟩
  intro hb
  by_contra h
  have hcap := hc.trans (pencil_upper (by omega : r + j ≤ 107 + 1) hb)
  exact (not_lt_of_ge (hm.le.trans hcap)) central_prices.2.1

/-- Under the pencil bound the first admissible sum forces generic rank one. -/
theorem pencil_bls_rank {M r m j b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b) (hj : m = j + b)
    (hm : pencilBudget < M) (hc : M ≤ pencilBound r j b) :
    131 ≤ r + m - 1 ∧ (r + m - 1 = 131 → b = 1) := by
  have h (a : ℕ) (ha : a ≤ b) (ha' : a ≤ 2) (hs : r + j + (b - a) ≤ 130) : False := by
    have hshift := pencil_shift hr j a (b - a)
    rw [Nat.add_sub_of_le ha] at hshift
    have hcap := (hc.trans hshift).trans
      (pencil_upper (by omega : r + (j + (b - a)) ≤ 129 + 1) ha')
    exact (not_lt_of_ge (hm.le.trans hcap)) central_prices.2.2
  constructor
  · by_contra hbad
    exact h 1 hb (by decide) (by omega)
  · intro he
    by_contra hbad
    exact h 2 (by omega) (by decide) (by omega)

#print axioms pencil_shift
#print axioms pencil_bls_dimensions
#print axioms pencil_bls_rank

#print axioms ProximityGap.LocatorAnnihilator.rank_iff
end ProximityGap.LocatorAnnihilator
