/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SectionLeading
import ArkLib.Research.ProximityGap.Frontier.ExtendedReduction

/-! # The eleven proper section charges

This step removes the limit and the numerical rounding from the
population comparison. Its lower bound on the Hilbert function is a
geometric hypothesis. No claim is made that it follows from properness.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.ExtendedGradeBudget
open SectionHilbert MvPolynomial

def depth : ℕ := 2^29 + 80

/-- An elementary comparison of cubic terms, allowing fixed shifts
in the interpolation depth and a quadratic loss in dimension. -/
theorem compareCubic {h : ℕ → ℕ} {P D k : ℕ}
    (upper : ∃ C, ∀ r : ℕ, 1728*h r ≤ D*r^3 + C*(r+1)^2)
    (lower : ∃ L E : ℕ, ∀ r : ℕ, P*r^3 ≤ 1728*h (k*r+L) + E*(r+1)^2) :
    P ≤ D*k^3 := by
  obtain ⟨C,hu⟩ := upper
  obtain ⟨L,E,hl⟩ := lower
  let B := D*(3*k^2*L+3*k*L^2+L^3)+C*(k+L+1)^2+4*E
  let r := B+1
  have hr : 1 ≤ r := Nat.succ_pos _
  have h1 : 1 ≤ r^2 := by nlinarith
  have h2 : r ≤ r^2 := by nlinarith
  have h3 := Nat.mul_le_mul_left (3*D*k*L^2) h2
  have h4 := Nat.mul_le_mul_left (D*L^3) h1
  have h5 := Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (show k*r+L+1 ≤ (k+L+1)*r by nlinarith) 2)
  have h6 := Nat.mul_le_mul_left E
    (Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 2)
  have key : P*r^3 ≤ D*k^3*r^3+B*r^2 := by
    unfold B
    linarith only [hl r,hu (k*r+L),h3,h4,h5,h6]
  by_contra! bad
  have hi := Nat.mul_le_mul_right (r^3) (show D*k^3+1 ≤ P from bad)
  have hr' : r = B+1 := rfl
  have he : r^3 = B*r^2+r^2 := by rw [pow_succ,hr']; ring
  linarith only [key,hi,he,h1]

def price (c : Cut) (w d : ℕ) : ℕ :=
  phi288 d (w+1) d w c.spec.v c.spec.W * depth^3

private theorem price_mono (c : Cut) {d D w : ℕ} (hd : d ≤ D) :
    price c w d ≤ price c w D := by
  unfold price phi288
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hd) _)))))

private def rowCheck (c : Cut) (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (_,w,lo,hi) := row
  decide (w+1 ≤ lo ∧
    (c.test.e = 0 → c.test.w ≤ w → c.test.d ≤ hi → price c w hi ≤ 108*c.test.sectionCap) ∧
    (price c c.test.w c.test.d ≤ 108*c.test.sectionCap))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem table : (tests.all fun c => LadderCeiling.rows.all (rowCheck c)) = true :=
  by decide +kernel

theorem sectionPrice {c : Cut} {q w d mu : ℕ} (hc : c ∈ tests)
    (hr : (q,w,d) ∈ LadderCeiling.cases) (ha : relevant c q w d mu) :
    w+1 ≤ d ∧ price c w d ≤ 108*c.test.sectionCap := by
  obtain ⟨⟨q',w',lo,hi⟩,hm,hs⟩ := List.mem_flatMap.mp hr
  change (q,w,d) ∈ (List.range (hi+1-lo)).map (fun i => (q',w',lo+i)) at hs
  obtain ⟨i,hi',eq⟩ := List.mem_map.mp hs
  change (q',w',lo+i) = (q,w,d) at eq
  have hq := (Prod.mk.inj eq).1
  have hwd := Prod.mk.inj (Prod.mk.inj eq).2
  have hw' := hwd.1
  have hd' := hwd.2
  subst q w d
  have ht : w'+1 ≤ lo ∧
      (c.test.e = 0 → c.test.w ≤ w' → c.test.d ≤ hi → price c w' hi ≤ 108*c.test.sectionCap) ∧
      price c c.test.w c.test.d ≤ 108*c.test.sectionCap :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table c hc) _ hm)
  refine ⟨by omega,?_⟩
  rcases ha.2 with ⟨he,hw,hd⟩ | ⟨hw,hd,_⟩
  · have h := List.mem_range.mp hi'
    exact (price_mono c (by omega)).trans (ht.2.1 he hw (by omega))
  · rw [hw,hd]
    exact ht.2.2

/-- Specialize the filtered dimension estimate at the depth used for
the regular threefold population. The remaining input allows any
fixed dimension loss of quadratic order and any fixed level shift. -/
theorem population {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {H G : MvPolynomial (Fin 5) K} (hH : Prime H) (proper : ¬ H ∣ G)
    (φ : MvPolynomial (Fin 5) K →ₐ[K] R) (hh : φ H = 0) (hg : φ G = 0)
    {c : Cut} {q w d mu pop : ℕ} (hc : c ∈ tests)
    (hr : (q,w,d) ∈ LadderCeiling.cases) (ha : relevant c q w d mu)
    (hd : deg H = d) (hw : weightedTotalDegree (fun j => j.val) H = w)
    (hu : deg G ≤ c.spec.v) (hz : weightedTotalDegree (fun j => j.val) G ≤ c.spec.W)
    (geo : ∃ L E : ℕ, ∀ r : ℕ,
      108*pop*r^3 ≤ 1728*hilbert φ d (w+1) (depth*r+L) + E*(r+1)^2) :
    pop ≤ c.test.sectionCap := by
  obtain ⟨hwd,priceBound⟩ := sectionPrice hc hr ha
  have up := leading hH proper φ hh hg hd hw hu hz (by omega) hwd
  have hp : 108*pop ≤ price c w d := compareCubic up geo
  omega

#print axioms sectionPrice
#print axioms population
end ProximityGap.ExtendedGradeBudget
