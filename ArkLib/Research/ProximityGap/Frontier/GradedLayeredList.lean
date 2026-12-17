/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedLayeredList
import ArkLib.Research.ProximityGap.Frontier.GradedPinnedList

/-! # Affine grades on interpolation supports with a decreasing index limit

A layer of total degree `t` may use a derivative index up to `W t`.
This is enough to bound the weighted degree of the interpolated equation
by any common upper bound on `u*t + b*W t`. No individual term needs
to attain both the largest permitted degree and the largest index.
-/
set_option autoImplicit false
namespace ProximityGap.GradedLayeredLists
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists
open PinnedLayeredLists (source layered_certificate)
open WeightedPinnedTaylor (jetWeight)

noncomputable section

theorem weight_eq {r : ℕ} (u b : ℕ) (e : JetVariable r →₀ ℕ) :
    Finsupp.weight (jetWeight u b) e =
      u * totalJetDegree e + b * fullDerivativeJetWeight e := by
  have hi : indexWeight (r + 1) = (jetDerivativeWeight : JetVariable r → ℕ) := by
    funext x
    cases x <;> rfl
  simp only [jetWeight, totalJetDegree, fullDerivativeJetWeight,
    Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hi]
  ring

structure OutputSound (p : CapProfile) (J u b B : ℕ) (W : ℕ → ℕ) : Prop where
  kA : p.k ≤ p.A
  An : p.A ≤ 2 ^ 30
  two : 2 ≤ p.k
  cp : 0 < p.c
  vp : 0 < p.v
  weight : Antitone W
  clip : StaircaseLists.check (fun _ => p.c) (fun _ => p.v) p.v p.c = true
  block : LayeredTriangularThree.fast p.m W p.v = p.r
  cols : source (p.k - 1) (p.m * p.A) p.v W (fun _ => p.c) = p.N
  surplus : 2 ^ 30 * p.r < p.N
  grade : ∀ t ≤ p.v, u * t + b * W t ≤ J
  admissible : GradedPinnedLists.Admissible 3 (2 ^ 30) p.A p.k J u b
  budget : GradedPinnedLists.charge 2 (2 ^ 30) p.A p.k p.c p.v J u b ≤ (B : ℚ)

/-- Over characteristic zero or above the recursive guard, on every injective domain of
size `2^30`, every Reed–Solomon list at the closed profile radius has at most `B` members. -/
theorem OutputSound.scalar {p : CapProfile} {J u b B : ℕ} {W : ℕ → ℕ}
    (h : OutputSound p J u b B W)
    {F : Type} [Field F]
    (ch : ringChar F = 0 ∨
      max (p.k - 1) (RecursiveResultantLists.height 3 p.c p.v) < ringChar F)
    (dom : Fin (2 ^ 30) ↪ F) :
    Code.Lambda (code dom p.k : Set (Fin (2 ^ 30) → F)) (1 - (p.A : ℝ) / 2 ^ 30) ≤ (B : ℕ∞) := by
  classical
  let g : ℝ := ((p.A - p.k : ℕ) : ℝ) / 2 ^ 30
  have hD : 0 < p.k - 1 := by have := h.two; omega
  have sz : 2 ^ 30 * LayeredTriangularThree.fast p.m W p.v <
      source (p.k - 1) (p.m * p.A) p.v W (fun _ => p.c) := by
    rw [h.block,h.cols]
    exact h.surplus
  have threshold : capacityAgreementThreshold g (2 ^ 30) p.k = p.A := by
    have he : g * ((2 ^ 30 : ℕ) : ℝ) = ((p.A - p.k : ℕ) : ℝ) := by dsimp [g]; ring
    rw [capacityAgreementThreshold, he, Nat.ceil_natCast, Nat.add_sub_of_le h.kA]
  have rad : capacityRadius g (2 ^ 30) p.k = 1 - (p.A : ℝ) / 2 ^ 30 := by
    dsimp [capacityRadius, g]
    rw [Nat.cast_sub h.kA]
    ring
  rw [←rad, ←Nat.ceil_natCast (R := ℝ) B]
  apply lambda_le_ceil_of_closePolynomialSet_bound (show 0 ≤ g by dsimp [g]; positivity)
    (by positivity)
  intro f
  rw [threshold]
  obtain ⟨_, cert, htop, _, hcols⟩ :=
    layered_certificate (k := p.k) (A := p.A) (m := p.m) hD
      (show p.k ≤ p.k - 1 + 1 by omega) dom f h.weight h.clip sz
  have hgrade : ∀ e ∈ cert.Q.support, Finsupp.weight (jetWeight u b) e ≤ J := by
    intro e he
    obtain ⟨ht, hi⟩ := hcols e he
    rw [weight_eq]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left b hi) _).trans (h.grade _ ht)
  obtain ⟨list, hlist, hcard⟩ := GradedPinnedLists.close_list_le dom f cert
    htop hgrade h.admissible h.cp (by have := h.two; omega) h.kA h.An h.vp ch
  have hq : (list.card : ℚ) ≤ B := hcard.trans h.budget
  have hn : list.card ≤ B := by exact_mod_cast hq
  rw [← hlist]
  refine ⟨list.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact_mod_cast hn

/-- Over prime fields above the guard, the same bound holds simultaneously for every
center and every interleaving width. -/
theorem OutputSound.all_width {p : CapProfile} {J u b B : ℕ} {W : ℕ → ℕ}
    (h : OutputSound p J u b B W)
    {q : ℕ}
    [Fact q.Prime] (hq : RecursiveResultantLists.height 3 p.c p.v < q)
    (dom : Fin (2 ^ 30) ↪ ZMod q) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom p.k : Set (Fin (2 ^ 30) → ZMod q))) (1 - (p.A : ℝ) / 2 ^ 30) ≤ (B : ℕ∞) := by
  let φ := algebraMap (ZMod q) (RatFunc (ZMod q))
  have hn : 2 ^ 30 ≤ q := by simpa using Fintype.card_le_of_injective dom dom.injective
  have ch : ringChar (RatFunc (ZMod q)) = q := ringChar.eq _ q
  have hk : p.k - 1 < q :=
    (Nat.sub_lt (by have := h.two; omega) one_pos).trans_le ((h.kA.trans h.An).trans hn)
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr ((max_lt hk hq).trans_eq ch.symm)) (dom.trans ⟨φ, φ.injective⟩))


#print axioms OutputSound.scalar
#print axioms OutputSound.all_width
end
end ProximityGap.GradedLayeredLists
