/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineCofactorSelection
import ArkLib.Research.ProximityGap.Frontier.TwoSurfaceFactorAccounting

/-! # A shared error-priced loss for large component families

One large family controls every divisor not containing its factor. If that
factor itself has nonnegative error-priced loss, extraction of all repeated
copies proves nonnegativity for every divisor. The positive losses of distinct
large factors therefore share the positive loss of the parent, rather than
each receiving a fresh copy. No square-free or characteristic assumption is used.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineSharedLoss
open Polynomial Finset SecondPrimeCoordinateWeight ReceivedLineHeightDiscount
open ReceivedLineCofactorSelection WeightedSylvesterDegree TwoSurfaceFactorAccounting
variable {K F I : Type} [Field K] [Field F] [Fintype I]

/-- Signed error-priced loss. Taking positive parts is delayed until allocation. -/
def loss (d e : ℕ) (P : K[X][X][X]) (dom : I ↪ K) (u v : I → K) : ℤ :=
  (weight d P : ℤ) + e * P.natDegree - ∑ x, (receivedOrder P (dom x) (u x) (v x) : ℤ)

lemma loss_mul (d e : ℕ) (P H : K[X][X][X]) (hP : P ≠ 0) (hH : H ≠ 0)
    (dom : I ↪ K) (u v : I → K) :
    loss d e (P * H) dom u v = loss d e P dom u v + loss d e H dom u v := by
  simp only [loss, weight_mul d P H hP hH, natDegree_mul hP hH,
    receivedOrder_mul P H hP hH, Nat.cast_add, Finset.sum_add_distrib]
  ring

lemma loss_pow (d e a : ℕ) (P : K[X][X][X]) (hP : P ≠ 0)
    (dom : I ↪ K) (u v : I → K) :
    loss d e (P ^ a) dom u v = a * loss d e P dom u v := by
  simp only [loss, weight_pow P hP a d, natDegree_pow, receivedOrder_pow P hP a,
    Nat.cast_mul, ← Finset.mul_sum]
  ring

lemma loss_one (d e : ℕ) (dom : I ↪ K) (u v : I → K) :
    loss d e (1 : K[X][X][X]) dom u v = 0 := by
  simpa only [pow_zero, Nat.cast_zero, zero_mul] using
    loss_pow d e 0 (1 : K[X][X][X]) one_ne_zero dom u v

lemma loss_prod (d e : ℕ) (S : Finset K[X][X][X]) (hS : ∀ f ∈ S, f ≠ 0)
    (dom : I ↪ K) (u v : I → K) :
    loss d e (∏ f ∈ S, f) dom u v = ∑ f ∈ S, loss d e f dom u v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [loss_one]
  | @insert f S hf ih =>
    have hSne : (∏ g ∈ S, g) ≠ 0 := (Finset.prod_ne_zero_iff (f := fun g : K[X][X][X] => g)).mpr
      (fun g hg => hS g (Finset.mem_insert_of_mem hg))
    rw [Finset.prod_insert hf, loss_mul d e f _ (hS f (Finset.mem_insert_self _ _)) hSne,
      ih (fun g hg => hS g (Finset.mem_insert_of_mem hg)), Finset.sum_insert hf]

/-- A single nonnegative component makes every divisor's error-priced loss
nonnegative. Repeated copies are removed before choosing the avoiding section. -/
theorem divisor_nonnegative [DecidableEq K]
    (φ : F →+* K) (Q f H : K[X][X][X]) (hQ : Q ≠ 0) (hi : Irreducible f)
    (hb : 0 < f.natDegree) (hH : H ∣ Q) {m s : ℕ}
    (hf : TotalDegreeLe f m) (hQt : TotalDegreeLe Q s)
    (G : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + Q.natDegree * m < G.card)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ)
    (hq : ∀ z ∈ G, (q z).natDegree ≤ d)
    (herr : ∀ z ∈ G, (Finset.univ.filter fun x =>
      (q z).eval (dom x) ≠ u x + φ z * v x).card ≤ e)
    (hpos : 0 ≤ loss d e f dom u v) : 0 ≤ loss d e H dom u v := by
  have hHne : H ≠ 0 := ne_zero_of_dvd_ne_zero hQ hH
  obtain ⟨a, J, hnd, hfac⟩ := WfDvdMonoid.max_power_factor (a₀ := H) (x := f) hHne hi
  have hJ : J ≠ 0 := right_ne_zero_of_mul (hfac ▸ hHne)
  have hJdiv : J ∣ Q := (hfac ▸ dvd_mul_left J (f ^ a)).trans hH
  have hJt := totalDegreeLe_of_dvd Q J hQ hJdiv hQt
  have hJd := natDegree_le_of_dvd hJdiv hQ
  obtain ⟨z, hz, he⟩ := exists_avoiding φ f J hi hb hnd hf hJt G q hroot
    ((Nat.sub_le _ _).trans_lt ((Nat.add_le_add_left
      (Nat.mul_le_mul_right m hJd) _).trans_lt hlarge))
  have horder := cofactor_order J (φ z) (q z) he dom u v d e (hq z hz) (herr z hz)
  have hJpos : 0 ≤ loss d e J dom u v := by
    unfold loss
    apply sub_nonneg.mpr
    exact_mod_cast horder
  rw [hfac, loss_mul d e _ J (pow_ne_zero _ hi.ne_zero) hJ, loss_pow d e a f hi.ne_zero]
  exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) hpos) hJpos

/-- The positive parts of all large-factor losses share one parent budget.
The statement includes repeated primary factors and arbitrary content. -/
theorem shared_positive_loss [DecidableEq K]
    (φ : F →+* K) (Q : K[X][X][X]) (hQ : Q ≠ 0) (S : Finset K[X][X][X])
    (hi : ∀ f ∈ S, Irreducible f) (hb : ∀ f ∈ S, 0 < f.natDegree)
    (hd : ∀ f ∈ S, f ∣ Q)
    (hn : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ¬ Associated f g)
    (m s : ℕ) (ht : ∀ f ∈ S, TotalDegreeLe f m) (hQt : TotalDegreeLe Q s)
    (G : K[X][X][X] → Finset F) (q : F → K[X])
    (hroot : ∀ f ∈ S, ∀ z ∈ G f, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : ∀ f ∈ S, f.natDegree * s + Q.natDegree * m < (G f).card)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ)
    (hq : ∀ f ∈ S, ∀ z ∈ G f, (q z).natDegree ≤ d)
    (herr : ∀ f ∈ S, ∀ z ∈ G f, (Finset.univ.filter fun x =>
      (q z).eval (dom x) ≠ u x + φ z * v x).card ≤ e) :
    (∑ f ∈ S, max 0 (loss d e f dom u v)) ≤ max 0 (loss d e Q dom u v) := by
  classical
  by_cases h : ∃ f ∈ S, 0 ≤ loss d e f dom u v
  · obtain ⟨f, hf, hpos⟩ := h
    have hall : ∀ H, H ∣ Q → 0 ≤ loss d e H dom u v := fun H hH =>
      divisor_nonnegative φ Q f H hQ (hi f hf) (hb f hf) hH (ht f hf) hQt
        (G f) q (hroot f hf) (hlarge f hf) dom u v d e (hq f hf) (herr f hf) hpos
    have hS : ∀ g ∈ S, g ≠ 0 := fun g hg => (hi g hg).ne_zero
    have hprod : (∏ g ∈ S, g) ≠ 0 := (Finset.prod_ne_zero_iff (f := fun g : K[X][X][X] => g)).mpr hS
    obtain ⟨H, hfac⟩ := prod_nonassociated_dvd S hi hd hn
    have hH : H ≠ 0 := right_ne_zero_of_mul (hfac ▸ hQ)
    have hHdiv : H ∣ Q := hfac ▸ dvd_mul_left H (∏ g ∈ S, g)
    have he := loss_mul d e (∏ g ∈ S, g) H hprod hH dom u v
    rw [← hfac, loss_prod d e S hS] at he
    have hsum : ∑ g ∈ S, max 0 (loss d e g dom u v) = ∑ g ∈ S, loss d e g dom u v :=
      Finset.sum_congr rfl (fun g hg => max_eq_right (hall g (hd g hg)))
    rw [hsum, max_eq_right (hall Q dvd_rfl)]
    have := hall H hHdiv
    omega
  · have hs : ∑ f ∈ S, max 0 (loss d e f dom u v) = 0 := by
      apply Finset.sum_eq_zero
      intro f hf
      apply max_eq_left
      by_contra hn
      exact h ⟨f, hf, by omega⟩
    rw [hs]
    exact le_max_left _ _

/-- A negative signed parent loss permits at most one large component.
This controls the negative-defect sectors without assuming a square-free parent. -/
theorem negative_parent_card_le_one [DecidableEq K]
    (φ : F →+* K) (Q : K[X][X][X]) (hQ : Q ≠ 0) (S : Finset K[X][X][X])
    (hi : ∀ f ∈ S, Irreducible f) (hb : ∀ f ∈ S, 0 < f.natDegree)
    (hd : ∀ f ∈ S, f ∣ Q)
    (hn : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ¬ Associated f g)
    (m s : ℕ) (ht : ∀ f ∈ S, TotalDegreeLe f m) (hQt : TotalDegreeLe Q s)
    (G : K[X][X][X] → Finset F) (q : F → K[X])
    (hroot : ∀ f ∈ S, ∀ z ∈ G f, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : ∀ f ∈ S, f.natDegree * s + Q.natDegree * m < (G f).card)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ)
    (hq : ∀ f ∈ S, ∀ z ∈ G f, (q z).natDegree ≤ d)
    (herr : ∀ f ∈ S, ∀ z ∈ G f, (Finset.univ.filter fun x =>
      (q z).eval (dom x) ≠ u x + φ z * v x).card ≤ e) (hneg : loss d e Q dom u v < 0) :
          S.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro f hf g hg
  by_contra hfg
  have hnd : ¬ f ∣ g := fun hh => hn f hf g hg hfg ((hi f hf).associated_of_dvd (hi g hg) hh)
  have hgt := totalDegreeLe_of_dvd Q g hQ (hd g hg) hQt
  have hgd := natDegree_le_of_dvd (hd g hg) hQ
  obtain ⟨z, hz, he⟩ := exists_avoiding φ f g (hi f hf) (hb f hf) hnd (ht f hf) hgt
    (G f) q (hroot f hf)
    ((Nat.sub_le _ _).trans_lt ((Nat.add_le_add_left
      (Nat.mul_le_mul_right m hgd) _).trans_lt (hlarge f hf)))
  have horder := cofactor_order g (φ z) (q z) he dom u v d e (hq f hf z hz) (herr f hf z hz)
  have hpos : 0 ≤ loss d e g dom u v := by
    unfold loss
    apply sub_nonneg.mpr
    exact_mod_cast horder
  have hQpos := divisor_nonnegative φ Q g Q hQ (hi g hg) (hb g hg) dvd_rfl (ht g hg) hQt
    (G g) q (hroot g hg) (hlarge g hg) dom u v d e (hq g hg) (herr g hg) hpos
  omega

#print axioms divisor_nonnegative
#print axioms shared_positive_loss
#print axioms negative_parent_card_le_one
end ArkLib.ProximityGap.Frontier.ReceivedLineSharedLoss
