import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Universal Saturated Planar Quartet of Degree 3 on `μ_32` (`E32`, profile `(2,2,2)`)

Discovered in the Track B1a `μ_128, D = 12, (8,8,8)` census (appearing as an `X^4` pullback).
This file exhibits an explicit degree-`3` polynomial quartet `W₀, W₁, W₂, W₃ : F[X] × F[X]`
with integer coefficients in `ℤ[ζ_16]` (`ζ = w^2`, `w^16 = -1`) over **every** field `F`
with `(2 : F) ≠ 0` containing a primitive 32nd root of unity `w` (in particular `ℂ`, `ℚ(ζ_32)`,
and every prime field `F_p` with `p ≡ 1 (mod 32)`, including `F_{P_1}` and `F_{P_2}`):

- `S₀₁ = {w^10, w^18}`, `S₀₂ = {w^1, w^17}`, `S₀₃ = {w^0, w^8}`,
  `S₁₂ = {w^9, w^25}`, `S₁₃ = {w^16, w^24}`, `S₂₃ = {w^4, w^20}` (profile `(2,2,2)`);
- Every pair `Wᵢ(w^m) = Wⱼ(w^m)` holds **if and only if** `m ∈ Sᵢⱼ`
  (exact meeting excess `12 = 4·3`, 12 double sites and 20 single sites — 100% saturated);
- All four triangle determinants have exact degree `6` (leading coefficients are `2`-power units
  in `ℤ[ζ_16]`, so zero bad odd primes exist anywhere!) and vanish at **exactly** the 6 points
  of their triangle's three classes;
- Distinct from the generic `D = 1` pullback (since `D = 3` is odd) and from the `μ_16` cubic
  quartet (`sixteen-rich-quartets.md`), whose `(2,2,2)` orbit has exponent diffs `[2,8,2,8,2,8]`
  (`1/8`- and `1/2`-turns) rather than `[8,16,8,16,8,16]` (`1/4`- and `1/2`-turns); its double
  sites include odd exponents `1, 9, 17, 25` mod 32, so it does not factor through `X^2`.

This refutes the classification wording in `p2-mca-eighth-window.md` §3 (*"the pullbacks of the
generic `D=1` quartet and of the `μ_16` cubic quartet"*), while preserving the weaker degree
spectrum `D ∈ {2^a, 3·2^a}`.
-/

namespace ProximityGap.Mu32SaturatedQuartet

open Polynomial

section Defs

variable {F : Type*} [CommRing F] (w : F)

/-- `ζ = w^2`, a primitive 16th root of unity when `w^16 = -1`. -/
noncomputable def z : F := w ^ 2

/-- First coordinate polynomials `f₀, f₁, f₂, f₃` (integral in `ℤ[w^2]`, degree `≤ 3`). -/
noncomputable def fPoly : Fin 4 → F[X]
  | 0 => 0
  | 1 => C (-2 * z w ^ 2 - 2 * z w ^ 6) + C (-4 * z w ^ 5) * X + C (2 - 2 * z w ^ 4) * X ^ 2
  | 2 => C (-z w - z w ^ 2 + z w ^ 5 - z w ^ 6) + C (-2 * z w ^ 5) * X +
      C (1 + z w - z w ^ 4 + z w ^ 5) * X ^ 2 + C (2 * z w ^ 4) * X ^ 3
  | 3 => C (-z w - z w ^ 2 + z w ^ 5 - z w ^ 6) + C (-1 + z w ^ 2 - 2 * z w ^ 5) * X +
      C (1 + z w - z w ^ 4 + z w ^ 5) * X ^ 2 + C (z w ^ 4 + z w ^ 6) * X ^ 3

/-- Second coordinate polynomials `g₀, g₁, g₂, g₃` (integral in `ℤ[w^2]`, degree `≤ 3`). -/
noncomputable def gPoly : Fin 4 → F[X]
  | 0 => 0
  | 1 => C (-2 - 2 * z w ^ 3 - 2 * z w ^ 5 + 2 * z w ^ 6) +
      C (-2 * z w - 2 * z w ^ 3 + 2 * z w ^ 5 + 2 * z w ^ 7) * X +
      C (-2 - 2 * z w ^ 2 + 2 * z w ^ 5 + 2 * z w ^ 7) * X ^ 2 +
      C (-2 - 2 * z w ^ 2 + 2 * z w ^ 4 + 2 * z w ^ 6) * X ^ 3
  | 2 => C (z w - z w ^ 5) + C (-1 + z w ^ 4) * X ^ 2
  | 3 => C (-1 + z w - z w ^ 4 - z w ^ 5) + C (1 + z w ^ 5) * X + C (-z w + z w ^ 4) * X ^ 3

/-- The three-head triangle determinant `Δ_{ijk}` of `(fPoly w, gPoly w)`. -/
noncomputable def triDet (i j k : Fin 4) : F[X] :=
  (fPoly w j - fPoly w i) * (gPoly w k - gPoly w i) -
  (gPoly w j - gPoly w i) * (fPoly w k - fPoly w i)

/-- The six two-point coincidence classes on `ZMod 32` (profile `(2,2,2)`). -/
def edgeSet : Fin 4 → Fin 4 → Finset (ZMod 32)
  | 0, 1 | 1, 0 => {10, 18}
  | 0, 2 | 2, 0 => {1, 17}
  | 0, 3 | 3, 0 => {0, 8}
  | 1, 2 | 2, 1 => {9, 25}
  | 1, 3 | 3, 1 => {16, 24}
  | 2, 3 | 3, 2 => {4, 20}
  | _, _ => ∅

/-- The six-point zero set of each triangle determinant on `ZMod 32`. -/
def triZeros (i j k : Fin 4) : Finset (ZMod 32) :=
  edgeSet i j ∪ edgeSet i k ∪ edgeSet j k

end Defs

section Proofs

variable {F : Type*} [Field F]

private lemma z_pow_eight {w : F} (hw : w ^ 16 = -1) : z w ^ 8 = -1 := by
  simp only [z]
  have : (w ^ 2) ^ 8 = w ^ 16 := by ring
  rw [this, hw]

private lemma coeff_mul_three_three {p q : F[X]} (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3) :
    (p * q).coeff 6 = p.coeff 3 * q.coeff 3 := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (3, 3)]
  · intro x hx hne
    have hs : x.1 + x.2 = 6 := Finset.mem_antidiagonal.mp hx
    have hcases : 3 < x.1 ∨ 3 < x.2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext (by omega) (by omega))
    rcases hcases with h1 | h2
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))

lemma fPoly_natDegree_le (w : F) (i : Fin 4) : (fPoly w i).natDegree ≤ 3 := by
  fin_cases i <;> simp only [fPoly] <;> compute_degree!

lemma gPoly_natDegree_le (w : F) (i : Fin 4) : (gPoly w i).natDegree ≤ 3 := by
  fin_cases i <;> simp only [gPoly] <;> compute_degree!

lemma triDet_natDegree_le (w : F) (i j k : Fin 4) : (triDet w i j k).natDegree ≤ 6 := by
  unfold triDet
  have hi := fPoly_natDegree_le w i; have hj := fPoly_natDegree_le w j
  have hk := fPoly_natDegree_le w k
  have gi := gPoly_natDegree_le w i; have gj := gPoly_natDegree_le w j
  have gk := gPoly_natDegree_le w k
  have h1 : (fPoly w j - fPoly w i).natDegree ≤ 3 := le_trans (natDegree_sub_le _ _) (by omega)
  have h2 : (gPoly w k - gPoly w i).natDegree ≤ 3 := le_trans (natDegree_sub_le _ _) (by omega)
  have h3 : (gPoly w j - gPoly w i).natDegree ≤ 3 := le_trans (natDegree_sub_le _ _) (by omega)
  have h4 : (fPoly w k - fPoly w i).natDegree ≤ 3 := le_trans (natDegree_sub_le _ _) (by omega)
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · exact le_trans natDegree_mul_le (by omega)
  · exact le_trans natDegree_mul_le (by omega)

/-- The `X^6` coefficient of each of the four triangle determinants is a `2`-power unit
times a cyclotomic unit in `ℤ[w^2]`, hence nonzero whenever `w^16 = -1` and `char F ≠ 2`. -/
theorem triDet_coeff_six_ne_zero {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    (triDet w 0 1 2).coeff 6 ≠ 0 ∧
    (triDet w 0 1 3).coeff 6 ≠ 0 ∧
    (triDet w 0 2 3).coeff 6 ≠ 0 ∧
    (triDet w 1 2 3).coeff 6 ≠ 0 := by
  have hz8 : z w ^ 8 = -1 := z_pow_eight hw
  have hcx : ∀ c : F, (C c * X).coeff 3 = 0 := by intro c; simp
  have hf1 : (fPoly w 1).coeff 3 = 0 := by
    simp only [fPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, hcx]; norm_num
  have hf2 : (fPoly w 2).coeff 3 = 2 * z w ^ 4 := by
    simp only [fPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, hcx]; norm_num
  have hf3 : (fPoly w 3).coeff 3 = z w ^ 4 + z w ^ 6 := by
    simp only [fPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, hcx]; norm_num
  have hg1 : (gPoly w 1).coeff 3 = -2 - 2 * z w ^ 2 + 2 * z w ^ 4 + 2 * z w ^ 6 := by
    simp only [gPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, hcx]; norm_num
  have hg2 : (gPoly w 2).coeff 3 = 0 := by
    simp only [gPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num
  have hg3 : (gPoly w 3).coeff 3 = -z w + z w ^ 4 := by
    simp only [gPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, hcx]; norm_num
  have hc012 : (triDet w 0 1 2).coeff 6 = 4 * (1 + z w ^ 2 + z w ^ 4 + z w ^ 6) := by
    have hd : triDet w 0 1 2 = fPoly w 1 * gPoly w 2 - gPoly w 1 * fPoly w 2 := by
      simp [triDet, fPoly, gPoly]
    rw [hd, coeff_sub,
        coeff_mul_three_three (fPoly_natDegree_le w 1) (gPoly_natDegree_le w 2),
        coeff_mul_three_three (gPoly_natDegree_le w 1) (fPoly_natDegree_le w 2),
        hf1, hf2, hg1, hg2]
    linear_combination -4 * (1 + z w ^ 2) * hz8
  have hc013 : (triDet w 0 1 3).coeff 6 = 4 * (z w ^ 2 + z w ^ 4 + z w ^ 6) := by
    have hd : triDet w 0 1 3 = fPoly w 1 * gPoly w 3 - gPoly w 1 * fPoly w 3 := by
      simp [triDet, fPoly, gPoly]
    rw [hd, coeff_sub,
        coeff_mul_three_three (fPoly_natDegree_le w 1) (gPoly_natDegree_le w 3),
        coeff_mul_three_three (gPoly_natDegree_le w 1) (fPoly_natDegree_le w 3),
        hf1, hf3, hg1, hg3]
    linear_combination -2 * (z w ^ 4 + 2 * z w ^ 2) * hz8
  have hc023 : (triDet w 0 2 3).coeff 6 = -2 * (1 + z w ^ 5) := by
    have hd : triDet w 0 2 3 = fPoly w 2 * gPoly w 3 - gPoly w 2 * fPoly w 3 := by
      simp [triDet, fPoly, gPoly]
    rw [hd, coeff_sub,
        coeff_mul_three_three (fPoly_natDegree_le w 2) (gPoly_natDegree_le w 3),
        coeff_mul_three_three (gPoly_natDegree_le w 2) (fPoly_natDegree_le w 3),
        hf2, hf3, hg2, hg3]
    linear_combination 2 * hz8
  have hc123 : (triDet w 1 2 3).coeff 6 = 2 * (1 - z w ^ 5) := by
    have hfour : triDet w 1 2 3 = triDet w 0 2 3 - triDet w 0 1 3 + triDet w 0 1 2 := by
      unfold triDet; ring
    rw [hfour, coeff_add, coeff_sub, hc023, hc013, hc012]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc012]; intro heq
    have : (8 : F) = 0 := by
      linear_combination (1 - z w ^ 2) * heq + 4 * hz8
    exact (pow_ne_zero 3 h2) (by norm_num; exact this)
  · rw [hc013]; intro heq
    have : (8 : F) = 0 := by
      linear_combination (1 - z w ^ 2) * (1 - z w ^ 2) * (1 + z w ^ 4) * heq +
        4 * (1 - z w ^ 2) * (1 + z w ^ 4) * hz8 + 4 * hz8
    exact (pow_ne_zero 3 h2) (by norm_num; exact this)
  · rw [hc023]; intro heq
    have : (4 : F) = 0 := by
      linear_combination -(1 - z w ^ 5) * (1 - z w ^ 2) * (1 + z w ^ 4) * heq +
        2 * (1 - z w ^ 2) * (1 + z w ^ 4) * z w ^ 2 * hz8 + 2 * hz8
    exact (pow_ne_zero 2 h2) (by norm_num; exact this)
  · rw [hc123]; intro heq
    have : (4 : F) = 0 := by
      linear_combination (1 + z w ^ 5) * (1 - z w ^ 2) * (1 + z w ^ 4) * heq +
        2 * (1 - z w ^ 2) * (1 + z w ^ 4) * z w ^ 2 * hz8 + 2 * hz8
    exact (pow_ne_zero 2 h2) (by norm_num; exact this)

private def wred (w : F) (k : ℕ) : F :=
  (if (k / 16) % 2 = 0 then (1 : F) else -1) * w ^ (k % 16)

private lemma pow_eq_wred {w : F} (hw : w ^ 16 = -1) (k : ℕ) : w ^ k = wred w k := by
  unfold wred
  have hdiv : k = 16 * (k / 16) + k % 16 := (Nat.div_add_mod k 16).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, hw]
  rcases Nat.mod_two_eq_zero_or_one (k / 16) with h | h
  · rw [h, ite_eq_left rfl, one_mul]
    rw [show k / 16 = 2 * (k / 16 / 2) by omega, pow_mul]; norm_num
  · rw [h, ite_eq_right (by decide : 1 ≠ 0)]
    rw [show k / 16 = 2 * (k / 16 / 2) + 1 by omega, pow_add, pow_mul]; norm_num

/-- All six pairwise coincidence equalities on `μ_32` hold identically whenever `w^16 = -1`. -/
theorem pair_eq_on_edges {w : F} (hw : w ^ 16 = -1) :
    ∀ (i j : Fin 4), i < j → ∀ a ∈ edgeSet i j,
      (fPoly w i).eval (w ^ a.val) = (fPoly w j).eval (w ^ a.val) ∧
      (gPoly w i).eval (w ^ a.val) = (gPoly w j).eval (w ^ a.val) := by
  intro i j hij a ha
  have hred := pow_eq_wred hw
  have hv0 : (0 : ZMod 32).val = 0 := by decide
  have hv1 : (1 : ZMod 32).val = 1 := by decide
  have hv4 : (4 : ZMod 32).val = 4 := by decide
  have hv8 : (8 : ZMod 32).val = 8 := by decide
  have hv9 : (9 : ZMod 32).val = 9 := by decide
  have hv10 : (10 : ZMod 32).val = 10 := by decide
  have hv16 : (16 : ZMod 32).val = 16 := by decide
  have hv17 : (17 : ZMod 32).val = 17 := by decide
  have hv18 : (18 : ZMod 32).val = 18 := by decide
  have hv20 : (20 : ZMod 32).val = 20 := by decide
  have hv24 : (24 : ZMod 32).val = 24 := by decide
  have hv25 : (25 : ZMod 32).val = 25 := by decide
  have close_pt : ∀ (p q : F[X]) (m : ℕ),
      p.eval (w ^ m) - q.eval (w ^ m) = 0 → p.eval (w ^ m) = q.eval (w ^ m) :=
    fun _ _ _ h => sub_eq_zero.mp h
  have hval_cases :
      (i = 0 ∧ j = 1 ∧ (a.val = 10 ∨ a.val = 18)) ∨
      (i = 0 ∧ j = 2 ∧ (a.val = 1 ∨ a.val = 17)) ∨
      (i = 0 ∧ j = 3 ∧ (a.val = 0 ∨ a.val = 8)) ∨
      (i = 1 ∧ j = 2 ∧ (a.val = 9 ∨ a.val = 25)) ∨
      (i = 1 ∧ j = 3 ∧ (a.val = 16 ∨ a.val = 24)) ∨
      (i = 2 ∧ j = 3 ∧ (a.val = 4 ∨ a.val = 20)) := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
    all_goals
      simp only [edgeSet] at ha
      cases ha with
      | head =>
        first | exact Or.inl ⟨rfl, rfl, Or.inl hv10⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl hv1⟩)
              | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl hv0⟩))
              | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl hv9⟩)))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl hv16⟩))))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl hv4⟩))))
      | tail _ ha2 =>
        cases ha2 with
        | head =>
          first | exact Or.inl ⟨rfl, rfl, Or.inr hv18⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr hv17⟩)
                | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr hv8⟩))
                | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr hv25⟩)))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr hv24⟩))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr hv20⟩))))
        | tail _ ha3 => exact nomatch ha3
  rcases hval_cases with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
      ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;>
    rcases h with ha_v | ha_v <;> rw [ha_v] <;>
    constructor <;> apply close_pt <;>
    simp only [fPoly, gPoly, z, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] <;>
    ring_nf <;>
    (try (simp only [hred]; simp only [wred]; norm_num; try ring))

/-- Injectivity of `a ↦ w^a.val` on `ZMod 32` when `w^16 = -1` and `char F ≠ 2`. -/
lemma pow_zmod32_injective {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    Function.Injective (fun a : ZMod 32 => w ^ a.val) := by
  have h32 : w ^ 32 = 1 := by rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, hw]; norm_num
  have hord : orderOf w = 32 := by
    have hdvd : orderOf w ∣ 32 := orderOf_dvd_of_pow_eq_one h32
    have hndvd : ¬ orderOf w ∣ 16 := by
      intro h
      have h16 : w ^ 16 = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [hw] at h16
      exact h2 (by linear_combination -h16)
    have hpow2 : ∃ j ≤ 5, orderOf w = 2 ^ j :=
      (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (show orderOf w ∣ 2 ^ 5 from hdvd)
    obtain ⟨j, hj, hoj⟩ := hpow2
    interval_cases j
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact hoj
  have hstep : ∀ x y : ZMod 32, w ^ x.val = w ^ y.val → x.val < y.val → False := by
    intro x y hxy hlt
    have hy := y.val_lt
    have hwx_ne : w ^ x.val ≠ 0 := pow_ne_zero _ (by intro h0; simp [h0] at hw)
    have hpow : w ^ (y.val - x.val) = 1 := by
      have : w ^ x.val * w ^ (y.val - x.val) = w ^ x.val * 1 := by
        rw [← pow_add, show x.val + (y.val - x.val) = y.val by omega, mul_one, hxy]
      exact mul_left_cancel₀ hwx_ne this
    have hdvd32 : orderOf w ∣ y.val - x.val := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd32
    have hle32 : 32 ≤ y.val - x.val := Nat.le_of_dvd (by omega) hdvd32
    omega
  intro a b hab
  dsimp only at hab
  by_contra hne
  have hval_ne : a.val ≠ b.val := fun h => hne (ZMod.val_injective 32 h)
  rcases lt_or_gt_of_ne hval_ne with h | h
  · exact hstep a b hab h
  · exact hstep b a hab.symm h

open scoped Classical in
/-- **Universal Saturated Planar Quartet on `μ_32`:**
Over every field `F` of characteristic `≠ 2` containing a primitive 32nd root of unity `w`,
the four degree-`≤ 3` pairs `(fPoly w i, gPoly w i)` satisfy:
1. All four triangle determinants are nonzero (no collinear triple);
2. Pairwise equality on `μ_32` holds **if and only if** `a ∈ edgeSet i j`
   (12 double sites, 20 single sites, exact meeting excess `12 = 4 · 3`). -/
theorem e32_universal_saturated_quartet {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    (∀ i j k : Fin 4, i < j → j < k → triDet w i j k ≠ 0) ∧
    (∀ i j : Fin 4, i < j → ∀ a : ZMod 32,
      ((fPoly w i).eval (w ^ a.val) = (fPoly w j).eval (w ^ a.val) ∧
       (gPoly w i).eval (w ^ a.val) = (gPoly w j).eval (w ^ a.val)) ↔ a ∈ edgeSet i j) := by
  have hc := triDet_coeff_six_ne_zero hw h2
  have hne : ∀ i j k : Fin 4, i < j → j < k → triDet w i j k ≠ 0 := by
    intro i j k hij hjk heq
    have h0 : (triDet w i j k).coeff 6 = 0 := by rw [heq, coeff_zero]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.lt_def] at hij hjk <;> try omega
    · exact hc.1 h0
    · exact hc.2.1 h0
    · exact hc.2.2.1 h0
    · exact hc.2.2.2 h0
  have hinj := pow_zmod32_injective hw h2
  have htri_zero_iff : ∀ i j k : Fin 4, i < j → j < k → ∀ a : ZMod 32,
      (triDet w i j k).eval (w ^ a.val) = 0 ↔ a ∈ triZeros i j k := by
    intro i j k hij hjk a
    have hsub : (triZeros i j k).image (fun b : ZMod 32 => w ^ b.val) ⊆
        (triDet w i j k).roots.toFinset := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hne i j k hij hjk), Polynomial.IsRoot]
      simp only [triZeros, Finset.mem_union] at hb
      unfold triDet
      simp only [eval_sub, eval_mul]
      rcases hb with (hb | hb) | hb
      · obtain ⟨hf, hg⟩ := pair_eq_on_edges hw i j hij b hb; rw [hf, hg]; ring
      · obtain ⟨hf, hg⟩ := pair_eq_on_edges hw i k (lt_trans hij hjk) b hb; rw [hf, hg]; ring
      · obtain ⟨hf, hg⟩ := pair_eq_on_edges hw j k hjk b hb; rw [hf, hg]; ring
    have hcard_z : (triZeros i j k).card = 6 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [Fin.lt_def] at hij hjk <;> try omega
      all_goals decide
    have hcard_im : ((triZeros i j k).image (fun b : ZMod 32 => w ^ b.val)).card = 6 := by
      rw [Finset.card_image_of_injective _ hinj, hcard_z]
    have hcard_r : (triDet w i j k).roots.toFinset.card ≤ 6 :=
      le_trans (Multiset.toFinset_card_le _)
        (le_trans (Polynomial.card_roots' _) (triDet_natDegree_le w i j k))
    have heq_set : (triZeros i j k).image (fun b : ZMod 32 => w ^ b.val) =
        (triDet w i j k).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    constructor
    · intro h0
      have hm : w ^ a.val ∈ (triDet w i j k).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hne i j k hij hjk)]; exact h0
      rw [← heq_set] at hm
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hm
      exact hinj hba ▸ hb
    · intro ha
      have hm : w ^ a.val ∈ (triDet w i j k).roots.toFinset := by
        rw [← heq_set]; exact Finset.mem_image_of_mem _ ha
      exact (Polynomial.mem_roots (hne i j k hij hjk)).mp (Multiset.mem_toFinset.mp hm)
  refine ⟨hne, fun i j hij a => ⟨?_, pair_eq_on_edges hw i j hij a⟩⟩
  rintro ⟨hf, hg⟩
  have hs1 : ∀ x y z : Fin 4, triZeros x z y = edgeSet x y ∪ edgeSet x z ∪ edgeSet y z := by
    decide
  have hs2 : ∀ x y z : Fin 4, triZeros z x y = edgeSet x y ∪ edgeSet x z ∪ edgeSet y z := by
    decide
  have hvan : ∀ k : Fin 4, k ≠ i → k ≠ j →
      a ∈ edgeSet i j ∪ edgeSet i k ∪ edgeSet j k := by
    intro k hki hkj
    have hdet0 : (triDet w i j k).eval (w ^ a.val) = 0 := by
      unfold triDet; simp only [eval_sub, eval_mul, hf, hg]; ring
    by_cases h1 : j < k
    · exact (htri_zero_iff i j k hij h1 a).mp hdet0
    · by_cases h2' : i < k
      · have hkj' : k < j := lt_of_le_of_ne (le_of_not_gt h1) hkj
        have hdet' : (triDet w i k j).eval (w ^ a.val) = 0 := by
          have : triDet w i k j = -triDet w i j k := by unfold triDet; ring
          rw [this, eval_neg, hdet0, neg_zero]
        exact hs1 i j k ▸ (htri_zero_iff i k j h2' hkj' a).mp hdet'
      · have hki' : k < i := lt_of_le_of_ne (le_of_not_gt h2') hki
        have hdet' : (triDet w k i j).eval (w ^ a.val) = 0 := by
          have : triDet w k i j = triDet w i j k := by unfold triDet; ring
          rw [this, hdet0]
        exact hs2 i j k ▸ (htri_zero_iff k i j hki' hij a).mp hdet'
  have hcap : ∀ i j : Fin 4, i < j → ∀ a : ZMod 32,
      (∀ k : Fin 4, k ≠ i → k ≠ j → a ∈ edgeSet i j ∪ edgeSet i k ∪ edgeSet j k) →
      a ∈ edgeSet i j := by decide
  exact hcap i j hij a hvan

end Proofs

#print axioms ProximityGap.Mu32SaturatedQuartet.triDet_coeff_six_ne_zero
#print axioms ProximityGap.Mu32SaturatedQuartet.pair_eq_on_edges
#print axioms ProximityGap.Mu32SaturatedQuartet.e32_universal_saturated_quartet

end ProximityGap.Mu32SaturatedQuartet
