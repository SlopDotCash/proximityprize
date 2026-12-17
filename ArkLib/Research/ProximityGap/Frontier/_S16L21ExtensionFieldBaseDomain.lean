/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.DCEnergyCorrection
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.Chebyshev

/-!
# Swarm 2026-12-16, lane 21: extension fields whose smooth domain lies in the base field

Setting: a finite field `F` with a subfield `K` (in production `F = 𝔽_{p^e}`, `K = 𝔽_p`, `p` a
31- or 64-bit prime), and a smooth domain `μ_n ⊆ K`. Nothing here is about the repository's
prime fields `𝔽_p` with `p ≈ 2^158`; every statement names its field.

## §1 The wall stated over the big field is false (energy form of lane 10's subfield fact)

The in-tree wall `WallHolds G := ∀ r, DCEnergyBound G r` normalises the DC term by `q = |F|`, the
size of the field the code lives in. If every element of `G` lies in a subfield `K`, all `r`-fold
sums lie in `K`, so Cauchy–Schwarz over the `|K|` possible sums gives

* `card_pow_le_card_mul_rEnergy`: `|G|^{2r} ≤ |S| · E_r(G)` whenever the `r`-fold sums of `G`
  land in a finite set `S` (the additive energy is intrinsic to `G`; it does not see `F`);
* `card_pow_le_subfield_card_mul_rEnergy`: the subfield case, `|G|^{2r} ≤ |K| · E_r(G)`;
* `not_dcEnergyBound_of_subfield`: hence `DCEnergyBound G r` over `F` fails as soon as
  `|K| (|F|·(2r−1)‼·|G|^r + |G|^{2r}) < |F|·|G|^{2r}`. At Goldilocks `p = 2^64 − 2^32 + 1`,
  `F = 𝔽_{p^3}`, `|G| = 2^30` this already happens at `r = 3`
  (`goldilocks_cubic_wall_hypothesis`).

So the true DC term of a base-field `G` is `|G|^{2r}/|K|`, not `|G|^{2r}/|F|`: the `p^{e−1} − 1`
nonzero frequencies `b ∈ ker Tr_{F/K}` with `η_b = |G|` (lane 10, `sum_trace_eq_sum_base`) are the
base field's `b = 0` term, spread over a trace fibre. The correct object is the in-tree
`DCEnergyBound` instantiated at `K`.

## §2 Sup-norm to the full energy tower

* `rpow_sum_nonzero_le_of_normSq_le`: if `‖η_b‖² ≤ c·|G|` for every `b ≠ 0`, then
  `q·E_r − |G|^{2r} ≤ c^{r−1}·|G|^{r−1}·(q·|G| − |G|²)` for `r ≥ 1` (DC-subtracted Parseval plus
  the exact second moment).
* `dcEnergyBound_of_normSq_le_three`: if `‖η_b‖² ≤ 3|G|` for every `b ≠ 0`, then
  `DCEnergyBound G r` holds for every `r`, i.e. `WallHolds G`, because `3^{r−1} ≤ (2r−1)‼`.

The classical Gauss-sum bound for an index-`m` subgroup (in-tree `eta_constIndex_norm_le`) gives
`‖η_b‖ ≤ ((m−1)√q+1)/m`, and the square of that is `≤ 3|G|` for `m ≤ 4`; the composition is the
companion file `_S16L21ConstantIndexWall.lean`. At `K = 𝔽_p`, `p = 3·2^30 + 1` (prime,
`μ_{2^30}` has index 3) this proves the wall for the length-`2^30` smooth domain **over the base
field**. It does not touch the repository's prime fields, where the index is `2^128`.

## §3 Base-valued lines over `F`: bad scalars outside `K` force joint agreement

* `jointly_agree_of_not_mem_range`: let `x, f, g : ι → K`, `γ ∈ F \ K`, and let `w ∈ F[X]` with
  `natDegree w < k` agree with `f + γ g` on a set `S` of coordinates. Then there are `a, b ∈ K[X]`
  of `natDegree < k` agreeing with `f` and with `g` on `S`.
* `card_bad_scalars_le`: hence for a line with base-field values the set of scalars at which the
  line is close to the code on some `S` *without* joint agreement on `S` lies in `K`, so it has at
  most `|K|` elements.

Every subgroup-sumset / Kambiré / KKH26 line `(X^{rm}, X^{(r−1)m})` has base-field values, so for
an extension code with base-field domain these families give at most `|K|` MCA-bad scalars. At
Goldilocks `e = 3` that is `p < 2^{-128}·p^3`, below the budget. This is the coding shadow of
§1: the base field caps the sumset constructions. It does not bound general lines: the
[CS25] Theorem 3 pole line `(u/(X−a), −1/(X−a))` with `a ∉ K` has values outside `K` and turns a
large base-field list into `≈ |F|` bad scalars (probe `s16_l21_cs25_pole_line.py`).

All theorems are axiom-clean (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset
open ArkLib.ProximityGap.SubgroupGaussSumSecondMoment
open ArkLib.ProximityGap.SubgroupGaussSumMoment
open ArkLib.ProximityGap.DCEnergyCorrection

namespace ArkLib.ProximityGap.Frontier.S16L21

/-! ## §1 Energy lower bound from a small sum set -/

section Energy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Number of `r`-tuples from `G` with sum `s`. -/
noncomputable def sumFiber (G : Finset F) (r : ℕ) (s : F) : ℕ :=
  ((Fintype.piFinset fun _ : Fin r => G).filter (fun w => ∑ i, w i = s)).card

/-- `E_r(G) = ∑_{s ∈ S} N(s)²` whenever all `r`-fold sums lie in `S`. -/
theorem rEnergy_eq_sum_sumFiber_sq (G : Finset F) (r : ℕ) (S : Finset F)
    (hS : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => G), ∑ i, v i ∈ S) :
    rEnergy G r = ∑ s ∈ S, sumFiber G r s ^ 2 := by
  classical
  unfold rEnergy
  have hin : ∀ v : Fin r → F,
      (∑ w ∈ Fintype.piFinset (fun _ : Fin r => G),
        (if ∑ i, v i = ∑ i, w i then 1 else 0)) = sumFiber G r (∑ i, v i) := by
    intro v
    rw [Finset.sum_boole]
    simp only [sumFiber, Nat.cast_id]
    congr 1
    refine Finset.filter_congr (fun w _ => ?_)
    exact eq_comm
  simp_rw [hin]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin r → F => ∑ i, v i) (t := S) hS]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2])]
  rw [Finset.sum_const, smul_eq_mul, sq]
  rfl

/-- **Cauchy–Schwarz over the sum set.** If every `r`-fold sum of `G` lies in `S`, then
`|G|^{2r} ≤ |S| · E_r(G)`. -/
theorem card_pow_le_card_mul_rEnergy (G : Finset F) (r : ℕ) (S : Finset F)
    (hS : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => G), ∑ i, v i ∈ S) :
    G.card ^ (2 * r) ≤ S.card * rEnergy G r := by
  classical
  have hsum : ∑ s ∈ S, sumFiber G r s = G.card ^ r := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin r → F => ∑ i, v i)
      (s := Fintype.piFinset fun _ : Fin r => G) (t := S) (fun v hv => hS v hv)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    rfl
  calc G.card ^ (2 * r) = (∑ s ∈ S, sumFiber G r s) ^ 2 := by rw [hsum, ← pow_mul, mul_comm]
    _ ≤ S.card * ∑ s ∈ S, sumFiber G r s ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = S.card * rEnergy G r := by rw [rEnergy_eq_sum_sumFiber_sq G r S hS]

/-- **Subfield case.** If `G ⊆ K` for a subfield `K`, then `|G|^{2r} ≤ |K| · E_r(G)`, where
`|K|` is written as the size of the finset of elements of `K`. -/
theorem card_pow_le_subfield_card_mul_rEnergy (K : Subfield F) [DecidablePred (· ∈ K)]
    (G : Finset F)
    (hG : ∀ x ∈ G, x ∈ K) (r : ℕ) :
    G.card ^ (2 * r) ≤ (Finset.univ.filter (· ∈ K)).card * rEnergy G r := by
  classical
  refine card_pow_le_card_mul_rEnergy G r _ (fun v hv => ?_)
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, K.sum_mem (fun i _ => hG _ ?_)⟩
  exact Fintype.mem_piFinset.1 hv i

/-- **The big-field wall fails for a base-field domain.** With `κ = |K|` and
`W = (2r−1)‼`, if `κ·(|F|·W·|G|^r + |G|^{2r}) < |F|·|G|^{2r}` then `DCEnergyBound G r` (stated
over `F`) is false. -/
theorem not_dcEnergyBound_of_subfield (K : Subfield F) [DecidablePred (· ∈ K)] (G : Finset F)
    (hG : ∀ x ∈ G, x ∈ K) (r : ℕ)
    (h : ((Finset.univ.filter (· ∈ K)).card : ℝ) *
          ((Fintype.card F : ℝ) * ((Nat.doubleFactorial (2 * r - 1) : ℝ) * (G.card : ℝ) ^ r)
            + (G.card : ℝ) ^ (2 * r))
        < (Fintype.card F : ℝ) * (G.card : ℝ) ^ (2 * r)) :
    ¬ DCEnergyBound G r := by
  intro hD
  unfold DCEnergyBound at hD
  have key : ((G.card : ℝ) ^ (2 * r)) ≤
      ((Finset.univ.filter (· ∈ K)).card : ℝ) * (rEnergy G r : ℝ) := by
    exact_mod_cast card_pow_le_subfield_card_mul_rEnergy K G hG r
  set κ : ℝ := ((Finset.univ.filter (· ∈ K)).card : ℝ)
  set q : ℝ := (Fintype.card F : ℝ)
  set E : ℝ := (rEnergy G r : ℝ)
  set W : ℝ := (Nat.doubleFactorial (2 * r - 1) : ℝ) * (G.card : ℝ) ^ r
  set N : ℝ := (G.card : ℝ) ^ (2 * r)
  have hκ : 0 ≤ κ := Nat.cast_nonneg _
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have h1 : κ * (q * E) ≤ κ * (q * W + N) := by
    apply mul_le_mul_of_nonneg_left _ hκ; linarith
  have h2 : q * N ≤ q * (κ * E) := mul_le_mul_of_nonneg_left key hq
  nlinarith [h1, h2, h]

/-- The hypothesis of `not_dcEnergyBound_of_subfield` at Goldilocks `p = 2^64 − 2^32 + 1`,
`F = 𝔽_{p^3}`, `|G| = 2^30`, `r = 3` (`(2·3−1)‼ = 15`). -/
theorem goldilocks_cubic_wall_hypothesis :
    let p : ℕ := 2 ^ 64 - 2 ^ 32 + 1
    (p : ℝ) * ((p : ℝ) ^ 3 * ((15 : ℝ) * ((2 : ℝ) ^ 30) ^ 3) + ((2 : ℝ) ^ 30) ^ 6)
      < (p : ℝ) ^ 3 * ((2 : ℝ) ^ 30) ^ 6 := by
  norm_num

end Energy

/-! ## §2 From a sup-norm bound to the whole DC-subtracted energy tower -/

section SupToEnergy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem eta_zero (ψ : AddChar F ℂ) (G : Finset F) : eta ψ G 0 = (G.card : ℂ) := by
  simp [eta, AddChar.map_zero_eq_one]

/-- `E_1(G) = |G|`, read off from the two in-tree moment identities. -/
theorem rEnergy_one_cast {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F) :
    ((rEnergy G 1 : ℕ) : ℝ) = G.card := by
  have hm := subgroup_gaussSum_moment hψ G 1
  rw [show (2 * 1 : ℕ) = 2 by rfl, subgroup_gaussSum_secondMoment hψ G] at hm
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  exact (mul_left_cancel₀ hq.ne' hm).symm

/-- DC-subtracted Parseval: `q·E_r − |G|^{2r} = ∑_{b ≠ 0} ‖η_b‖^{2r}`. -/
theorem sum_erase_zero_eq {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F) (r : ℕ) :
    ∑ b ∈ (Finset.univ : Finset F).erase 0, ‖eta ψ G b‖ ^ (2 * r)
      = (Fintype.card F : ℝ) * rEnergy G r - (G.card : ℝ) ^ (2 * r) := by
  have h := Finset.add_sum_erase (Finset.univ : Finset F)
    (fun b => ‖eta ψ G b‖ ^ (2 * r)) (Finset.mem_univ 0)
  rw [subgroup_gaussSum_moment hψ G r, eta_zero, Complex.norm_natCast] at h
  linarith

/-- **Sup-norm to energy.** If `‖η_b‖² ≤ c·|G|` for all `b ≠ 0` and `r ≥ 1`, then
`q·E_r − |G|^{2r} ≤ (c·|G|)^{r−1}·(q·|G| − |G|²)`. -/
theorem rpow_sum_nonzero_le_of_normSq_le {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    {c : ℝ} (hc : 0 ≤ c) (hM : ∀ b : F, b ≠ 0 → ‖eta ψ G b‖ ^ 2 ≤ c * G.card) (s : ℕ) :
    (Fintype.card F : ℝ) * rEnergy G (s + 1) - (G.card : ℝ) ^ (2 * (s + 1))
      ≤ (c * G.card) ^ s * ((Fintype.card F : ℝ) * G.card - (G.card : ℝ) ^ 2) := by
  rw [← sum_erase_zero_eq hψ G (s + 1)]
  have h2 := sum_erase_zero_eq hψ G 1
  rw [rEnergy_one_cast hψ G, show (2 * 1 : ℕ) = 2 by rfl] at h2
  calc ∑ b ∈ (Finset.univ : Finset F).erase 0, ‖eta ψ G b‖ ^ (2 * (s + 1))
      ≤ ∑ b ∈ (Finset.univ : Finset F).erase 0, (c * G.card) ^ s * ‖eta ψ G b‖ ^ 2 := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
        have hx : 0 ≤ ‖eta ψ G b‖ ^ 2 := by positivity
        rw [show 2 * (s + 1) = 2 * s + 2 by ring, pow_add, pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (hM b hb0) s) hx
    _ = (c * G.card) ^ s * ∑ b ∈ (Finset.univ : Finset F).erase 0, ‖eta ψ G b‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ = (c * G.card) ^ s * ((Fintype.card F : ℝ) * G.card - (G.card : ℝ) ^ 2) := by
        rw [h2]

/-- `3^s ≤ (2s+1)‼`. -/
theorem three_pow_le_doubleFactorial (s : ℕ) : 3 ^ s ≤ Nat.doubleFactorial (2 * s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by ring, Nat.doubleFactorial_add_two, pow_succ]
      calc 3 ^ s * 3 ≤ Nat.doubleFactorial (2 * s + 1) * (2 * s + 1 + 2) := by
            exact Nat.mul_le_mul ih (by omega)
        _ = (2 * s + 1 + 2) * Nat.doubleFactorial (2 * s + 1) := by ring

/-- **The wall from a `√(3|G|)` sup-norm bound.** If `‖η_b‖² ≤ 3|G|` for every `b ≠ 0`, then
`DCEnergyBound G r` holds for every `r`. -/
theorem dcEnergyBound_of_normSq_le_three {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hM : ∀ b : F, b ≠ 0 → ‖eta ψ G b‖ ^ 2 ≤ 3 * G.card) (r : ℕ) : DCEnergyBound G r := by
  unfold DCEnergyBound
  have hq : (0 : ℝ) ≤ Fintype.card F := by positivity
  have hn : (0 : ℝ) ≤ G.card := by positivity
  rcases r with _ | s
  · -- r = 0: `q·1 − 1 ≤ q`
    rw [← sum_erase_zero_eq hψ G 0]
    simp only [mul_zero, pow_zero, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.doubleFactorial, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
    rw [Nat.cast_sub (by exact_mod_cast h1)]
    simp
  · have h := rpow_sum_nonzero_le_of_normSq_le hψ G (by norm_num) hM s
    have hdf : (3 : ℝ) ^ s ≤ (Nat.doubleFactorial (2 * (s + 1) - 1) : ℝ) := by
      rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega]
      exact_mod_cast three_pow_le_doubleFactorial s
    have hsub : (Fintype.card F : ℝ) * G.card - (G.card : ℝ) ^ 2 ≤ (Fintype.card F : ℝ) * G.card := by
      nlinarith [sq_nonneg (G.card : ℝ)]
    calc (Fintype.card F : ℝ) * rEnergy G (s + 1) - (G.card : ℝ) ^ (2 * (s + 1))
        ≤ (3 * G.card) ^ s * ((Fintype.card F : ℝ) * G.card - (G.card : ℝ) ^ 2) := h
      _ ≤ (3 * G.card) ^ s * ((Fintype.card F : ℝ) * G.card) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (Fintype.card F : ℝ) * ((3 : ℝ) ^ s * (G.card : ℝ) ^ (s + 1)) := by ring
      _ ≤ (Fintype.card F : ℝ) *
            ((Nat.doubleFactorial (2 * (s + 1) - 1) : ℝ) * (G.card : ℝ) ^ (s + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hq
          exact mul_le_mul_of_nonneg_right hdf (by positivity)

/-- **Index `≤ 4` arithmetic.** The square of the classical constant-index bound
`((m−1)√q+1)/m` (in-tree `ConstantIndexGaussSum.eta_constIndex_norm_le`) is at most
`3·(q−1)/m = 3|G|` for `m ∈ {2,3,4}` and `q ≥ 16`. Composing the two with
`dcEnergyBound_of_normSq_le_three` gives `WallHolds` for every subgroup of index at most `4`, for
instance `μ_{2^30} ⊂ 𝔽_p^×` with `p = 3·2^30 + 1`. (The composition itself is not checked here:
the in-tree module `ConstantIndexGaussSumBound` has no built olean on this worktree.) -/
theorem constIndex_bound_sq_le_three (m : ℕ) (hm2 : 2 ≤ m) (hm4 : m ≤ 4) (q : ℝ)
    (hq : 16 ≤ q) :
    ((((m : ℝ) - 1) * Real.sqrt q + 1) / m) ^ 2 ≤ 3 * (q - 1) / m := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have hs4 : 4 ≤ Real.sqrt q := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hq
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [div_pow, div_le_div_iff₀ (by positivity) hmpos]
  set s := Real.sqrt q
  rw [← hs]
  interval_cases m <;> norm_num <;> nlinarith [hs4]

end SupToEnergy

/-! ## §3 Base-valued lines over an extension field -/

section Confinement

open Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Push a `K`-linear functional through the coefficients of `w`, truncated at degree `k`. -/
noncomputable def coeffMap (φ : Module.Dual K F) (k : ℕ) (w : F[X]) : K[X] :=
  ∑ i ∈ Finset.range k, C (φ (w.coeff i)) * X ^ i

theorem coeffMap_coeff_eq_zero (φ : Module.Dual K F) (k : ℕ) (w : F[X]) (j : ℕ) (hj : k ≤ j) :
    (coeffMap φ k w).coeff j = 0 := by
  unfold coeffMap
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  rw [Polynomial.coeff_C_mul_X_pow]
  have : j ≠ i := by
    have := Finset.mem_range.1 hi; omega
  simp [this]

theorem coeffMap_natDegree_lt (φ : Module.Dual K F) {k : ℕ} (hk : 0 < k) (w : F[X]) :
    (coeffMap φ k w).natDegree < k := by
  have : (coeffMap φ k w).natDegree ≤ k - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    exact coeffMap_coeff_eq_zero φ k w N (by omega)
  omega

/-- Evaluating the coefficient image at a base point is applying the functional to the value. -/
theorem eval_coeffMap (φ : Module.Dual K F) {k : ℕ} {w : F[X]} (hw : w.natDegree < k) (x : K) :
    (coeffMap φ k w).eval x = φ (w.eval (algebraMap K F x)) := by
  unfold coeffMap
  rw [Polynomial.eval_eq_sum_range' hw, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← map_pow, mul_comm (w.coeff i), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul,
    mul_comm]

/-- A functional vanishing at `1` and equal to `1` at `γ`, for `γ ∉ K`. -/
theorem exists_dual_one_zero (γ : F) (hγ : γ ∉ Set.range (algebraMap K F)) :
    ∃ φ : Module.Dual K F, φ 1 = 0 ∧ φ γ = 1 := by
  have hx : γ ∉ (K ∙ (1 : F)) := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    exact hγ ⟨a, by rw [Algebra.algebraMap_eq_smul_one]; exact ha⟩
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have h1 : f 1 = 0 := by
    have : f 1 ∈ (K ∙ (1 : F)).map f := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
    rw [hmap] at this; simpa using this
  refine ⟨(f γ)⁻¹ • f, ?_, ?_⟩
  · simp [h1]
  · simp [inv_mul_cancel₀ hf]

/-- A functional equal to `1` at `1` and vanishing at `γ`, for `γ ∉ K`. -/
theorem exists_dual_zero_one (γ : F) (hγ : γ ∉ Set.range (algebraMap K F)) :
    ∃ φ : Module.Dual K F, φ 1 = 1 ∧ φ γ = 0 := by
  have hx : (1 : F) ∉ (K ∙ γ) := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    apply hγ
    refine ⟨a⁻¹, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have h1 : f γ = 0 := by
    have : f γ ∈ (K ∙ γ).map f := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self γ)
    rw [hmap] at this; simpa using this
  refine ⟨(f 1)⁻¹ • f, ?_, ?_⟩
  · simp [inv_mul_cancel₀ hf]
  · simp [h1]

/-- **Subfield confinement.** Let `x, f, g : ι → K` (domain and line in the base field),
`γ ∈ F \ K`, and `w ∈ F[X]` of `natDegree < k` agreeing with `f + γ·g` on `S`. Then `f` and `g`
each agree on `S` with a base-field polynomial of `natDegree < k`: the pair is jointly close on
`S`, so `γ` is not a mutual-correlated-agreement failure. -/
theorem jointly_agree_of_not_mem_range {ι : Type*} (S : Finset ι) (x f g : ι → K) {k : ℕ}
    (γ : F) (hγ : γ ∉ Set.range (algebraMap K F)) (w : F[X]) (hw : w.natDegree < k)
    (hagree : ∀ i ∈ S, w.eval (algebraMap K F (x i))
        = algebraMap K F (f i) + γ * algebraMap K F (g i)) :
    ∃ a b : K[X], a.natDegree < k ∧ b.natDegree < k ∧
      ∀ i ∈ S, a.eval (x i) = f i ∧ b.eval (x i) = g i := by
  have hk : 0 < k := by omega
  obtain ⟨μ, hμ1, hμγ⟩ := exists_dual_zero_one γ hγ
  obtain ⟨φ, hφ1, hφγ⟩ := exists_dual_one_zero γ hγ
  refine ⟨coeffMap μ k w, coeffMap φ k w, coeffMap_natDegree_lt μ hk w,
    coeffMap_natDegree_lt φ hk w, fun i hi => ⟨?_, ?_⟩⟩
  · rw [eval_coeffMap μ hw, hagree i hi, map_add, mul_comm, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hμ1, hμγ]
    simp
  · rw [eval_coeffMap φ hw, hagree i hi, map_add, mul_comm, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hφ1, hφγ]
    simp

open Classical in
/-- **At most `|K|` MCA-bad scalars on a base-valued line.** For `x, f, g : ι → K`, the set of
`γ ∈ F` for which some `S` with `|S| ≥ t` carries an `F`-polynomial of `natDegree < k` agreeing
with `f + γ g`, while `f, g` are **not** jointly matched on `S` by base polynomials of
`natDegree < k`, has at most `|K|` elements. -/
theorem card_bad_scalars_le [Fintype K] [Fintype F] {ι : Type*} [Fintype ι]
    (x f g : ι → K) (k t : ℕ) :
    (Finset.univ.filter (fun γ : F => ∃ S : Finset ι, t ≤ S.card ∧
        (∃ w : F[X], w.natDegree < k ∧ ∀ i ∈ S, w.eval (algebraMap K F (x i))
          = algebraMap K F (f i) + γ * algebraMap K F (g i)) ∧
        ¬ ∃ a b : K[X], a.natDegree < k ∧ b.natDegree < k ∧
            ∀ i ∈ S, a.eval (x i) = f i ∧ b.eval (x i) = g i)).card
      ≤ Fintype.card K := by
  calc _ ≤ (Finset.univ.image (algebraMap K F)).card := by
        apply Finset.card_le_card
        intro γ hγ
        rw [Finset.mem_filter] at hγ
        obtain ⟨S, -, ⟨w, hw, hag⟩, hnot⟩ := hγ.2
        by_contra hmem
        apply hnot
        refine jointly_agree_of_not_mem_range S x f g γ ?_ w hw hag
        rintro ⟨a, rfl⟩
        exact hmem (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card K := Finset.card_univ

end Confinement

end ArkLib.ProximityGap.Frontier.S16L21

#print axioms ArkLib.ProximityGap.Frontier.S16L21.card_pow_le_card_mul_rEnergy
#print axioms ArkLib.ProximityGap.Frontier.S16L21.card_pow_le_subfield_card_mul_rEnergy
#print axioms ArkLib.ProximityGap.Frontier.S16L21.not_dcEnergyBound_of_subfield
#print axioms ArkLib.ProximityGap.Frontier.S16L21.goldilocks_cubic_wall_hypothesis
#print axioms ArkLib.ProximityGap.Frontier.S16L21.rpow_sum_nonzero_le_of_normSq_le
#print axioms ArkLib.ProximityGap.Frontier.S16L21.dcEnergyBound_of_normSq_le_three
#print axioms ArkLib.ProximityGap.Frontier.S16L21.constIndex_bound_sq_le_three
#print axioms ArkLib.ProximityGap.Frontier.S16L21.jointly_agree_of_not_mem_range
#print axioms ArkLib.ProximityGap.Frontier.S16L21.card_bad_scalars_le
