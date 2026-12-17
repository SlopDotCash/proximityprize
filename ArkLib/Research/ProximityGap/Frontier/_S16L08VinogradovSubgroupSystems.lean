/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.SubgroupGaussSumMoment
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Order.Chebyshev

/-!
# Vinogradov-type systems on a finite set of field elements (swarm 2026-12-16, lane 08)

For a finite set `G` of a finite field `F`, a degree set `D ⊆ ℕ` and `s ≥ 0` put

```text
J_s^D(G) = #{(x, y) ∈ G^s × G^s : ∑ x_i^j = ∑ y_i^j  for every j ∈ D}.
```

`D = {1, …, k}` is the Vinogradov system `J_{s,k}(G)` of Lewko (arXiv:2611.34837, eq. (1.1));
`D = {1}` is the additive energy `rEnergy G s` of this repository.  This file records the exact
relations between these counts that survive for a multiplicative subgroup `G = μ_n` of a PRIME
field, where Lewko's theorem itself does not apply.

## What is proved (all unconditional, no analytic input)

* `vinoCount_singleton_one` : `J_s^{{1}}(G) = rEnergy G s`.
* `vinoCount_anti` : more equations, fewer solutions.
* `vinoCount_le_card_pow_mul` : dropping the equations of `D'` costs at most `q^{|D'|}`:
  `J_s^D(G) ≤ q^{|D'|} · J_s^{D ∪ D'}(G)` (Cauchy–Schwarz on the fibres of the extra power sums).
  In particular `rEnergy_le_card_pow_mul_vinoCount` : `E_s(G) ≤ q^{k-1} · J_{s,k}(G)`.
  Since `J_s^{D ∪ D'} ≤ J_s^D` in the other direction, a bound on the Vinogradov system reaches
  the linear energy only through this inequality.
* `lewko_exponent_never_beats_trivial` : for `k ≥ 2`, `ρ > 1/(k+1)` and a saving `η ≤ 1/4`,
  the exponent `k/2 - 1 - η` obtained by feeding `J_{s,k} ≤ |G|^{2s} q^{-k/2-η}` into the
  transfer is larger than `-ρ`, the exponent of the trivial
  bound `E_s ≤ |G|^{2s-1}`.  So a moment estimate of Lewko's shape is vacuous for the linear
  energy as a black box, at every thinness.
* `eq_zero_of_moments_eq_zero` : a weight on `G` whose moments of order `0, …, |G|-1` vanish is
  zero on `G` (Vandermonde).
* `vinoSol_eq_of_Icc_subset` : the system stabilizes at degree `|G| - 1`: equations of higher
  degree add nothing (`mult_eq_of_powerSums_eq`: equal power sums of order `< |G|` force
  equal multiplicity functions in `F`; `card_filter_eq_of_powerSums_eq`: equal multiplicities
  in `ℕ` when `s < char F`).  For such `D` the count is the diagonal count, so an estimate
  of the shape (1.4) fails for `G = μ_n` once `k ≥ n - 1` and `n^s ≤ q^{k/2}`.  The regime
  of Lewko's theorem (`k` fixed, `|G| ≥ q^ρ`) and the regime `k ≥ |G| - 1` do not overlap.
* `mult_antipodal_of_odd_powerSums_eq` / `odd_powerSums_eq_of_mult_antipodal` : for `G = -G`,
  equality of all ODD power sums of order `< |G|` is equivalent to antipodal balance of the signed
  multiplicity function `m_x - m_y`.  For `G = μ_{2^m}` antipodal balance is exactly the
  characteristic-zero (Lam–Leung) solution set of the single equation `∑ x = ∑ y`
  (`_AvX_LamLeungTwoPowerAntipodalBalan.lean`).  Hence, for `s < p`, the characteristic-zero
  energy of `μ_n` IS a Vinogradov-type count over `F_p`, with degree set the odd `j < n`, and the
  wraparound excess `E_s(F_p) - E_s(char 0)` is the number of solutions of the equation `j = 1`
  that violate some odd `j ≥ 3`.

## What is NOT proved

Nothing here bounds `rEnergy` or any DC-subtracted energy from above beyond the trivial bounds.
The transfer costs `q^{k-1}`, which a bound of Lewko's strength cannot pay.  The Paley/BGK core
and the deep-rung window of `_G81DeepRungDCRecovery.lean` are untouched.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace ArkLib.ProximityGap.Frontier.S16L08VinogradovSubgroupSystems

open ArkLib.ProximityGap.SubgroupGaussSumMoment

/-! ### Collision counts and the price of dropping a coordinate -/

section Collision

variable {α β γ : Type*} [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ]

/-- The number of collisions of `f` on `X` is the sum of the squared fibre sizes. -/
theorem card_collision_eq_sum_sq (X : Finset α) (f : α → β) :
    ((X ×ˢ X).filter fun xy => f xy.1 = f xy.2).card
      = ∑ b : β, ((X.filter fun x => f x = b).card) ^ 2 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun xy : α × α => f xy.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hb⟩
    exact ⟨⟨hx, hb⟩, ⟨hy, hxy ▸ hb⟩⟩
  · rintro ⟨⟨hx, hb⟩, ⟨hy, hb'⟩⟩
    exact ⟨⟨⟨hx, hy⟩, hb.trans hb'.symm⟩, hb⟩

/-- **Price of a coordinate.**  Forgetting the coordinate `g` multiplies the number of collisions
by at most the size of its target (Cauchy–Schwarz on each fibre of `f`). -/
theorem card_collision_le_card_mul (X : Finset α) (f : α → β) (g : α → γ) :
    ((X ×ˢ X).filter fun xy => f xy.1 = f xy.2).card
      ≤ Fintype.card γ
          * ((X ×ˢ X).filter fun xy => f xy.1 = f xy.2 ∧ g xy.1 = g xy.2).card := by
  have h2 : ((X ×ˢ X).filter fun xy => f xy.1 = f xy.2 ∧ g xy.1 = g xy.2).card
      = ∑ b : β, ∑ c : γ, ((X.filter fun x => f x = b ∧ g x = c).card) ^ 2 := by
    have h := card_collision_eq_sum_sq X (fun x => (f x, g x))
    rw [Fintype.sum_prod_type] at h
    simpa [Prod.ext_iff] using h
  rw [card_collision_eq_sum_sq X f, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hfib : (X.filter fun x => f x = b).card
      = ∑ c : γ, (X.filter fun x => f x = b ∧ g x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.filter_filter]
  rw [hfib]
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset γ))
    (f := fun c => (X.filter fun x => f x = b ∧ g x = c).card)
  simpa [Finset.card_univ] using h

end Collision

/-! ### The counts -/

section Count

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The `j`-th power sum of a tuple. -/
def powerSum {s : ℕ} (j : ℕ) (x : Fin s → F) : F := ∑ i, x i ^ j

/-- Solutions in `G^s × G^s` of the system `∑ x_i^j = ∑ y_i^j`, `j ∈ D`. -/
def vinoSol (G : Finset F) (D : Finset ℕ) (s : ℕ) : Finset ((Fin s → F) × (Fin s → F)) :=
  ((Fintype.piFinset fun _ : Fin s => G) ×ˢ (Fintype.piFinset fun _ : Fin s => G)).filter
    fun xy => ∀ j ∈ D, powerSum j xy.1 = powerSum j xy.2

/-- `J_s^D(G)`: the number of solutions of the system with degree set `D`. -/
def vinoCount (G : Finset F) (D : Finset ℕ) (s : ℕ) : ℕ := (vinoSol G D s).card

/-- The system with the single degree `1` is the additive energy of the repository. -/
theorem vinoCount_singleton_one (G : Finset F) (s : ℕ) :
    vinoCount G {1} s = rEnergy G s := by
  unfold vinoCount vinoSol rEnergy
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  simp [powerSum]

/-- More equations, fewer solutions. -/
theorem vinoCount_anti (G : Finset F) {D D' : Finset ℕ} (h : D ⊆ D') (s : ℕ) :
    vinoCount G D' s ≤ vinoCount G D s := by
  unfold vinoCount vinoSol
  refine Finset.card_le_card fun xy hxy => ?_
  simp only [Finset.mem_filter] at hxy ⊢
  exact ⟨hxy.1, fun j hj => hxy.2 j (h hj)⟩

/-- **Transfer price.**  Dropping the equations of `D'` costs at most `q^{|D'|}`. -/
theorem vinoCount_le_card_pow_mul (G : Finset F) (D D' : Finset ℕ) (s : ℕ) :
    vinoCount G D s ≤ Fintype.card F ^ D'.card * vinoCount G (D ∪ D') s := by
  have key := card_collision_le_card_mul (Fintype.piFinset fun _ : Fin s => G)
    (fun x : Fin s → F => fun j : D => powerSum (j : ℕ) x)
    (fun x : Fin s → F => fun j : D' => powerSum (j : ℕ) x)
  have e1 : vinoCount G D s
      = (((Fintype.piFinset fun _ : Fin s => G) ×ˢ
            (Fintype.piFinset fun _ : Fin s => G)).filter
          fun xy => (fun j : D => powerSum (j : ℕ) xy.1)
            = fun j : D => powerSum (j : ℕ) xy.2).card := by
    unfold vinoCount vinoSol
    congr 1
    ext xy
    simp [funext_iff]
  have e2 : vinoCount G (D ∪ D') s
      = (((Fintype.piFinset fun _ : Fin s => G) ×ˢ
            (Fintype.piFinset fun _ : Fin s => G)).filter
          fun xy => ((fun j : D => powerSum (j : ℕ) xy.1)
              = fun j : D => powerSum (j : ℕ) xy.2)
            ∧ ((fun j : D' => powerSum (j : ℕ) xy.1)
              = fun j : D' => powerSum (j : ℕ) xy.2)).card := by
    unfold vinoCount vinoSol
    congr 1
    ext xy
    simp only [Finset.mem_filter, Finset.mem_union, funext_iff, Subtype.forall]
    constructor
    · rintro ⟨hm, h⟩
      exact ⟨hm, fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩
    · rintro ⟨hm, h1, h2⟩
      exact ⟨hm, fun j hj => hj.elim (h1 j) (h2 j)⟩
  rw [e1, e2]
  simpa [Fintype.card_fun, Fintype.card_coe] using key

/-- The linear energy against the degree-`k` Vinogradov system: `E_s ≤ q^{k-1} · J_{s,k}`. -/
theorem rEnergy_le_card_pow_mul_vinoCount (G : Finset F) (s k : ℕ) (hk : 1 ≤ k) :
    rEnergy G s ≤ Fintype.card F ^ (k - 1) * vinoCount G (Finset.Icc 1 k) s := by
  have h := vinoCount_le_card_pow_mul G {1} (Finset.Icc 2 k) s
  have hU : ({1} : Finset ℕ) ∪ Finset.Icc 2 k = Finset.Icc 1 k := by
    ext j
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hc : (Finset.Icc 2 k).card = k - 1 := by
    rw [Nat.card_Icc]
    omega
  rw [hU, hc, vinoCount_singleton_one] at h
  exact h

end Count

/-- **Lewko's shape is vacuous for the linear energy.**  Feeding
`J_{s,k}(G) ≤ |G|^{2s} q^{-k/2-η}` into `E_s ≤ q^{k-1} J_{s,k}` gives
`E_s ≤ |G|^{2s} q^{k/2-1-η}`.  The trivial bound is `E_s ≤ |G|^{2s-1} = |G|^{2s} q^{-ρ}` for
`|G| = q^ρ`.  For `k ≥ 2`, `ρ > 1/(k+1)` and any saving `η ≤ 1/4` the first exponent is the
larger one. -/
theorem lewko_exponent_never_beats_trivial (k : ℕ) (hk : 2 ≤ k) (ρ η : ℝ)
    (hρ : 1 / ((k : ℝ) + 1) < ρ) (hη : η ≤ 1 / 4) :
    -ρ < (k : ℝ) / 2 - 1 - η := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · have hk2 : k = 2 := by omega
    subst hk2
    norm_num at hρ ⊢
    linarith
  · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast h3
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

/-! ### Vandermonde closure: the moment curve of a finite set closes up at degree `|G| - 1` -/

section Vandermonde

variable {F : Type*} [Field F] [DecidableEq F]

/-- A weight on `G` all of whose moments of order `< |G|` vanish is zero on `G`. -/
theorem eq_zero_of_moments_eq_zero (G : Finset F) (w : F → F)
    (h : ∀ j < G.card, ∑ x ∈ G, w x * x ^ j = 0) : ∀ x ∈ G, w x = 0 := by
  classical
  let e := G.equivFin
  have hf : Function.Injective (fun i : Fin G.card => ((e.symm i : G) : F)) :=
    fun a b hab => e.symm.injective (Subtype.ext hab)
  have hv : (fun i : Fin G.card => w ((e.symm i : G) : F)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    rw [← h i i.isLt, ← Finset.sum_coe_sort G (fun x => w x * x ^ (i : ℕ))]
    exact Equiv.sum_comp e.symm (fun x : G => w (x : F) * (x : F) ^ (i : ℕ))
  intro x hx
  have h1 := congrFun hv (e ⟨x, hx⟩)
  simpa using h1

/-- For `G = -G`, a weight whose ODD moments of order `< |G|` vanish is even on `G`. -/
theorem even_of_odd_moments_eq_zero (G : Finset F) (hneg : ∀ x ∈ G, -x ∈ G) (w : F → F)
    (h : ∀ j < G.card, Odd j → ∑ x ∈ G, w x * x ^ j = 0) : ∀ x ∈ G, w (-x) = w x := by
  have key : ∀ x ∈ G, w x - w (-x) = 0 := by
    apply eq_zero_of_moments_eq_zero G (fun x => w x - w (-x))
    intro j hj
    have hre : ∑ x ∈ G, w (-x) * x ^ j = (-1) ^ j * ∑ x ∈ G, w x * x ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun x => -x) (fun x => -x) hneg hneg (by simp) (by simp) ?_
      intro x _
      have h1 : ((-1 : F)) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
      rw [neg_pow x j]
      linear_combination (-(w (-x) * x ^ j)) * h1
    simp only [sub_mul, Finset.sum_sub_distrib, hre]
    rcases Nat.even_or_odd j with he | ho
    · rw [he.neg_one_pow]; ring
    · rw [h j hj ho]; ring
  intro x hx
  exact (sub_eq_zero.mp (key x hx)).symm

/-- Multiplicity of `a` in the tuple `x`, as an element of `F`. -/
def mult {s : ℕ} (x : Fin s → F) (a : F) : F := ∑ i, if x i = a then 1 else 0

/-- Power sums of a tuple in `G` are the moments of its multiplicity function. -/
theorem sum_pow_eq_sum_mult {s : ℕ} (G : Finset F) (x : Fin s → F) (hx : ∀ i, x i ∈ G)
    (j : ℕ) :
    ∑ i, x i ^ j = ∑ a ∈ G, mult x a * a ^ j := by
  unfold mult
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_mul, Finset.sum_ite_eq, hx i]

/-- **Closure at degree `|G| - 1`.**  Two tuples in `G` with equal power sums of every order
`1 ≤ j < |G|` have the same multiplicity function (in `F`). -/
theorem mult_eq_of_powerSums_eq {s : ℕ} (G : Finset F) (x y : Fin s → F)
    (hx : ∀ i, x i ∈ G) (hy : ∀ i, y i ∈ G)
    (h : ∀ j, 1 ≤ j → j < G.card → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    ∀ a ∈ G, mult x a = mult y a := by
  have key : ∀ a ∈ G, mult x a - mult y a = 0 := by
    apply eq_zero_of_moments_eq_zero G (fun a => mult x a - mult y a)
    intro j hj
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← sum_pow_eq_sum_mult G x hx j, ← sum_pow_eq_sum_mult G y hy j]
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · rw [h j hpos hj]; ring
  intro a ha
  exact sub_eq_zero.mp (key a ha)

/-- Conversely equal multiplicity functions give equal power sums of every order. -/
theorem powerSums_eq_of_mult_eq {s : ℕ} (G : Finset F) (x y : Fin s → F)
    (hx : ∀ i, x i ∈ G) (hy : ∀ i, y i ∈ G) (h : ∀ a ∈ G, mult x a = mult y a) (j : ℕ) :
    ∑ i, x i ^ j = ∑ i, y i ^ j := by
  rw [sum_pow_eq_sum_mult G x hx j, sum_pow_eq_sum_mult G y hy j]
  exact Finset.sum_congr rfl fun a ha => by rw [h a ha]

/-- **Odd system ⟹ antipodal balance.**  For `G = -G`: equal odd power sums of order `< |G|`
force the signed multiplicity function `m_x - m_y` to be even. -/
theorem mult_antipodal_of_odd_powerSums_eq {s : ℕ} (G : Finset F)
    (hneg : ∀ x ∈ G, -x ∈ G)
    (x y : Fin s → F) (hx : ∀ i, x i ∈ G) (hy : ∀ i, y i ∈ G)
    (h : ∀ j, Odd j → j < G.card → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    ∀ a ∈ G, mult x (-a) - mult y (-a) = mult x a - mult y a := by
  apply even_of_odd_moments_eq_zero G hneg (fun a => mult x a - mult y a)
  intro j hj ho
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← sum_pow_eq_sum_mult G x hx j, ← sum_pow_eq_sum_mult G y hy j, h j ho hj]
  ring

/-- **Antipodal balance ⟹ odd system** (characteristic `≠ 2`): if `m_x - m_y` is even on
`G = -G`, then every odd power sum of `x` equals that of `y`. -/
theorem odd_powerSums_eq_of_mult_antipodal {s : ℕ} (G : Finset F) (hneg : ∀ x ∈ G, -x ∈ G)
    (h2 : (2 : F) ≠ 0) (x y : Fin s → F) (hx : ∀ i, x i ∈ G) (hy : ∀ i, y i ∈ G)
    (h : ∀ a ∈ G, mult x (-a) - mult y (-a) = mult x a - mult y a) (j : ℕ) (hj : Odd j) :
    ∑ i, x i ^ j = ∑ i, y i ^ j := by
  rw [sum_pow_eq_sum_mult G x hx j, sum_pow_eq_sum_mult G y hy j]
  have hS : ∑ a ∈ G, (mult x a - mult y a) * a ^ j
      = -∑ a ∈ G, (mult x a - mult y a) * a ^ j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun a => -a) (fun a => -a) hneg hneg (by simp) (by simp) ?_
    intro a ha
    rw [h a ha, hj.neg_pow]
    ring
  have hzero : ∑ a ∈ G, (mult x a - mult y a) * a ^ j = 0 := by
    have h3 : (2 : F) * ∑ a ∈ G, (mult x a - mult y a) * a ^ j = 0 := by
      linear_combination hS
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 h2
    · exact h4
  simp only [sub_mul, Finset.sum_sub_distrib] at hzero
  exact sub_eq_zero.mp hzero

/-- Natural-number form of the closure: when the length `s` is below the characteristic `p`,
equal power sums of order `1 ≤ j < |G|` force equal multiplicities, i.e. `y` is a rearrangement
of `x`. -/
theorem card_filter_eq_of_powerSums_eq {s p : ℕ} [CharP F p] (hs : s < p) (G : Finset F)
    (x y : Fin s → F) (hx : ∀ i, x i ∈ G) (hy : ∀ i, y i ∈ G)
    (h : ∀ j, 1 ≤ j → j < G.card → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    ∀ a ∈ G, (Finset.univ.filter fun i => x i = a).card
      = (Finset.univ.filter fun i => y i = a).card := by
  intro a ha
  have hm := mult_eq_of_powerSums_eq G x y hx hy h a ha
  unfold mult at hm
  rw [Finset.sum_boole, Finset.sum_boole] at hm
  have hmod := (CharP.natCast_eq_natCast F p).mp hm
  have b1 : (Finset.univ.filter fun i => x i = a).card ≤ s := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin s)) (fun i => x i = a)
  have b2 : (Finset.univ.filter fun i => y i = a).card ≤ s := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin s)) (fun i => y i = a)
  exact Nat.ModEq.eq_of_lt_of_lt hmod (lt_of_le_of_lt b1 hs) (lt_of_le_of_lt b2 hs)

end Vandermonde

/-! ### Stabilization of the count -/

section Stabilize

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **The Vinogradov system on `G` stabilizes at degree `|G| - 1`.**  Every degree set containing
`{1, …, |G| - 1}` has the same solution set as `{1, …, |G| - 1}` itself. -/
theorem vinoSol_eq_of_Icc_subset (G : Finset F) (D : Finset ℕ) (s : ℕ)
    (hD : Finset.Icc 1 (G.card - 1) ⊆ D) :
    vinoSol G D s = vinoSol G (Finset.Icc 1 (G.card - 1)) s := by
  ext xy
  unfold vinoSol
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun j hj => h j (hD hj)⟩
  · rintro ⟨⟨hx, hy⟩, h⟩
    refine ⟨⟨hx, hy⟩, fun j _ => ?_⟩
    have hmult := mult_eq_of_powerSums_eq G xy.1 xy.2 hx hy (fun j h1 hlt => by
      have := h j (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
      simpa [powerSum] using this)
    simpa [powerSum] using powerSums_eq_of_mult_eq G xy.1 xy.2 hx hy hmult j

/-- Counting form of the stabilization. -/
theorem vinoCount_eq_of_Icc_subset (G : Finset F) (D : Finset ℕ) (s : ℕ)
    (hD : Finset.Icc 1 (G.card - 1) ⊆ D) :
    vinoCount G D s = vinoCount G (Finset.Icc 1 (G.card - 1)) s := by
  unfold vinoCount
  rw [vinoSol_eq_of_Icc_subset G D s hD]

end Stabilize

end ArkLib.ProximityGap.Frontier.S16L08VinogradovSubgroupSystems

section AxiomAudit

open ArkLib.ProximityGap.Frontier.S16L08VinogradovSubgroupSystems

#print axioms vinoCount_singleton_one
#print axioms vinoCount_le_card_pow_mul
#print axioms rEnergy_le_card_pow_mul_vinoCount
#print axioms lewko_exponent_never_beats_trivial
#print axioms eq_zero_of_moments_eq_zero
#print axioms mult_eq_of_powerSums_eq
#print axioms card_filter_eq_of_powerSums_eq
#print axioms mult_antipodal_of_odd_powerSums_eq
#print axioms odd_powerSums_eq_of_mult_antipodal
#print axioms vinoSol_eq_of_Icc_subset
#print axioms vinoCount_anti
#print axioms even_of_odd_moments_eq_zero
#print axioms vinoCount_eq_of_Icc_subset

end AxiomAudit
