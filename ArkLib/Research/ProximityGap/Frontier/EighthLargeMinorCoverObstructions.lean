/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-! # Sharp Face-Cost and Linear-Twist Obstructions for Large Eighth-Rate Projective Minor Covers

At `n = 2^30`, `k = 2^27`, `d = 2^27 - 1 = 134,217,727`, and `e = 5k = 671,088,640` (`0 ≤ s ≤ 4`),
the written argument of `docs/research/proximity-gap/eighth-quartet-minor-covers.md` (whose
counting, integer descent and finite list of degrees are checked in
`EighthQuartetMinorCovers.lean`) reduces all non-dihedral proper rational right factors `f = g ∘ φ`
of the projective triangle-minor map to 14 large pairs `(q, m)` (`a = d mod q ∈ {1, 2, 3, 4}`,
`q * m + 2a = 2d`, `q ≥ 3,273,603 > 5s`), with `M = 2m` simple downstairs double-head fibers `Y`
and total missing/ramified points `Δ = 2mq - |φ⁻¹(Y) ∩ H| ≤ 18`.

By Cramer's rule, the `2 × 3` homogeneous head-difference matrix factors as
`V(X, Z) = L(X, Z) · M'(X, Z) · R(φ(X, Z))`, where `L` is the scalar gcd of the `2 × 2` twist
matrix `M` (`deg L = k ≤ a`), `M'` has degree `a' = a - k` with `M'(p) ≠ 0` everywhere on `ℙ¹`,
and `R` is the primitive downstairs `2 × 3` syzygy matrix of degree `t = m / 2`.

## Scope of the formalization

This module checks the integer and finite-combinatorial steps of that written argument. It
imports only `Mathlib.Tactic` and defines no cover, matrix, curve or code; no theorem here
mentions `ReedSolomon.code`, `epsMCA` or `mcaDeltaStar`. The geometric facts quoted below (the
Cramer factorization, `M'(p) ≠ 0`, the degree sums of `L` and `det M'`, the local legality
constraints, `k ≤ a - 1`, the fibre bounds of the direction maps, `|S₁| ≤ d + 10`, `|Bad| ≤ 6`,
the exceptional-label bound `3,143,679` and the residual allowance `110,297`) enter every theorem
as hypotheses and are justified only in
`docs/research/proximity-gap/eighth-large-minor-covers.md`. Each item below therefore reads
"granting the written model, the numbers force ...".

The certificates are:

1. **Sharp local & global face-cost inequality (`local_minor_cover_cost`,
   `global_large_minor_cover_bound`)**: using `M'(p) ≠ 0` and simple downstairs zeros of
   `{f₀, f₁, f₂, f₃}`, every `p ∈ ℙ¹` satisfies
   `2 ℓ_p + 2 μ_p + 2 δ_p + 2 extraMu_p + 6 repEll_p + 2 locOnY_p + 2 exc_p ≤ total_p`,
   summing globally to
   `2 a - k + x₀ + Δ + ∑ extraMu + 3 ∑ repEll + ∑ locOnY ≤ s`.
2. **Immediate exclusions across the 14 large covers (`large_minor_cover_exclusions`)**:
   since `k = a` (`a' = 0`) makes `M'` constant and factors the primitive 6-tuple of differences
   through `φ` of degree `q ≥ 3,273,603 ≥ 3` (which the written argument excludes by reduction to
   `CarbonMCAP2EighthCovers.no_cover_deg_ge_three`, a module not imported here), the theorem
   takes `k ≤ a - 1` as a hypothesis, forcing:
   - **`a + 1 ≤ s`**, eliminating (in the written model) **all 14 large covers** at `s = 0`
     (`(1,1,1,1)`) and `s = 1` (`(1,1,1,2)`), and eliminating **all 3 `a = 4` covers**
     (`(3273603, 82)`, `(44739241, 6)`, `(134217723, 2)`) across **all** `0 ≤ s ≤ 4`.
   - **`Δ ≤ s - (2a - k) ≤ 2`** (a `9×` tightening from `Δ ≤ 18`), with **`Δ = 0`**
     (100% complete unramified splitting of all `2m` fibers inside `H = μ_{2^30}`), simple roots
     of `det M'` all inside `H`, and simple roots of `L` all inside `H \ φ⁻¹(Y)` whenever
     `2a - k = s` (all `a = 3` covers, all `a = 2, s = 3` covers, `a = 2, k = 0, s = 4`, and
     all `a = 1, s = 2` covers).
   - **`a' = deg M' ∈ {1, 2}`**, with `a' = 2` restricted solely to `(s = 4, a = 2, k = 0)`.
3. **Complete exclusion of linear-twist `m = 2` (`t = 1`) covers at `s ∈ {3, 4}` and non-dihedral
   `m = 2` covers (`m2_linear_twist_exclusion`, `m2_nondihedral_overlap_exclusion`)**:
   at `t = 1` (`m = 2`), the 4 marked downstairs points form a unique 2-regular 4-cycle on the
   4 heads, so the deficient head's two adjacent cycle edges have degree-`≤ a'` direction maps.
   For `a' = 1`, injectivity forces `(q_head - 2) |M₃| ≤ |S₁| + |Bad|`, eliminating
   **`(134217724, 2)` completely across all `0 ≤ s ≤ 4`** and every `a' = 1` branch of
   `(134217725, 2)` and `(134217726, 2)` at `s ∈ {3, 4}` with `≥ 66.9M` labels of slack.
   Combined with `MobiusSubgroupBound` (`≤ 3,143,679` graph hits), every non-dihedral branch
   of `s = 2, a = 1, a' = 1` and `s = 4, a = 2, k = 0, a' = 2` at `m = 2` is also eliminated
   with `≥ 63.8M` labels of slack.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.EighthLargeMinorCoverObstructions

open Finset

abbrev n : ℕ := 1073741824
abbrev kDim : ℕ := 134217728
abbrev d : ℕ := 134217727
abbrev budget : ℕ := 2147483648
abbrev res4Core : ℕ := 110297

/-! ## Section 1: Sharp local and global face-cost inequality -/

/-- Exact total vanishing order of the four face determinants `T_j = det(M) · (f_j ∘ φ)` at `p`,
where `det M = L² · det M'` has order `2 ℓ + μ` and `Y` consists of `2m` simple pair-zeros. -/
def faceTotal (inY : Bool) (ℓ μ e : ℕ) : ℕ :=
  8 * ℓ + 4 * μ + if inY then 2 * e else 0

/-- Physical core-incidence excess `(w - 1)_+` at a point `p` (`0` off `H`). -/
def ownerExcess (inH : Bool) (w : ℕ) : ℕ :=
  if inH then w - 1 else 0

/-- Local fiber-splitting defect contributed by `p` to `Δ = 2 m q - |φ⁻¹(Y) ∩ H|`. -/
def fiberDefect (inH inY : Bool) (e : ℕ) : ℕ :=
  if inY then (if inH then e - 1 else e) else 0

/-- Extra determinant-root penalty: `μ` if `p ∉ H`, or `(μ - 1)_+` if `p ∈ H` (repeated root). -/
def extraDetCost (inH : Bool) (μ : ℕ) : ℕ :=
  if inH then μ - 1 else μ

/-- Repeated locator-root penalty `(ℓ - 1)_+`. -/
def repLocCost (ℓ : ℕ) : ℕ := ℓ - 1

/-- Indicator that a locator root `ℓ ≥ 1` lands on a marked fiber `φ(p) ∈ Y`. -/
def locOnMarked (inY : Bool) (ℓ : ℕ) : ℕ :=
  if 1 ≤ ℓ ∧ inY then 1 else 0

/-- **Sharp local face-cost inequality**: at every point `p ∈ ℙ¹`, under the algebraic legality
constraints forced by `M'(p) ≠ 0` and simple pair-zeros on `Y`, the four-face order excess above
`2 * exc_p + 2 * δ_p` pays at least `2 ℓ + 2 μ + 2 extraDetCost + 6 repLocCost + 2 locOnMarked`. -/
theorem local_minor_cover_cost (inH inY : Bool) (w ℓ μ e : ℕ)
    (hw4 : w ≤ 4)
    (hoff : inH = false → w = 0)
    (he_pos : inY = true → 1 ≤ e)
    (hno4 : ℓ = 0 → w ≤ 3)
    (hno3 : ℓ = 0 → inY = false → w ≤ 2)
    (hneed2 : ℓ = 0 → inY = false → w = 2 → 1 ≤ μ)
    (hneed3 : ℓ = 0 → inY = true → w = 3 → 1 ≤ μ) :
    2 * ℓ + 2 * μ + 2 * fiberDefect inH inY e + 2 * extraDetCost inH μ +
      6 * repLocCost ℓ + 2 * locOnMarked inY ℓ + 2 * ownerExcess inH w ≤
      faceTotal inY ℓ μ e := by
  cases inH <;> cases inY <;>
    simp only [faceTotal, ownerExcess, fiberDefect, extraDetCost, repLocCost, locOnMarked,
      Bool.false_eq_true, and_false, and_true, ite_false, ite_true] at *
  · have := hoff trivial; omega
  · have := hoff trivial; have := he_pos trivial
    by_cases hℓ1 : 1 ≤ ℓ <;> simp only [hℓ1, ite_true, ite_false] <;> omega
  · by_cases hℓ : ℓ = 0
    · have := hno3 hℓ trivial
      by_cases hw2 : w = 2
      · have := hneed2 hℓ trivial hw2; omega
      · omega
    · omega
  · by_cases hℓ : ℓ = 0
    · have := hno4 hℓ
      have := he_pos trivial
      have hℓ1 : ¬ 1 ≤ ℓ := by omega
      simp only [hℓ1, ite_false]
      by_cases hw3 : w = 3
      · have := hneed3 hℓ trivial hw3; omega
      · omega
    · have := he_pos trivial
      have hℓ1 : 1 ≤ ℓ := by omega
      simp only [hℓ1, ite_true]
      omega

/-- **Global sharp face-cost inequality for any large projective minor cover**: summing
`local_minor_cover_cost` over a finite support `S` carrying all roots of `L`, `det M'`, `φ⁻¹(Y)`,
and `H` yields `2a - k + x₀ + Δ + ∑ extraDet + 3 ∑ repLoc + ∑ locOnMarked ≤ s`. -/
theorem global_large_minor_cover_bound {ι : Type*} (S : Finset ι)
    (inH inY : ι → Bool) (w ℓ μ e : ι → ℕ)
    {d₀ s a k x₀ : ℕ}
    (hka : k ≤ a)
    (hdegL : ∑ p ∈ S, ℓ p = k)
    (hdegM : ∑ p ∈ S, μ p = 2 * (a - k))
    (htotal : ∑ p ∈ S, faceTotal (inY p) (ℓ p) (μ p) (e p) ≤ 8 * d₀)
    (hinc : 4 * d₀ + x₀ ≤ (∑ p ∈ S, ownerExcess (inH p) (w p)) + s)
    (hlegal : ∀ p ∈ S,
      w p ≤ 4 ∧
      (inH p = false → w p = 0) ∧
      (inY p = true → 1 ≤ e p) ∧
      (ℓ p = 0 → w p ≤ 3) ∧
      (ℓ p = 0 → inY p = false → w p ≤ 2) ∧
      (ℓ p = 0 → inY p = false → w p = 2 → 1 ≤ μ p) ∧
      (ℓ p = 0 → inY p = true → w p = 3 → 1 ≤ μ p)) :
    2 * a - k + x₀ + (∑ p ∈ S, fiberDefect (inH p) (inY p) (e p)) +
      (∑ p ∈ S, extraDetCost (inH p) (μ p)) + 3 * (∑ p ∈ S, repLocCost (ℓ p)) +
      (∑ p ∈ S, locOnMarked (inY p) (ℓ p)) ≤ s := by
  have hsum := sum_le_sum fun p hp => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hlegal p hp
    exact local_minor_cover_cost (inH p) (inY p) (w p) (ℓ p) (μ p) (e p) h1 h2 h3 h4 h5 h6 h7
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [hdegL, hdegM] at hsum
  omega

/-! ## Section 2: Immediate exclusions across the 14 large covers (`0 ≤ s ≤ 4`) -/

/-- Exact consequences of `global_large_minor_cover_bound` combined with the hypothesis
`k + 1 ≤ a` (in the written argument `k = a` gives a constant twist `M'` and factors the primitive
6-tuple through a cover of degree `q ≥ 3,273,603 ≥ 3`, which is excluded there by reduction to
`CarbonMCAP2EighthCovers.no_cover_deg_ge_three`; that reduction is not formalized):
1. `a + 1 ≤ s` (killing **all 14** large covers at `s = 0, 1` and **all 3** `a = 4` covers).
2. `Δ ≤ 2` (down from `Δ ≤ 18`), and `a' = a - k ∈ {1, 2}` with `a' = 2` solely at `(s = 4, a = 2, k = 0)`.
3. Exact equality `2a - k = s` forces `x₀ = Δ = extraDet = repLoc = locOnY = 0` (100% complete
   unramified splitting inside `H`, all roots of `det M'` simple and in `H`, all roots of `L`
   simple and in `H \ φ⁻¹(Y)`). -/
theorem large_minor_cover_exclusions {s a k x₀ Δ extraDet repLoc locOnY : ℕ}
    (hs : s ≤ 4) (ha_pos : 1 ≤ a) (hka : k + 1 ≤ a)
    (hbound : 2 * a - k + x₀ + Δ + extraDet + 3 * repLoc + locOnY ≤ s) :
    a + 1 ≤ s ∧
    a ≤ 3 ∧
    2 ≤ s ∧
    Δ ≤ 2 ∧
    (a - k = 1 ∨ (s = 4 ∧ a = 2 ∧ k = 0 ∧ a - k = 2)) ∧
    (2 * a - k = s → x₀ = 0 ∧ Δ = 0 ∧ extraDet = 0 ∧ repLoc = 0 ∧ locOnY = 0) := by
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · omega
  · intro heq; omega

/-- Complete enumeration of the 14 large pairs `(a, q, m)` from `EighthQuartetMinorCovers.lean`
filtered by the sharp obstruction `a + 1 ≤ s`:
- `s = 0, 1`: **0** large covers survive.
- `s = 2`: only the 4 `a = 1` pairs survive (all with `k = 0, a' = 1, Δ = 0`).
- `s = 3`: 7 pairs survive (`a ∈ {1, 2}`, all with `a' = 1`).
- `s = 4`: 11 pairs survive (`a ∈ {1, 2, 3}`, zero `a = 4` pairs). -/
def largePairs : List (ℕ × ℕ × ℕ) :=
  [ (1, 22369621, 12), (1, 44739242, 6), (1, 67108863, 4), (1, 134217726, 2),
    (2, 5368709, 50),  (2, 26843545, 10), (2, 134217725, 2),
    (3, 4329604, 62),  (3, 33554431, 8),  (3, 67108862, 4), (3, 134217724, 2),
    (4, 3273603, 82),  (4, 44739241, 6),  (4, 134217723, 2) ]

theorem surviving_counts_by_slack :
    (largePairs.filter fun p => p.1 + 1 ≤ 0).length = 0 ∧
    (largePairs.filter fun p => p.1 + 1 ≤ 1).length = 0 ∧
    (largePairs.filter fun p => p.1 + 1 ≤ 2).length = 4 ∧
    (largePairs.filter fun p => p.1 + 1 ≤ 3).length = 7 ∧
    (largePairs.filter fun p => p.1 + 1 ≤ 4).length = 11 := by
  decide

/-! ## Section 3: Unique 4-cycle and `m = 2` (`t = 1`) linear/non-dihedral exclusions -/

/-- Any simple 2-regular graph on `Fin 4` (represented by a symmetric irreflexive adjacency
relation `adj`) gives every vertex `v` exactly two distinct neighbors `u₁ ≠ u₂` and one unique
non-neighbor `opp ≠ v`, i.e., a 4-cycle. -/
theorem two_regular_fin4_is_four_cycle (adj : Fin 4 → Fin 4 → Bool)
    (hirr : ∀ x, adj x x = false)
    (hsym : ∀ x y, adj x y = adj y x)
    (hdeg : ∀ x, (univ.filter fun y => adj x y = true).card = 2)
    (v : Fin 4) :
    ∃ u₁ u₂ opp : Fin 4,
      u₁ ≠ u₂ ∧ u₁ ≠ v ∧ u₂ ≠ v ∧ opp ≠ v ∧ opp ≠ u₁ ∧ opp ≠ u₂ ∧
      adj v u₁ = true ∧ adj v u₂ = true ∧ adj v opp = false ∧
      adj opp u₁ = true ∧ adj opp u₂ = true := by
  obtain ⟨u₁, u₂, h12, hN⟩ := Finset.card_eq_two.mp (hdeg v)
  have hu1 : adj v u₁ = true := by
    have : u₁ ∈ univ.filter (fun y => adj v y = true) := by rw [hN]; simp
    exact (mem_filter.mp this).2
  have hu2 : adj v u₂ = true := by
    have : u₂ ∈ univ.filter (fun y => adj v y = true) := by rw [hN]; simp
    exact (mem_filter.mp this).2
  have hu1v : u₁ ≠ v := by intro h; subst h; rw [hirr] at hu1; exact Bool.noConfusion hu1
  have hu2v : u₂ ≠ v := by intro h; subst h; rw [hirr] at hu2; exact Bool.noConfusion hu2
  have hrem_card : (univ \ ({v, u₁, u₂} : Finset (Fin 4))).card = 1 := by
    have h3 : ({v, u₁, u₂} : Finset (Fin 4)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hu1v.symm, hu2v.symm]),
        card_insert_of_notMem (by simp [h12]), card_singleton]
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, h3]
  obtain ⟨opp, hopp_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hopp_mem : opp ∈ univ \ ({v, u₁, u₂} : Finset (Fin 4)) := by rw [hopp_eq]; simp
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hopp_mem
  obtain ⟨hoppv, hopp1, hopp2⟩ := hopp_mem
  have hv_opp : adj v opp = false := by
    cases h : adj v opp with
    | false => rfl
    | true =>
        have : opp ∈ ({u₁, u₂} : Finset (Fin 4)) := by
          rw [← hN]; exact mem_filter.mpr ⟨mem_univ opp, h⟩
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
  have hopp_sub : (univ.filter fun y => adj opp y = true) ⊆ ({u₁, u₂} : Finset (Fin 4)) := by
    intro y hy
    have hya : adj opp y = true := (mem_filter.mp hy).2
    have hyv : y ≠ v := by
      intro h; subst h; rw [hsym, hv_opp] at hya; exact Bool.noConfusion hya
    have hyo : y ≠ opp := by
      intro h; subst h; rw [hirr] at hya; exact Bool.noConfusion hya
    by_contra hnot
    have hy_in : y ∈ univ \ ({v, u₁, u₂} : Finset (Fin 4)) := by
      simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
      simp only [mem_insert, mem_singleton, not_or] at hnot
      exact ⟨hyv, hnot.1, hnot.2⟩
    rw [hopp_eq, mem_singleton] at hy_in
    exact hyo hy_in
  have h2card : ({u₁, u₂} : Finset (Fin 4)).card = 2 := card_pair h12
  have hopp_eqN : (univ.filter fun y => adj opp y = true) = ({u₁, u₂} : Finset (Fin 4)) :=
    eq_of_subset_of_card_le hopp_sub (by rw [hdeg opp, h2card])
  have ho1 : adj opp u₁ = true := by
    have : u₁ ∈ univ.filter (fun y => adj opp y = true) := by rw [hopp_eqN]; simp
    exact (mem_filter.mp this).2
  have ho2 : adj opp u₂ = true := by
    have : u₂ ∈ univ.filter (fun y => adj opp y = true) := by rw [hopp_eqN]; simp
    exact (mem_filter.mp this).2
  exact ⟨u₁, u₂, opp, h12, hu1v, hu2v, hoppv, hopp1, hopp2, hu1, hu2, hv_opp, ho1, ho2⟩

/-- **Multi-fresh pigeonhole bound under two `≤ r`-to-1 maps**: suppose each label `z ∈ M₃`
requires `qHead` distinct sites in `A ∪ B ∪ S₁ ∪ Bad`, with map `f` taking values in `M₃` on `A`
with fibers of size `≤ rA`, map `g` on `B` with fibers of size `≤ rB`, and arbitrary labels on
`S₁ ∪ Bad`. If `rA + rB < qHead`, then `(qHead - rA - rB) * |M₃| ≤ |S₁| + |Bad|`. -/
theorem multi_fresh_two_map_cap {I F : Type*} [DecidableEq I] [DecidableEq F]
    (M₃ : Finset F) (A B S₁ Bad : Finset I) (lbl : I → F)
    {qHead rA rB : ℕ}
    (hneed : ∀ z ∈ M₃, qHead ≤ ((A ∪ B ∪ S₁ ∪ Bad).filter fun x => lbl x = z).card)
    (hfA : ∀ z ∈ M₃, (A.filter fun x => lbl x = z).card ≤ rA)
    (hfB : ∀ z ∈ M₃, (B.filter fun x => lbl x = z).card ≤ rB) :
    (qHead - rA - rB) * M₃.card ≤ S₁.card + Bad.card := by
  have hper (z : F) (hz : z ∈ M₃) :
      qHead - rA - rB ≤ ((S₁ ∪ Bad).filter fun x => lbl x = z).card := by
    have hn := hneed z hz
    have hA := hfA z hz
    have hB := hfB z hz
    have hsub : (A ∪ B ∪ S₁ ∪ Bad).filter (fun x => lbl x = z) ⊆
        (A.filter fun x => lbl x = z) ∪ (B.filter fun x => lbl x = z) ∪
          ((S₁ ∪ Bad).filter fun x => lbl x = z) := by
      intro x hx
      simp only [mem_filter, mem_union] at hx ⊢
      rcases hx with ⟨(((h | h) | h) | h), hl⟩
      · exact Or.inl (Or.inl ⟨h, hl⟩)
      · exact Or.inl (Or.inr ⟨h, hl⟩)
      · exact Or.inr ⟨Or.inl h, hl⟩
      · exact Or.inr ⟨Or.inr h, hl⟩
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    have hcard2 := card_union_le (A.filter fun x => lbl x = z) (B.filter fun x => lbl x = z)
    omega
  have hsum := sum_le_sum hper
  rw [sum_const, smul_eq_mul, mul_comm] at hsum
  have hdisj : (∑ z ∈ M₃, ((S₁ ∪ Bad).filter fun x => lbl x = z).card) ≤ (S₁ ∪ Bad).card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.mpr fun z _ => filter_subset _ _)
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)
  exact (hsum.trans hdisj).trans (card_union_le S₁ Bad)

/-- **Budget arithmetic for the written exclusion of `m = 2` (`t = 1`) linear-twist (`a' = 1`)
covers at `s = 3, 4`** (in the written model this removes `(134217724, 2)` across all
`0 ≤ s ≤ 4`, and every `a' = 1` branch of `(134217725, 2)` and `(134217726, 2)` at
`s ∈ {3, 4}`): given the hypotheses `|S₁| ≤ d + 10`, `|Bad| ≤ 6`, head mass `≤ 3 * (5k + 1)`,
`other ≤ 110,297` (the allowance of `EighthCoreMultiplicityWindow`), and the conclusion
`2 * |M₃| ≤ |S₁| + |Bad|` (`s = 3`) or `3 * |M₃| ≤ |S₁| + |Bad|` (`s = 4`) of
`multi_fresh_two_map_cap` with `rA = rB = 1` (injective degree-1 maps `h₃₀, h₃₂`), the total
stays at least `66.9M` (`s = 3`) and `89.3M` (`s = 4`) below `2^31`. -/
theorem m2_linear_twist_exclusion {M₃card S₁card Badcard heads012 other : ℕ}
    (hS₁ : S₁card ≤ d + 10) (hBad : Badcard ≤ 6)
    (h012 : heads012 ≤ 3 * (5 * kDim + 1)) (hother : other ≤ res4Core) :
    (2 * M₃card ≤ S₁card + Badcard →
      heads012 + M₃card + other ≤ 2080485091 ∧ 2080485091 < budget) ∧
    (3 * M₃card ≤ S₁card + Badcard →
      heads012 + M₃card + other ≤ 2058115467 ∧ 2058115467 < budget) := by
  simp only [d, kDim, res4Core, budget] at *
  constructor <;> intro h <;> omega

/-- **Budget arithmetic for the written non-dihedral overlap exclusion of `m = 2` (`t = 1`) covers
at `s = 2` (`a' = 1`) and `s = 4` (`a = 2, k = 0, a' = 2`)**. Hypotheses: an exceptional set `E`
of at most `3,143,679` labels (in the written argument, the labels of `M₃` receiving the maximum
`qHead - 1` hits from `A ∪ B`, via a non-dihedral Möbius overlap `h₃₀(A) ∩ h₃₂(B)` at
`s = 2, a' = 1` or a non-dihedral quadratic Sylvester involution on `h₃₀` at `s = 4, a' = 2`),
and `hrem`: every label in `M₃ \ E` has at least `2` sites in `S₁ ∪ Bad`; together with
`|S₁| ≤ d + 10`, `|Bad| ≤ 6`, head mass `≤ 3 * (5k + 1)` and `other ≤ 110,297`. Then
`2 * |M₃ \ E| ≤ |S₁| + |Bad|`, so `heads012 + |M₃| + other ≤ 2,083,628,770`, which is
**`63,854,878`** below `2^31`. Neither the bound on `E` nor `hrem` is derived here. -/
theorem m2_nondihedral_overlap_exclusion {I F : Type*} [DecidableEq I] [DecidableEq F]
    (M₃ E : Finset F) (S₁ Bad : Finset I) (lbl : I → F)
    {heads012 other : ℕ}
    (hE : E.card ≤ 3143679)
    (hS₁ : S₁.card ≤ d + 10) (hBad : Bad.card ≤ 6)
    (h012 : heads012 ≤ 3 * (5 * kDim + 1)) (hother : other ≤ res4Core)
    (hrem : ∀ z ∈ M₃ \ E, 2 ≤ ((S₁ ∪ Bad).filter fun x => lbl x = z).card) :
    heads012 + M₃.card + other ≤ 2083628770 ∧ 2083628770 < budget := by
  have hsum := sum_le_sum hrem
  rw [sum_const, smul_eq_mul, mul_comm] at hsum
  have hdisj : (∑ z ∈ M₃ \ E, ((S₁ ∪ Bad).filter fun x => lbl x = z).card) ≤ (S₁ ∪ Bad).card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.mpr fun z _ => filter_subset _ _)
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)
  have hcap : 2 * (M₃ \ E).card ≤ S₁.card + Bad.card :=
    (hsum.trans hdisj).trans (card_union_le S₁ Bad)
  have hdiff : M₃.card ≤ (M₃ \ E).card + E.card := by
    have := card_sdiff_add_card_inter M₃ E
    have := card_le_card (inter_subset_right (s₁ := M₃) (s₂ := E))
    omega
  simp only [d, kDim, res4Core, budget] at *
  omega

#print axioms local_minor_cover_cost
#print axioms global_large_minor_cover_bound
#print axioms large_minor_cover_exclusions
#print axioms surviving_counts_by_slack
#print axioms two_regular_fin4_is_four_cycle
#print axioms multi_fresh_two_map_cap
#print axioms m2_linear_twist_exclusion
#print axioms m2_nondihedral_overlap_exclusion

end ArkLib.ProximityGap.Frontier.EighthLargeMinorCoverObstructions
