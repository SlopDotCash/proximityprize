import ArkLib.Research.ProximityGap.Frontier.Mu32SaturatedQuartet
import ArkLib.Research.ProximityGap.Frontier.ParametricCubicQuartets

/-!
# Exact Specializations of `ParametricCubicQuartets` to `E32`, `Class 2`, and `Class 3`

Companion module linking `ParametricCubicQuartets.lean` (PR #5225) directly to
`Mu32SaturatedQuartet.lean` (PR #5224) and the `Aff(ℤ/32ℤ)` orbit representatives from the
`μ_128, D = 12, (8,8,8)` census:

1. **`fam1_specializes_to_e32`:** Over **every** field `F` with `w : F` satisfying `w ^ 16 = -1`
   and `(2 : F) ≠ 0` (setting `z = w ^ 2`, `i = z ^ 4 = w ^ 8`, `t = z`), there is an explicit
   invertible `GL₂(F)` target transformation (scale `1 - z ^ 2 ≠ 0`, `det = 1 + z ^ 4 ≠ 0`)
   mapping `Fam1(i, t)` identically in `ℤ[z][X]` onto `E32` (`Mu32SaturatedQuartet`):
   - `(1 - z ^ 2) * fPoly w k = (1 - z ^ 5) * fam1F i t k - (1 + z ^ 4) * fam1G i t k`
   - `(1 - z ^ 2) * gPoly w k = fam1F i t k`
   for all `k : Fin 4` (with `x ↦ x` and `head_perm = id`, preserving all six `edgeSet`s verbatim).
2. **`fam2_class3_edge_sets`:** At `u = w, t = w ^ 2` (`i = w ^ 8`), the six exact edge roots
   of `Fam2(i, t)` are `[(13,29), (0,2), (8,10), (5,21), (1,17), (24,26)]` (exponents of `w`),
   matching `Class 3` **verbatim** (`x ↦ x`, `head_perm = id`).
3. **`fam2_class2_edge_sets`:** At `u = w ^ 2, t = w ^ 4` (`i = w ^ 8`), the six exact edge roots
   of `Fam2(i, t)` are `[(14,30), (0,4), (8,12), (6,22), (2,18), (24,28)]` (all even exponents,
   i.e. `μ_16 (2,2,2)` pullback), mapped bijectively by `m ↦ 5 * m + 8` and `head_perm = (2,1,3,0)`
   onto the `Class 2` census representative `[(2,18), (4,16), (0,20), (14,30), (6,22), (8,28)]`.
-/

namespace ProximityGap.ParametricCubicQuartetsSpecializations

open Polynomial ProximityGap.Mu32SaturatedQuartet ProximityGap.ParametricCubicQuartets

variable {F : Type*} [Field F]

private lemma z_pows {w : F} (hw : w ^ 16 = -1) :
    let z := w ^ 2
    z ^ 8 = -1 ∧ z ^ 9 = -z ∧ z ^ 10 = -z ^ 2 ∧ z ^ 11 = -z ^ 3 ∧
    z ^ 12 = -z ^ 4 ∧ z ^ 13 = -z ^ 5 ∧ z ^ 14 = -z ^ 6 ∧ z ^ 15 = -z ^ 7 ∧
    z ^ 16 = 1 := by
  intro z
  have hz8 : z ^ 8 = -1 := by
    have : z ^ 8 = w ^ 16 := by simp only [z]; ring
    rw [this, hw]
  refine ⟨hz8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc z ^ 9 = z ^ 8 * z := by ring
      _ = -1 * z := by rw [hz8]
      _ = -z := by ring
  · calc z ^ 10 = z ^ 8 * z ^ 2 := by ring
      _ = -1 * z ^ 2 := by rw [hz8]
      _ = -z ^ 2 := by ring
  · calc z ^ 11 = z ^ 8 * z ^ 3 := by ring
      _ = -1 * z ^ 3 := by rw [hz8]
      _ = -z ^ 3 := by ring
  · calc z ^ 12 = z ^ 8 * z ^ 4 := by ring
      _ = -1 * z ^ 4 := by rw [hz8]
      _ = -z ^ 4 := by ring
  · calc z ^ 13 = z ^ 8 * z ^ 5 := by ring
      _ = -1 * z ^ 5 := by rw [hz8]
      _ = -z ^ 5 := by ring
  · calc z ^ 14 = z ^ 8 * z ^ 6 := by ring
      _ = -1 * z ^ 6 := by rw [hz8]
      _ = -z ^ 6 := by ring
  · calc z ^ 15 = z ^ 8 * z ^ 7 := by ring
      _ = -1 * z ^ 7 := by rw [hz8]
      _ = -z ^ 7 := by ring
  · calc z ^ 16 = (z ^ 8) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz8]
      _ = 1 := by ring

private lemma cw_pows {w : F} (hw : w ^ 16 = -1) :
    let cw : F[X] := C w
    cw ^ 16 = -1 ∧ cw ^ 18 = -cw ^ 2 ∧ cw ^ 20 = -cw ^ 4 ∧ cw ^ 22 = -cw ^ 6 ∧
    cw ^ 24 = -cw ^ 8 ∧ cw ^ 26 = -cw ^ 10 ∧ cw ^ 28 = -cw ^ 12 ∧ cw ^ 30 = -cw ^ 14 ∧
    cw ^ 32 = 1 ∧ cw ^ 34 = cw ^ 2 ∧ cw ^ 38 = cw ^ 6 := by
  intro cw
  have h16 : cw ^ 16 = -1 := by
    simpa only [cw, map_pow, map_neg, map_one] using congrArg (C : F →+* F[X]) hw
  have h32 : cw ^ 32 = 1 := by
    calc cw ^ 32 = (cw ^ 16) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h16]
      _ = 1 := by ring
  have step16 : ∀ k : ℕ, cw ^ (16 + k) = -cw ^ k := fun k => by rw [pow_add, h16, neg_one_mul]
  have step32 : ∀ k : ℕ, cw ^ (32 + k) = cw ^ k := fun k => by rw [pow_add, h32, one_mul]
  exact ⟨h16, step16 2, step16 4, step16 6, step16 8, step16 10, step16 12, step16 14,
    h32, step32 2, step32 6⟩

/-- **Exact `GL₂(F)` equivalence `Fam1(w²) ≅ E32`:**
Over every field `F` with `(2 : F) ≠ 0` and `w : F` satisfying `w ^ 16 = -1`, setting
`z = w ^ 2`, `i = z ^ 4`, `t = z`, the target linear map
`M = [[1 - z^5, -(1 + z^4)], [1, 0]]` has nonzero determinant `1 + z ^ 4 ≠ 0`,
nonzero scale `1 - z ^ 2 ≠ 0`, and transforms `Fam1(i, t)` identically into `E32`
for all `k : Fin 4` (with identity domain map `x ↦ x` and identity head permutation). -/
theorem fam1_specializes_to_e32 {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    let z := w ^ 2
    let i := z ^ 4
    (1 - z ^ 2 ≠ 0) ∧
    (1 + z ^ 4 ≠ 0) ∧
    (∀ k : Fin 4,
      C (1 - z ^ 2) * fPoly w k =
        C (1 - z ^ 5) * fam1F i z k - C (1 + z ^ 4) * fam1G i z k ∧
      C (1 - z ^ 2) * gPoly w k = fam1F i z k) := by
  intro z i
  obtain ⟨hz8, _, _, _, _, _, _, _, _⟩ := z_pows hw
  obtain ⟨h16, h18, h20, h22, h24, h26, h28, h30, h32, h34, h38⟩ := cw_pows hw
  have h1pz4 : 1 + z ^ 4 ≠ 0 := fun h => h2 (by
    linear_combination (1 - z ^ 4) * h + hz8)
  have h1mz2 : 1 - z ^ 2 ≠ 0 := fun h => by
    have hz4 : z ^ 4 = 1 := by linear_combination -(1 + z ^ 2) * h
    exact h1pz4 (by
      have hz8' : (z ^ 4) ^ 2 = 1 := by rw [hz4]; ring
      have : (-1 : F) = 1 := by
        calc (-1 : F) = z ^ 8 := hz8.symm
          _ = (z ^ 4) ^ 2 := by ring
          _ = 1 := hz8'
      exact absurd this (by intro h'; exact h2 (by linear_combination -h')))
  refine ⟨h1mz2, h1pz4, ?_⟩
  intro k
  fin_cases k
  · constructor <;> simp [fPoly, gPoly, fam1F, fam1G]
  · constructor <;>
      (simp only [fPoly, gPoly, fam1F, fam1G, Mu32SaturatedQuartet.z, z, i,
         map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
       ring_nf
       simp only [h16, h18, h20, h22, h24, h26, h28, h30, h32]
       ring)
  · constructor
    · simp only [fPoly, fam1F, fam1G, Mu32SaturatedQuartet.z, z, i,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
      ring_nf
      simp only [h16, h18, h20, h22, h24]
      ring
    · simp only [gPoly, fam1F, Mu32SaturatedQuartet.z, z, i,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one]
      ring_nf
  · constructor <;>
      (simp only [fPoly, gPoly, fam1F, fam1G, Mu32SaturatedQuartet.z, z, i,
         map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
       ring_nf
       simp only [h16, h18, h20, h22, h24, h26, h28, h30, h32, h34, h38]
       ring)

/-- **`Fam2(w, w²)` edge exponent bijection onto `Class 3` verbatim**
(`[(13,29), (0,2), (8,10), (5,21), (1,17), (24,26)]` mod `32`, `x ↦ x`, `head_perm = id`). -/
theorem fam2_class3_edge_sets {w : F} (hw : w ^ 16 = -1) :
    let i := w ^ 8
    let t := w ^ 2
    let e : ZMod 32 → F := fun m => w ^ m.val
    (∀ m : ZMod 32, m ∈ ({13, 29} : Finset (ZMod 32)) → e m ^ 2 = -i * t) ∧
    (∀ m : ZMod 32, m ∈ ({0, 2} : Finset (ZMod 32)) → e m = 1 ∨ e m = t) ∧
    (∀ m : ZMod 32, m ∈ ({8, 10} : Finset (ZMod 32)) → e m = i ∨ e m = i * t) ∧
    (∀ m : ZMod 32, m ∈ ({5, 21} : Finset (ZMod 32)) → e m ^ 2 = i * t) ∧
    (∀ m : ZMod 32, m ∈ ({1, 17} : Finset (ZMod 32)) → e m ^ 2 = t) ∧
    (∀ m : ZMod 32, m ∈ ({24, 26} : Finset (ZMod 32)) → e m = -i ∨ e m = -i * t) := by
  intro i t e
  have hw24 : w ^ 24 = -w ^ 8 := by
    calc w ^ 24 = w ^ 16 * w ^ 8 := by ring
      _ = -1 * w ^ 8 := by rw [hw]
      _ = -w ^ 8 := by ring
  have hw26 : w ^ 26 = -w ^ 10 := by
    calc w ^ 26 = w ^ 16 * w ^ 10 := by ring
      _ = -1 * w ^ 10 := by rw [hw]
      _ = -w ^ 10 := by ring
  have hw34 : w ^ 34 = w ^ 2 := by
    calc w ^ 34 = (w ^ 16) ^ 2 * w ^ 2 := by ring
      _ = (-1) ^ 2 * w ^ 2 := by rw [hw]
      _ = w ^ 2 := by ring
  have hw42 : w ^ 42 = w ^ 10 := by
    calc w ^ 42 = (w ^ 16) ^ 2 * w ^ 10 := by ring
      _ = (-1) ^ 2 * w ^ 10 := by rw [hw]
      _ = w ^ 10 := by ring
  have hw58 : w ^ 58 = -w ^ 10 := by
    calc w ^ 58 = (w ^ 16) ^ 3 * w ^ 10 := by ring
      _ = (-1) ^ 3 * w ^ 10 := by rw [hw]
      _ = -w ^ 10 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm; fin_cases hm <;> dsimp only [e, i, t]
    · rw [show ((13 : ZMod 32).val) = 13 by decide, ← pow_mul]; norm_num; rw [hw26]; ring
    · rw [show ((29 : ZMod 32).val) = 29 by decide, ← pow_mul]; norm_num; rw [hw58]; ring
  · intro m hm; fin_cases hm <;> dsimp only [e, t]
    · left; rw [show ((0 : ZMod 32).val) = 0 by decide]; simp
    · right; rw [show ((2 : ZMod 32).val) = 2 by decide]
  · intro m hm; fin_cases hm <;> dsimp only [e, i, t]
    · left; rw [show ((8 : ZMod 32).val) = 8 by decide]
    · right; rw [show ((10 : ZMod 32).val) = 10 by decide]; ring
  · intro m hm; fin_cases hm <;> dsimp only [e, i, t]
    · rw [show ((5 : ZMod 32).val) = 5 by decide, ← pow_mul]; norm_num; ring
    · rw [show ((21 : ZMod 32).val) = 21 by decide, ← pow_mul]; norm_num; rw [hw42]; ring
  · intro m hm; fin_cases hm <;> dsimp only [e, t]
    · rw [show ((1 : ZMod 32).val) = 1 by decide]; ring
    · rw [show ((17 : ZMod 32).val) = 17 by decide, ← pow_mul]; norm_num; exact hw34
  · intro m hm; fin_cases hm <;> dsimp only [e, i, t]
    · left; rw [show ((24 : ZMod 32).val) = 24 by decide]; exact hw24
    · right; rw [show ((26 : ZMod 32).val) = 26 by decide]; rw [hw26]; ring

/-- **`Fam2(w², w⁴)` (`μ₁₆ (2,2,2)`) edge exponents match `Class 2` via `m ↦ 5m + 8`**
and `head_perm = (2, 1, 3, 0)` onto `[(2,18), (4,16), (0,20), (14,30), (6,22), (8,28)]`. -/
theorem fam2_class2_edge_sets {w : F} (hw : w ^ 16 = -1) :
    let i := w ^ 8
    let t := w ^ 4
    let e : ZMod 32 → F := fun m => w ^ m.val
    (∀ m : ZMod 32, m ∈ ({14, 30} : Finset (ZMod 32)) → e m ^ 2 = -i * t) ∧
    (∀ m : ZMod 32, m ∈ ({0, 4} : Finset (ZMod 32)) → e m = 1 ∨ e m = t) ∧
    (∀ m : ZMod 32, m ∈ ({8, 12} : Finset (ZMod 32)) → e m = i ∨ e m = i * t) ∧
    (∀ m : ZMod 32, m ∈ ({6, 22} : Finset (ZMod 32)) → e m ^ 2 = i * t) ∧
    (∀ m : ZMod 32, m ∈ ({2, 18} : Finset (ZMod 32)) → e m ^ 2 = t) ∧
    (∀ m : ZMod 32, m ∈ ({24, 28} : Finset (ZMod 32)) → e m = -i ∨ e m = -i * t) ∧
    (Finset.image (fun m : ZMod 32 => 5 * m + 8) {14, 30} = {14, 30} ∧
     Finset.image (fun m : ZMod 32 => 5 * m + 8) {0, 4} = {8, 28} ∧
     Finset.image (fun m : ZMod 32 => 5 * m + 8) {8, 12} = {4, 16} ∧
     Finset.image (fun m : ZMod 32 => 5 * m + 8) {6, 22} = {6, 22} ∧
     Finset.image (fun m : ZMod 32 => 5 * m + 8) {2, 18} = {2, 18} ∧
     Finset.image (fun m : ZMod 32 => 5 * m + 8) {24, 28} = {0, 20}) := by
  intro i t e
  have hw24 : w ^ 24 = -w ^ 8 := by
    calc w ^ 24 = w ^ 16 * w ^ 8 := by ring
      _ = -1 * w ^ 8 := by rw [hw]
      _ = -w ^ 8 := by ring
  have hw28 : w ^ 28 = -w ^ 12 := by
    calc w ^ 28 = w ^ 16 * w ^ 12 := by ring
      _ = -1 * w ^ 12 := by rw [hw]
      _ = -w ^ 12 := by ring
  have hw36 : w ^ 36 = w ^ 4 := by
    calc w ^ 36 = (w ^ 16) ^ 2 * w ^ 4 := by ring
      _ = (-1) ^ 2 * w ^ 4 := by rw [hw]
      _ = w ^ 4 := by ring
  have hw44 : w ^ 44 = w ^ 12 := by
    calc w ^ 44 = (w ^ 16) ^ 2 * w ^ 12 := by ring
      _ = (-1) ^ 2 * w ^ 12 := by rw [hw]
      _ = w ^ 12 := by ring
  have hw60 : w ^ 60 = -w ^ 12 := by
    calc w ^ 60 = (w ^ 16) ^ 3 * w ^ 12 := by ring
      _ = (-1) ^ 3 * w ^ 12 := by rw [hw]
      _ = -w ^ 12 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm; fin_cases hm <;> dsimp only [e, i, t]
    · rw [show ((14 : ZMod 32).val) = 14 by decide, ← pow_mul]; norm_num; rw [hw28]; ring
    · rw [show ((30 : ZMod 32).val) = 30 by decide, ← pow_mul]; norm_num; rw [hw60]; ring
  · intro m hm; fin_cases hm <;> dsimp only [e, t]
    · left; rw [show ((0 : ZMod 32).val) = 0 by decide]; simp
    · right; rw [show ((4 : ZMod 32).val) = 4 by decide]
  · intro m hm; fin_cases hm <;> dsimp only [e, i, t]
    · left; rw [show ((8 : ZMod 32).val) = 8 by decide]
    · right; rw [show ((12 : ZMod 32).val) = 12 by decide]; ring
  · intro m hm; fin_cases hm <;> dsimp only [e, i, t]
    · rw [show ((6 : ZMod 32).val) = 6 by decide, ← pow_mul]; norm_num; ring
    · rw [show ((22 : ZMod 32).val) = 22 by decide, ← pow_mul]; norm_num; rw [hw44]; ring
  · intro m hm; fin_cases hm <;> dsimp only [e, t]
    · rw [show ((2 : ZMod 32).val) = 2 by decide]; ring
    · rw [show ((18 : ZMod 32).val) = 18 by decide, ← pow_mul]; norm_num; exact hw36
  · intro m hm; fin_cases hm <;> dsimp only [e, i, t]
    · left; rw [show ((24 : ZMod 32).val) = 24 by decide]; exact hw24
    · right; rw [show ((28 : ZMod 32).val) = 28 by decide]; rw [hw28]; ring
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms ProximityGap.ParametricCubicQuartetsSpecializations.fam1_specializes_to_e32
#print axioms ProximityGap.ParametricCubicQuartetsSpecializations.fam2_class3_edge_sets
#print axioms ProximityGap.ParametricCubicQuartetsSpecializations.fam2_class2_edge_sets

end ProximityGap.ParametricCubicQuartetsSpecializations
