/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Three scales of simultaneous Sidon thinning (`paley-sidon-thinning.md`)

Standalone Mathlib-only formalization of the exact trivial additive-energy count
`2 * |Y|^2 - |Y|` (and its lower bound on `E(Y)`), the three-scale exponent inequalities, and
the Sidon row-participation ratio bounds from
`docs/research/proximity-gap/paley-sidon-thinning.md`:

1. **`trivial_energy_card_eq`:** for any additive commutative group `G` and finite subset
   `Y : Finset G`, the set of trivial ordered solutions
   `{(x, y, z, w) ∈ Y^4 | (x = z ∧ y = w) ∨ (x = w ∧ y = z)}` has cardinality exactly
   `2 * Y.card ^ 2 - Y.card`, and is contained in `{(x, y, z, w) ∈ Y^4 | x + y = z + w}`
   (so `2 * Y.card ^ 2 - Y.card ≤ E(Y)`).
2. **`sidon_three_scale_exponents`:** for `κ ε : ℝ` with `0 ≤ κ` and `s = 2 - κ`,
   proves the exact exponent comparisons for all three rows:
   - Scale 1 (`α1 = s / 2 - ε`): `4 * α1 - s = 2 * α1 - 2 * ε`,
     `3 * α1 - (1 + s) / 2 ≤ 2 * α1 - ε`,
   - Scale 2 (`α2 = s / 3 - ε`): `2 * s / 3 ≤ (1 + s) / 2`,
     `4 * α2 - s = α2 - 3 * ε`, `3 * α2 - (1 + s) / 2 ≤ α2 - 2 * ε`,
   - Scale 3 (`α3 = s / 4 - ε`): `3 * s / 4 ≤ (1 + s) / 2`, `4 * α3 - s = -4 * ε`,
     `3 * α3 - (1 + s) / 2 ≤ -3 * ε`, `2 * α3 - 1 ≤ -2 * ε`.
3. **`sidon_row_participation_check`:** for `m : ℕ` with `1 ≤ m`, verifies `e_U = (2 * m - 1) / m^2`
   satisfies `1 / m ≤ (2 * m - 1 : ℚ) / m ^ 2 ∧ (2 * m - 1 : ℚ) / m ^ 2 < 2 / m`.

This file does NOT formalize the sampling-without-replacement variance bound, the moment expansion
`E[Z^h] ≪ (1 + μ + m^3 / N)^h`, the disjoint-support Poisson tail `(e * C_1 * μ / r)^r`, or the
torus/projectivity union bounds.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleySidonThinning

/-! ### 1. Exact trivial additive-energy count `2 * |Y|^2 - |Y| ≤ E(Y)` -/

theorem trivial_energy_card_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y : Finset G) :
    let Y4 : Finset ((G × G) × (G × G)) := (Y ×ˢ Y) ×ˢ (Y ×ˢ Y)
    let triv := Y4.filter fun q => (q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨
      (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)
    let sol := Y4.filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2
    triv.card = 2 * Y.card ^ 2 - Y.card ∧ triv.card ≤ sol.card := by
  dsimp only
  let Y4 : Finset ((G × G) × (G × G)) := (Y ×ˢ Y) ×ˢ (Y ×ˢ Y)
  let A := Y4.filter fun q => q.1.1 = q.2.1 ∧ q.1.2 = q.2.2
  let B := Y4.filter fun q => q.1.1 = q.2.2 ∧ q.1.2 = q.2.1
  let triv := Y4.filter fun q => (q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨
    (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)
  let sol := Y4.filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2
  have hunion : triv = A ∪ B := by
    ext q; simp only [triv, A, B, Finset.mem_union, Finset.mem_filter]; tauto
  have hAcard : A.card = Y.card ^ 2 := by
    have : A = (Y ×ˢ Y).image fun p => (p, p) := by
      ext ⟨⟨x, y⟩, ⟨z, w⟩⟩
      simp only [A, Y4, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, _⟩, rfl, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩, rfl, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp [sq]
  have hBcard : B.card = Y.card ^ 2 := by
    have : B = (Y ×ˢ Y).image fun p => (p, (p.2, p.1)) := by
      ext ⟨⟨x, y⟩, ⟨z, w⟩⟩
      simp only [B, Y4, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, _⟩, rfl, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl, rfl, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩, rfl, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp [sq]
  have hABcard : (A ∩ B).card = Y.card := by
    have : A ∩ B = Y.image fun x => ((x, x), (x, x)) := by
      ext ⟨⟨x, y⟩, ⟨z, w⟩⟩
      simp only [A, B, Y4, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hx, _⟩, _⟩, rfl, rfl⟩, ⟨_, h1, _⟩⟩
        subst h1; exact ⟨x, hx, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · rintro ⟨a, ha, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨⟨ha, ha⟩, ⟨ha, ha⟩⟩, rfl, rfl⟩, ⟨⟨⟨ha, ha⟩, ⟨ha, ha⟩⟩, rfl, rfl⟩⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1)]
  have htriv_card : triv.card = 2 * Y.card ^ 2 - Y.card := by
    rw [hunion]
    have hiu := Finset.card_union_add_card_inter A B
    rw [hAcard, hBcard, hABcard] at hiu
    omega
  have hsub : triv ⊆ sol := by
    intro q hq
    simp only [triv, sol, Finset.mem_filter] at hq ⊢
    refine ⟨hq.1, ?_⟩
    rcases hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  exact ⟨htriv_card, Finset.card_le_card hsub⟩

/-! ### 2. Three-scale thinning exponent comparisons -/

theorem sidon_three_scale_exponents (κ ε : ℝ) (hκ0 : 0 ≤ κ) :
    let s : ℝ := 2 - κ
    let α1 : ℝ := s / 2 - ε
    let α2 : ℝ := s / 3 - ε
    let α3 : ℝ := s / 4 - ε
    (4 * α1 - s = 2 * α1 - 2 * ε) ∧
    (3 * α1 - (1 + s) / 2 ≤ 2 * α1 - ε) ∧
    (2 * s / 3 ≤ (1 + s) / 2) ∧
    (4 * α2 - s = α2 - 3 * ε) ∧
    (3 * α2 - (1 + s) / 2 ≤ α2 - 2 * ε) ∧
    (3 * s / 4 ≤ (1 + s) / 2) ∧
    (4 * α3 - s = -4 * ε) ∧
    (3 * α3 - (1 + s) / 2 ≤ -3 * ε) ∧
    (2 * α3 - 1 ≤ -2 * ε) := by
  dsimp only
  refine ⟨by ring, by linarith, by linarith, by ring, by linarith, by linarith,
    by ring, by linarith, by linarith⟩

/-! ### 3. Sidon row-participation ratio bounds -/

theorem sidon_row_participation_check (m : ℕ) (hm : 1 ≤ m) :
    1 / (m : ℚ) ≤ (2 * (m : ℚ) - 1) / (m : ℚ) ^ 2 ∧
    (2 * (m : ℚ) - 1) / (m : ℚ) ^ 2 < 2 / (m : ℚ) := by
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  constructor
  · rw [div_le_div_iff₀ hmpos (sq_pos_of_pos hmpos)]; nlinarith
  · rw [div_lt_div_iff₀ (sq_pos_of_pos hmpos) hmpos]; nlinarith

end ArkLib.Research.ProximityGap.Frontier.PaleySidonThinning
