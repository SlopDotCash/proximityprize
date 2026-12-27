/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Prescribed Paley rectangles on sums of translates (`paley-sums-of-translates.md`)

Standalone Mathlib-only formalization of the additive Sidon ratio bound, the explicit
integer Sidon construction `D = {2 * l * j + (j^2 mod l) : 0 ≤ j < l}`, the extension-field
parabola Sidon proof `{(j, j^2) : j ∈ F_l}`, and the sumset/size identities from
`docs/research/proximity-gap/paley-sums-of-translates.md`:

1. **`sidon_representation_ratio`:** for `t ≥ 1`, over `ℚ`,
   `t ^ 2 / 2 ≤ t ^ 4 / (2 * t ^ 2 - t)`.
2. **`explicit_sidon_D_injective`:** for any odd prime `l`, defining
   `dMap l j = 2 * l * j + j ^ 2 % l`, proves that if `j1, j2, j3, j4 < l`, `j1 ≠ j2`, and
   `(dMap l j1 : ℤ) - dMap l j2 = (dMap l j3 : ℤ) - dMap l j4`, then `j1 = j3 ∧ j2 = j4`.
3. **`extension_field_sidon_parabola`:** for any odd prime `l` and `a, b, c, d : ZMod l` with
   `a ≠ b`, proves `a - b = c - d ∧ a ^ 2 - b ^ 2 = c ^ 2 - d ^ 2 → a = c ∧ b = d`.
4. **`ceiling_split_bound`:** for `1 ≤ n` and `n ≤ N`, `k = (N + n - 1) / n` satisfies
   `N ≤ k * n ∧ k * n ≤ 2 * N`.

This file does NOT formalize the trace/closed-walk pairing count `(2r - 1)!! * n^{r+1}`, Weil's
character-sum bound `(2r - 1) * sqrt p`, block-matrix operator norm subadditivity, the `F_{l^4}`
quadratic-subfield square fact, or `scripts/probes/probe_paley_translate_moments.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleySumsOfTranslates

/-! ### 1. Sidon representation ratio `R ≥ t^2 / 2` -/

theorem sidon_representation_ratio (t : ℚ) (ht : 1 ≤ t) :
    t ^ 2 / 2 ≤ t ^ 4 / (2 * t ^ 2 - t) := by
  have hden : 0 < 2 * t ^ 2 - t := by nlinarith
  rw [div_le_div_iff₀ (by norm_num) hden]
  nlinarith

/-! ### 2. Explicit additive Sidon set `D = {2 * l * j + (j^2 mod l)}` -/

def dMap (l j : ℕ) : ℕ :=
  2 * l * j + j ^ 2 % l

theorem explicit_sidon_D_injective (l : ℕ) (hl : Nat.Prime l) (hodd : Odd l)
    (j1 j2 j3 j4 : ℕ)
    (h1 : j1 < l) (h2 : j2 < l) (h3 : j3 < l) (h4 : j4 < l)
    (hne : j1 ≠ j2)
    (heq : (dMap l j1 : ℤ) - (dMap l j2 : ℤ) = (dMap l j3 : ℤ) - (dMap l j4 : ℤ)) :
    j1 = j3 ∧ j2 = j4 := by
  have : Fact (Nat.Prime l) := ⟨hl⟩
  have hlpos : 0 < l := hl.pos
  let r1 : ℕ := j1 ^ 2 % l
  let r2 : ℕ := j2 ^ 2 % l
  let r3 : ℕ := j3 ^ 2 % l
  let r4 : ℕ := j4 ^ 2 % l
  have hr1 : r1 < l := Nat.mod_lt _ hlpos
  have hr2 : r2 < l := Nat.mod_lt _ hlpos
  have hr3 : r3 < l := Nat.mod_lt _ hlpos
  have hr4 : r4 < l := Nat.mod_lt _ hlpos
  have hdm : ∀ j, (dMap l j : ℤ) = 2 * (l : ℤ) * (j : ℤ) + ((j ^ 2 % l : ℕ) : ℤ) := fun j => by
    unfold dMap; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hdm, hdm, hdm, hdm] at heq
  change 2 * (l : ℤ) * j1 + r1 - (2 * (l : ℤ) * j2 + r2) =
      2 * (l : ℤ) * j3 + r3 - (2 * (l : ℤ) * j4 + r4) at heq
  have hmul : 2 * (l : ℤ) * (((j1 : ℤ) - j2) - ((j3 : ℤ) - j4)) =
      ((r3 : ℤ) - r4) - ((r1 : ℤ) - r2) := by linarith
  have hlo : -2 * (l : ℤ) < ((r3 : ℤ) - r4) - ((r1 : ℤ) - r2) := by omega
  have hhi : ((r3 : ℤ) - r4) - ((r1 : ℤ) - r2) < 2 * (l : ℤ) := by omega
  have hdiff : (j1 : ℤ) - (j2 : ℤ) = (j3 : ℤ) - (j4 : ℤ) := by nlinarith
  have hrem : (r1 : ℤ) - (r2 : ℤ) = (r3 : ℤ) - (r4 : ℤ) := by nlinarith
  have hdiffZ : (j1 : ZMod l) - (j2 : ZMod l) = (j3 : ZMod l) - (j4 : ZMod l) := by
    have := congrArg (fun x : ℤ => (x : ZMod l)) hdiff
    simpa using this
  have hsqZ : (j1 : ZMod l) ^ 2 - (j2 : ZMod l) ^ 2 = (j3 : ZMod l) ^ 2 - (j4 : ZMod l) ^ 2 := by
    have := congrArg (fun x : ℤ => (x : ZMod l)) hrem
    simpa [r1, r2, r3, r4, ZMod.natCast_mod] using this
  have hneZ : (j1 : ZMod l) - (j2 : ZMod l) ≠ 0 := by
    intro h0
    have heqZ : (j1 : ZMod l) = (j2 : ZMod l) := sub_eq_zero.mp h0
    have hv := congrArg ZMod.val heqZ
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact hne hv
  have hfac : ((j1 : ZMod l) - (j2 : ZMod l)) * ((j1 : ZMod l) + (j2 : ZMod l)) =
      ((j1 : ZMod l) - (j2 : ZMod l)) * ((j3 : ZMod l) + (j4 : ZMod l)) := by
    calc ((j1 : ZMod l) - (j2 : ZMod l)) * ((j1 : ZMod l) + (j2 : ZMod l))
        = (j1 : ZMod l) ^ 2 - (j2 : ZMod l) ^ 2 := by ring
      _ = (j3 : ZMod l) ^ 2 - (j4 : ZMod l) ^ 2 := hsqZ
      _ = ((j3 : ZMod l) - (j4 : ZMod l)) * ((j3 : ZMod l) + (j4 : ZMod l)) := by ring
      _ = ((j1 : ZMod l) - (j2 : ZMod l)) * ((j3 : ZMod l) + (j4 : ZMod l)) := by rw [← hdiffZ]
  have hsumZ : (j1 : ZMod l) + (j2 : ZMod l) = (j3 : ZMod l) + (j4 : ZMod l) :=
    mul_left_cancel₀ hneZ hfac
  have h2ne : (2 : ZMod l) ≠ 0 := by
    intro h0
    have hdvd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h0
    have hle : l ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have h2 : l = 2 := by have := hl.two_le; omega
    rcases hodd with ⟨k, hk⟩
    omega
  have hj1Z : (j1 : ZMod l) = (j3 : ZMod l) := by
    have : (2 : ZMod l) * (j1 : ZMod l) = (2 : ZMod l) * (j3 : ZMod l) := by
      linear_combination hdiffZ + hsumZ
    exact mul_left_cancel₀ h2ne this
  have hj2Z : (j2 : ZMod l) = (j4 : ZMod l) := by
    linear_combination hsumZ - hj1Z
  constructor
  · have := congrArg ZMod.val hj1Z
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h3] at this
  · have := congrArg ZMod.val hj2Z
    rwa [ZMod.val_natCast_of_lt h2, ZMod.val_natCast_of_lt h4] at this

/-! ### 3. Extension-field parabola Sidon property -/

theorem extension_field_sidon_parabola (l : ℕ) (hl : Nat.Prime l) (hodd : Odd l)
    (a b c d : ZMod l) (hne : a ≠ b)
    (hdiff : a - b = c - d) (hsq : a ^ 2 - b ^ 2 = c ^ 2 - d ^ 2) :
    a = c ∧ b = d := by
  have : Fact (Nat.Prime l) := ⟨hl⟩
  have hfac : (a - b) * (a + b) = (a - b) * (c + d) := by
    calc (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = c ^ 2 - d ^ 2 := hsq
      _ = (c - d) * (c + d) := by ring
      _ = (a - b) * (c + d) := by rw [← hdiff]
  have hsum : a + b = c + d := mul_left_cancel₀ (sub_ne_zero.mpr hne) hfac
  have h2ne : (2 : ZMod l) ≠ 0 := by
    intro h0
    have hdvd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h0
    have h2 : l = 2 := by have := hl.two_le; have := Nat.le_of_dvd (by norm_num) hdvd; omega
    rcases hodd with ⟨k, hk⟩
    omega
  have ha : a = c := by
    have : (2 : ZMod l) * a = (2 : ZMod l) * c := by linear_combination hdiff + hsum
    exact mul_left_cancel₀ h2ne this
  exact ⟨ha, by linear_combination hsum - ha⟩

/-! ### 4. Ceiling-split bound `k * n ≤ 2 * N` -/

theorem ceiling_split_bound (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    let k : ℕ := (N + n - 1) / n
    N ≤ k * n ∧ k * n ≤ 2 * N := by
  dsimp only
  have h1 : N + n - 1 = (N + n - 1) / n * n + (N + n - 1) % n := (Nat.div_add_mod' _ _).symm
  have hmod : (N + n - 1) % n < n := Nat.mod_lt _ (by omega)
  omega

end ArkLib.Research.ProximityGap.Frontier.PaleySumsOfTranslates
