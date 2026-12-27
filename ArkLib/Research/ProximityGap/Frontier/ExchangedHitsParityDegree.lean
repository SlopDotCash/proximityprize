/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.ExchangeBudget
import Mathlib.Tactic

/-!
# Parity-block derivation of `ExchangeBudget.withinParity` and `ExchangeBudget.degree`

Stacked on `ExchangeBudget.lean` (already on `main`). Formalizes §4 ("Neighbor degrees from the
parity of the outside set", equations `(3)`–`(4)`) of
`docs/research/proximity-gap/exchanged-hits.md` for every half-length `h` divisible by `8`
(setting `g = h / 8`, domain length `n = 2 * h = 16 * g`, covering `n = 64, 128, 256, ...`).

Main results:
1. **`blockLoss_le_pair_loss`:** for any block split `0 ≤ a, b ≤ 4`,
   `blockLoss (a + b) ≤ a * b + 8 * (a - 2) + 8 * (b - 2)`, where
   `blockLoss s = 2 * (s - 2) + 8 * (s - 4) + 2 * (s - 6)` takes values
   `0, 0, 0, 2, 4, 14, 24, 36, 48` on `s = 0, …, 8`.
2. **`sum_blockLoss_ge`:** summing `blockLoss` over any `g` blocks of populations summing to `s`
   gives at least `2 * (s - 2 * g) + 8 * (s - 4 * g) + 2 * (s - 6 * g)`.
3. **`pairParityCap_symm`:** symmetry of the §4 parity cap matrix (`6 / 8 / 7 / 0`) when `0 < h`
   and `8 ∣ h`.
4. **`ordered_sum_same_parity_le`:** for any `s`-subset `S ⊆ range h` (representing one parity
   class `t ↦ 2 * t + p` inside `ℤ / (2 * h)`), the ordered sum of pairwise exchange caps
   (`0` at separation `h`, `7` at odd multiples of `h / 4 = 2 * g`, `8` otherwise) is at most
   `2 * ExchangeBudget.withinParity h s`.
5. **`ordered_sum_parity_cap_le` & `degree_le_exchangeBudget`:** for any outside set
   `E ⊆ range (2 * h)` with `|E| = h - 2` and `r` even exponents, any symmetric pairwise cap
   dominated by `pairParityCap h` has unordered sum at most
   `6 * r * (h - 2 - r) + withinParity h r + withinParity h (h - 2 - r)`; hence if every neighbor
   earns at least `2` units (`4 * deg ≤ ∑ u ∈ E, ∑ v ∈ E.erase u, cap u v`), then
   `deg ≤ ExchangeBudget.degree h r`.

Note: Derives `ExchangeBudget.withinParity` and `ExchangeBudget.degree` from the §4 parity cap
matrix (`6 / 8 / 7 / 0`). Supplying the finite `n = 256` cap matrix inside Lean kernel and
connecting to `RankReview.listAnswer` remain open.
-/

set_option autoImplicit false

namespace ProximityGap.ExchangedHitsParityDegree

open Finset
open ProximityGap.ExchangeBudget
open scoped BigOperators

/-- Loss relative to cap `8` inside one block of `8` same-parity sites (`n / 8` residue class).
Evaluates to `0, 0, 0, 2, 4, 14, 24, 36, 48` on `s = 0, …, 8`. -/
def blockLoss (s : ℕ) : ℕ :=
  2 * (s - 2) + 8 * (s - 4) + 2 * (s - 6)

/-- Exact finite block optimization from `exchanged-hits.md` §4: for `a, b ≤ 4`,
`blockLoss (a + b) ≤ a * b + 8 * (a - 2) + 8 * (b - 2)`. -/
theorem blockLoss_le_pair_loss {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    blockLoss (a + b) ≤ a * b + 8 * (a - 2) + 8 * (b - 2) := by
  interval_cases a <;> interval_cases b <;> decide

private lemma sum_sub_ge {α : Type*} (I : Finset α) (c : α → ℕ) (k : ℕ) :
    (∑ i ∈ I, c i) - k * I.card ≤ ∑ i ∈ I, (c i - k) := by
  have hle : ∑ i ∈ I, c i ≤ ∑ i ∈ I, (c i - k) + k * I.card := by
    calc ∑ i ∈ I, c i
        ≤ ∑ i ∈ I, ((c i - k) + k) := Finset.sum_le_sum fun i _ => by omega
      _ = ∑ i ∈ I, (c i - k) + ∑ _i ∈ I, k := Finset.sum_add_distrib
      _ = ∑ i ∈ I, (c i - k) + k * I.card := by simp [mul_comm]
  exact Nat.sub_le_of_le_add hle

private lemma sum_const_sub {α : Type*} (S : Finset α) (c : ℕ)
    (f : α → ℕ) (hf : ∀ x ∈ S, f x ≤ c) :
    ∑ x ∈ S, (c - f x) = c * S.card - ∑ x ∈ S, f x := by
  have hle : ∑ x ∈ S, f x ≤ c * S.card := by
    calc ∑ x ∈ S, f x ≤ ∑ _x ∈ S, c := Finset.sum_le_sum hf
      _ = c * S.card := by simp [mul_comm]
  have hadd : ∑ x ∈ S, (c - f x) + ∑ x ∈ S, f x = c * S.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ x ∈ S, ((c - f x) + f x)
        = ∑ _x ∈ S, c := Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hf x hx)
      _ = c * S.card := by simp [mul_comm]
  omega

private lemma filter_union_filter_not_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    S.filter p ∪ S.filter (fun x => ¬ p x) = S := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- Summing `blockLoss` over `g` blocks of populations summing to `s` yields at least
`2 * (s - 2 * g) + 8 * (s - 4 * g) + 2 * (s - 6 * g)`. -/
theorem sum_blockLoss_ge {g : ℕ} (c : Fin g → ℕ) :
    let s := ∑ i : Fin g, c i
    2 * (s - 2 * g) + 8 * (s - 4 * g) + 2 * (s - 6 * g) ≤ ∑ i : Fin g, blockLoss (c i) := by
  dsimp only
  have h2 : (∑ i : Fin g, c i) - 2 * g ≤ ∑ i : Fin g, (c i - 2) := by
    simpa [Finset.card_univ, Fintype.card_fin] using sum_sub_ge Finset.univ c 2
  have h4 : (∑ i : Fin g, c i) - 4 * g ≤ ∑ i : Fin g, (c i - 4) := by
    simpa [Finset.card_univ, Fintype.card_fin] using sum_sub_ge Finset.univ c 4
  have h6 : (∑ i : Fin g, c i) - 6 * g ≤ ∑ i : Fin g, (c i - 6) := by
    simpa [Finset.card_univ, Fintype.card_fin] using sum_sub_ge Finset.univ c 6
  unfold blockLoss
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

/-- The §4 parity cap matrix on exponents `u, v` modulo `n = 2 * h` (`g = h / 8`):
`6` across parities, `0` for antipodes (`Δ = h`), `7` for same-parity odd multiples of `n / 8`,
and `8` for all remaining same-parity pairs. -/
def pairParityCap (h u v : ℕ) : ℕ :=
  let g := h / 8
  let d := (v % (2 * h) + 2 * h - u % (2 * h)) % (2 * h)
  if u % 2 ≠ v % 2 then 6
  else if d = h then 0
  else if d = 2 * g ∨ d = 6 * g ∨ d = 10 * g ∨ d = 14 * g then 7
  else 8

/-- Symmetry of `pairParityCap h` whenever `0 < h` and `8 ∣ h`. -/
theorem pairParityCap_symm {h : ℕ} (hpos : 0 < h) (hh : 8 ∣ h) (u v : ℕ) :
    pairParityCap h u v = pairParityCap h v u := by
  unfold pairParityCap
  obtain ⟨g, rfl⟩ := hh
  have hgdiv : 8 * g / 8 = g := Nat.mul_div_cancel_left g (by decide)
  dsimp only
  rw [hgdiv]
  have hgpos : 0 < g := by omega
  by_cases hp : u % 2 = v % 2
  · have hpn : ¬ (u % 2 ≠ v % 2) := not_not.mpr hp
    have hpn' : ¬ (v % 2 ≠ u % 2) := not_not.mpr hp.symm
    simp only [hpn, hpn', ↓reduceIte]
    set a := u % (2 * (8 * g))
    set b := v % (2 * (8 * g))
    have ha : a < 16 * g := by
      have := Nat.mod_lt u (show 0 < 2 * (8 * g) by omega); omega
    have hb : b < 16 * g := by
      have := Nat.mod_lt v (show 0 < 2 * (8 * g) by omega); omega
    have hsum :
        ((b + 2 * (8 * g) - a) % (2 * (8 * g)) = 8 * g ↔
          (a + 2 * (8 * g) - b) % (2 * (8 * g)) = 8 * g) ∧
        (((b + 2 * (8 * g) - a) % (2 * (8 * g)) = 2 * g ∨
          (b + 2 * (8 * g) - a) % (2 * (8 * g)) = 6 * g ∨
          (b + 2 * (8 * g) - a) % (2 * (8 * g)) = 10 * g ∨
          (b + 2 * (8 * g) - a) % (2 * (8 * g)) = 14 * g) ↔
         ((a + 2 * (8 * g) - b) % (2 * (8 * g)) = 2 * g ∨
          (a + 2 * (8 * g) - b) % (2 * (8 * g)) = 6 * g ∨
          (a + 2 * (8 * g) - b) % (2 * (8 * g)) = 10 * g ∨
          (a + 2 * (8 * g) - b) % (2 * (8 * g)) = 14 * g)) := by
      by_cases hle : a ≤ b
      · have hd1 : (b + 2 * (8 * g) - a) % (2 * (8 * g)) = b - a := by
          rw [show b + 2 * (8 * g) - a = (b - a) + 2 * (8 * g) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        by_cases heq : a = b
        · rw [heq, show b + 2 * (8 * g) - b = 2 * (8 * g) by omega, Nat.mod_self]; omega
        · have hd2 : (a + 2 * (8 * g) - b) % (2 * (8 * g)) = 16 * g - (b - a) := by
            rw [show a + 2 * (8 * g) - b = 16 * g - (b - a) by omega,
              Nat.mod_eq_of_lt (by omega)]
          rw [hd1, hd2]; omega
      · have hlt : b < a := Nat.lt_of_not_ge hle
        have hd1 : (b + 2 * (8 * g) - a) % (2 * (8 * g)) = 16 * g - (a - b) := by
          rw [show b + 2 * (8 * g) - a = 16 * g - (a - b) by omega,
            Nat.mod_eq_of_lt (by omega)]
        have hd2 : (a + 2 * (8 * g) - b) % (2 * (8 * g)) = a - b := by
          rw [show a + 2 * (8 * g) - b = (a - b) + 2 * (8 * g) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hd1, hd2]; omega
    by_cases h1 : (b + 2 * (8 * g) - a) % (2 * (8 * g)) = 8 * g
    · rw [ite_eq_left h1, ite_eq_left (hsum.1.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hsum.1.mpr h1)]
      by_cases h2 : (b + 2 * (8 * g) - a) % (2 * (8 * g)) = 2 * g ∨
          (b + 2 * (8 * g) - a) % (2 * (8 * g)) = 6 * g ∨
          (b + 2 * (8 * g) - a) % (2 * (8 * g)) = 10 * g ∨
          (b + 2 * (8 * g) - a) % (2 * (8 * g)) = 14 * g
      · rw [ite_eq_left h2, ite_eq_left (hsum.2.mp h2)]
      · rw [ite_eq_right h2, ite_eq_right (mt hsum.2.mpr h2)]
  · have hp' : v % 2 ≠ u % 2 := fun h => hp h.symm
    simp only [hp, hp', ne_eq, not_false_eq_true, ↓reduceIte]

private def sameParityLoss (g t₁ t₂ : ℕ) : ℕ :=
  let h := 8 * g
  let d := (t₂ + h - t₁) % h
  if d = 4 * g then 8
  else if d = g ∨ d = 3 * g ∨ d = 5 * g ∨ d = 7 * g then 1
  else 0

private lemma pairParityCap_same_parity_eq (g p t₁ t₂ : ℕ) (hp : p < 2)
    (ht₁ : t₁ < 8 * g) (ht₂ : t₂ < 8 * g) :
    pairParityCap (8 * g) (2 * t₁ + p) (2 * t₂ + p) = 8 - sameParityLoss g t₁ t₂ := by
  unfold pairParityCap sameParityLoss
  have hg : 8 * g / 8 = g := Nat.mul_div_cancel_left g (by decide)
  have hmod1 : (2 * t₁ + p) % 2 = p := by omega
  have hmod2 : (2 * t₂ + p) % 2 = p := by omega
  have hm1 : (2 * t₁ + p) % (2 * (8 * g)) = 2 * t₁ + p := Nat.mod_eq_of_lt (by omega)
  have hm2 : (2 * t₂ + p) % (2 * (8 * g)) = 2 * t₂ + p := Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [hg, hmod1, hmod2, ite_eq_right (fun h => h rfl), hm1, hm2]
  have hd_eq : (2 * t₂ + p + 2 * (8 * g) - (2 * t₁ + p)) % (2 * (8 * g)) =
      2 * ((t₂ + 8 * g - t₁) % (8 * g)) := by
    have : 2 * t₂ + p + 2 * (8 * g) - (2 * t₁ + p) = 2 * (t₂ + 8 * g - t₁) := by omega
    rw [this, Nat.mul_mod_mul_left]
  rw [hd_eq]
  set d := (t₂ + 8 * g - t₁) % (8 * g)
  by_cases h4 : d = 4 * g
  · rw [h4, ite_eq_left (by ring), ite_eq_left rfl]
  · have h4' : 2 * d ≠ 8 * g := by omega
    rw [ite_eq_right h4', ite_eq_right h4]
    by_cases ho : d = g ∨ d = 3 * g ∨ d = 5 * g ∨ d = 7 * g
    · have ho' : 2 * d = 2 * g ∨ 2 * d = 6 * g ∨ 2 * d = 10 * g ∨ 2 * d = 14 * g := by omega
      rw [ite_eq_left ho', ite_eq_left ho]
    · have ho' : ¬ (2 * d = 2 * g ∨ 2 * d = 6 * g ∨ 2 * d = 10 * g ∨ 2 * d = 14 * g) := by omega
      rw [ite_eq_right ho', ite_eq_right ho]

private lemma antipodal_ordered_ge (g : ℕ) (hg : 0 < g) (b : ℕ) (hb : b < 2 * g)
    (A : Finset ℕ) (hA : A ⊆ {b, b + 2 * g, b + 4 * g, b + 6 * g}) :
    2 * (A.card - 2) ≤
      ∑ x ∈ A, (A.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card := by
  let p0 : Finset ℕ := {b, b + 4 * g}
  let p1 : Finset ℕ := {b + 2 * g, b + 6 * g}
  have hdisj : Disjoint p0 p1 := by
    simp only [p0, p1, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hunion : ({b, b + 2 * g, b + 4 * g, b + 6 * g} : Finset ℕ) = p0 ∪ p1 := by
    ext x; simp only [p0, p1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hpair : ∀ (u v : ℕ) (B : Finset ℕ), u < 4 * g → v = u + 4 * g → B ⊆ {u, v} →
      2 * (B.card - 1) ≤
        ∑ x ∈ B, (B.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card := by
    intro u v B hu hv hB
    by_cases hcard : B.card ≤ 1
    · simp [Nat.sub_eq_zero_of_le hcard]
    · have huv : u ≠ v := by omega
      have hBeq : B = {u, v} := Finset.eq_of_subset_of_card_le hB (by
        have : ({u, v} : Finset ℕ).card = 2 := Finset.card_pair huv
        omega)
      rw [hBeq]
      have h1 : 1 ≤ (({u, v} : Finset ℕ).filter
          (fun y => (y + 8 * g - u) % (8 * g) = 4 * g)).card := by
        refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
        rw [hv, show u + 4 * g + 8 * g - u = 4 * g + 8 * g by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : 1 ≤ (({u, v} : Finset ℕ).filter
          (fun y => (y + 8 * g - v) % (8 * g) = 4 * g)).card := by
        refine Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
        rw [hv, show u + 8 * g - (u + 4 * g) = 4 * g by omega, Nat.mod_eq_of_lt (by omega)]
      rw [Finset.sum_pair huv, Finset.card_pair huv]
      omega
  have hcA : A.card = (A ∩ p0).card + (A ∩ p1).card := by
    rw [← Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right
      Finset.inter_subset_right), ← Finset.inter_union_distrib_left, ← hunion,
      Finset.inter_eq_left.mpr hA]
  have hsum_split :
      ∑ x ∈ A ∩ p0, ((A ∩ p0).filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card +
      ∑ x ∈ A ∩ p1, ((A ∩ p1).filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card ≤
      ∑ x ∈ A, (A.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card := by
    have hdisj' : Disjoint (A ∩ p0) (A ∩ p1) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hu' : (A ∩ p0) ∪ (A ∩ p1) = A := by
      rw [← Finset.inter_union_distrib_left, ← hunion, Finset.inter_eq_left.mpr hA]
    calc ∑ x ∈ A ∩ p0, ((A ∩ p0).filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card +
          ∑ x ∈ A ∩ p1, ((A ∩ p1).filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card
        ≤ ∑ x ∈ A ∩ p0, (A.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card +
          ∑ x ∈ A ∩ p1, (A.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card :=
          Nat.add_le_add
            (Finset.sum_le_sum fun _ _ => Finset.card_le_card
              (Finset.filter_subset_filter _ Finset.inter_subset_left))
            (Finset.sum_le_sum fun _ _ => Finset.card_le_card
              (Finset.filter_subset_filter _ Finset.inter_subset_left))
      _ = ∑ x ∈ (A ∩ p0) ∪ (A ∩ p1),
          (A.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card :=
          (Finset.sum_union hdisj').symm
      _ = ∑ x ∈ A, (A.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card := by rw [hu']
  have h0 := hpair b (b + 4 * g) (A ∩ p0) (by omega) rfl Finset.inter_subset_right
  have h1 := hpair (b + 2 * g) (b + 6 * g) (A ∩ p1) (by omega) (by omega) Finset.inter_subset_right
  omega

private lemma mem_four_coset {g r t : ℕ} (_hg : 0 < g) (_hr : r < 2 * g)
    (ht : t < 8 * g) (hm : t % (2 * g) = r) :
    t = r ∨ t = r + 2 * g ∨ t = r + 4 * g ∨ t = r + 6 * g := by
  have hdiv := Nat.div_add_mod t (2 * g)
  set q := t / (2 * g)
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
    have hlt4 : q < 4 := by
      by_contra hge
      have hge4 : 4 ≤ q := Nat.le_of_not_lt hge
      have hmul : 2 * g * 4 ≤ 2 * g * q := Nat.mul_le_mul_left (2 * g) hge4
      linarith
    interval_cases q <;> simp
  rcases hq with h0 | h1 | h2 | h3
  · left; rw [h0, mul_zero, zero_add, hm] at hdiv; exact hdiv.symm
  · right; left; rw [h1, mul_one, hm] at hdiv; omega
  · right; right; left; rw [h2, hm] at hdiv; omega
  · right; right; right; rw [h3, hm] at hdiv; omega

private lemma mod_two_g_of_mod_g {g b t : ℕ} (hg : 0 < g) (_hb : b < g)
    (hmg : t % g = b) (hne : t % (2 * g) ≠ b) :
    t % (2 * g) = b + g := by
  set m := t % (2 * g)
  have hmlt : m < 2 * g := Nat.mod_lt t (by omega)
  have hmod : m % g = b := by
    have := Nat.mod_mod_of_dvd t (dvd_mul_left g 2)
    simpa [m, mul_comm] using this.trans hmg
  by_cases hlt : m < g
  · rw [Nat.mod_eq_of_lt hlt] at hmod; exact absurd hmod hne
  · have hsub : (m - g) % g = m % g := by
      have : m = (m - g) + g := by omega
      conv_rhs => rw [this, Nat.add_mod_right]
    rw [← hsub, Nat.mod_eq_of_lt (by omega)] at hmod
    omega

private lemma odd_g_mod_eq {g k : ℕ} (hg : 0 < g) (hk : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) :
    ((k * g + 8 * g) % (8 * g) = g ∨ (k * g + 8 * g) % (8 * g) = 3 * g ∨
     (k * g + 8 * g) % (8 * g) = 5 * g ∨ (k * g + 8 * g) % (8 * g) = 7 * g) ∧
    (k * g + 8 * g) % (8 * g) ≠ 4 * g := by
  rw [Nat.add_mod_right]
  have hlt : k * g < 8 * g := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  rw [Nat.mod_eq_of_lt hlt]
  rcases hk with rfl | rfl | rfl | rfl <;> omega

private lemma single_block_ordered_loss_ge (g : ℕ) (hg : 0 < g) (b : Fin g)
    (B : Finset ℕ) (hB : B ⊆ (Finset.range (8 * g)).filter (fun t => t % g = b.val)) :
    2 * blockLoss B.card ≤ ∑ x ∈ B, ∑ y ∈ B.erase x, sameParityLoss g x y := by
  let G0 : Finset ℕ := {b.val, b.val + 2 * g, b.val + 4 * g, b.val + 6 * g}
  let G1 : Finset ℕ := {b.val + g, b.val + 3 * g, b.val + 5 * g, b.val + 7 * g}
  set A0 := B.filter (fun t => t % (2 * g) = b.val)
  set A1 := B.filter (fun t => ¬ (t % (2 * g) = b.val))
  have hB0_sub : A0 ⊆ G0 := by
    intro t ht
    have htm := Finset.mem_filter.mp ht
    have htr := Finset.mem_filter.mp (hB htm.1)
    have hcs := mem_four_coset hg (by omega) (Finset.mem_range.mp htr.1) htm.2
    simp only [G0, Finset.mem_insert, Finset.mem_singleton]
    exact hcs
  have hB1_sub : A1 ⊆ G1 := by
    intro t ht
    have htm := Finset.mem_filter.mp ht
    have htr := Finset.mem_filter.mp (hB htm.1)
    have hm2 := mod_two_g_of_mod_g hg b.isLt htr.2 htm.2
    have hcs := mem_four_coset hg (by omega) (Finset.mem_range.mp htr.1) hm2
    simp only [G1, Finset.mem_insert, Finset.mem_singleton]
    rcases hcs with h | h | h | h <;> omega
  have hdisj : Disjoint A0 A1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : A0 ∪ A1 = B := filter_union_filter_not_eq B (fun t => t % (2 * g) = b.val)
  have hcard : B.card = A0.card + A1.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hcard4 : ∀ x0 x1 x2 x3 : ℕ, ({x0, x1, x2, x3} : Finset ℕ).card ≤ 4 := fun x0 x1 x2 x3 => by
    calc ({x0, x1, x2, x3} : Finset ℕ).card
        ≤ ({x1, x2, x3} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({x2, x3} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({x3} : Finset ℕ).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have ha0 : A0.card ≤ 4 := le_trans (Finset.card_le_card hB0_sub) (hcard4 _ _ _ _)
  have ha1 : A1.card ≤ 4 := le_trans (Finset.card_le_card hB1_sub) (hcard4 _ _ _ _)
  have hanti0 := antipodal_ordered_ge g hg b.val (by omega) A0 hB0_sub
  have hG1eq : G1 = {b.val + g, (b.val + g) + 2 * g, (b.val + g) + 4 * g, (b.val + g) + 6 * g} := by
    ext x; simp only [G1, Finset.mem_insert, Finset.mem_singleton]; omega
  have hanti1 := antipodal_ordered_ge g hg (b.val + g) (by omega) A1 (hG1eq ▸ hB1_sub)
  have hcross_val : ∀ x ∈ A0, ∀ y ∈ A1, sameParityLoss g x y = 1 ∧ sameParityLoss g y x = 1 := by
    intro x hx y hy
    have hxm := hB0_sub hx; have hym := hB1_sub hy
    simp only [G0, G1, Finset.mem_insert, Finset.mem_singleton] at hxm hym
    have hpair_odd : ∀ u v,
        (u = b.val ∨ u = b.val + 2 * g ∨ u = b.val + 4 * g ∨ u = b.val + 6 * g) →
        (v = b.val + g ∨ v = b.val + 3 * g ∨ v = b.val + 5 * g ∨ v = b.val + 7 * g) →
        sameParityLoss g u v = 1 ∧ sameParityLoss g v u = 1 := by
      intro u v hu hv
      have hmod_k : ∀ k x, (x : ℕ) = k * g → x % (8 * g) = (k * g + 8 * g) % (8 * g) := by
        intro k x hx; rw [hx, Nat.add_mod_right]
      have h1 : ∃ k, (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) ∧
          (v + 8 * g - u) % (8 * g) = (k * g + 8 * g) % (8 * g) := by
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, Or.inl rfl, by congr 1; omega⟩
        · exact ⟨3, Or.inr (Or.inl rfl), by congr 1; omega⟩
        · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), by congr 1; omega⟩
        · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), by congr 1; omega⟩
        · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), hmod_k 7 _ (by omega)⟩
        · exact ⟨1, Or.inl rfl, by congr 1; omega⟩
        · exact ⟨3, Or.inr (Or.inl rfl), by congr 1; omega⟩
        · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), by congr 1; omega⟩
        · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), hmod_k 5 _ (by omega)⟩
        · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), hmod_k 7 _ (by omega)⟩
        · exact ⟨1, Or.inl rfl, by congr 1; omega⟩
        · exact ⟨3, Or.inr (Or.inl rfl), by congr 1; omega⟩
        · exact ⟨3, Or.inr (Or.inl rfl), hmod_k 3 _ (by omega)⟩
        · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), hmod_k 5 _ (by omega)⟩
        · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), hmod_k 7 _ (by omega)⟩
        · exact ⟨1, Or.inl rfl, by congr 1; omega⟩
      have h2 : ∃ k, (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) ∧
          (u + 8 * g - v) % (8 * g) = (k * g + 8 * g) % (8 * g) := by
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), hmod_k 7 _ (by omega)⟩
        · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), hmod_k 5 _ (by omega)⟩
        · exact ⟨3, Or.inr (Or.inl rfl), hmod_k 3 _ (by omega)⟩
        · exact ⟨1, Or.inl rfl, hmod_k 1 _ (by omega)⟩
        · exact ⟨1, Or.inl rfl, by congr 1; omega⟩
        · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), hmod_k 7 _ (by omega)⟩
        · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), hmod_k 5 _ (by omega)⟩
        · exact ⟨3, Or.inr (Or.inl rfl), hmod_k 3 _ (by omega)⟩
        · exact ⟨3, Or.inr (Or.inl rfl), by congr 1; omega⟩
        · exact ⟨1, Or.inl rfl, by congr 1; omega⟩
        · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), hmod_k 7 _ (by omega)⟩
        · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), hmod_k 5 _ (by omega)⟩
        · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), by congr 1; omega⟩
        · exact ⟨3, Or.inr (Or.inl rfl), by congr 1; omega⟩
        · exact ⟨1, Or.inl rfl, by congr 1; omega⟩
        · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), hmod_k 7 _ (by omega)⟩
      obtain ⟨k1, hk1, he1⟩ := h1
      obtain ⟨k2, hk2, he2⟩ := h2
      have ho1 := odd_g_mod_eq hg hk1
      have ho2 := odd_g_mod_eq hg hk2
      unfold sameParityLoss; dsimp only
      constructor
      · rw [he1, ite_eq_right ho1.2, ite_eq_left ho1.1]
      · rw [he2, ite_eq_right ho2.2, ite_eq_left ho2.1]
    exact hpair_odd x y hxm hym
  have hanti_val : ∀ x y, (y + 8 * g - x) % (8 * g) = 4 * g → sameParityLoss g x y = 8 := by
    intro x y hd; unfold sameParityLoss; simp [hd]
  have hsum_A0 : ∀ x ∈ A0,
      8 * (A0.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card + A1.card ≤
      ∑ y ∈ B.erase x, sameParityLoss g x y := by
    intro x hx
    let P := A0.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)
    have hPsub : P ⊆ B.erase x := by
      intro y hy
      have hym := Finset.mem_filter.mp hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_of_mem_filter _ hym.1⟩
      intro hxy
      have := hym.2
      rw [hxy, show x + 8 * g - x = 8 * g by omega, Nat.mod_self] at this
      omega
    have hA1sub : A1 ⊆ B.erase x := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_of_mem_filter _ hy⟩
      intro hxy
      exact Finset.disjoint_left.mp hdisj hx (hxy ▸ hy)
    have hPA1 : Disjoint P A1 := hdisj.mono (Finset.filter_subset _ _) Subset.rfl
    calc 8 * P.card + A1.card
        = ∑ y ∈ P, sameParityLoss g x y + ∑ y ∈ A1, sameParityLoss g x y := by
          rw [Finset.sum_congr rfl fun y hy => hanti_val x y (Finset.mem_filter.mp hy).2,
            Finset.sum_congr rfl fun y hy => (hcross_val x hx y hy).1]
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ y ∈ P ∪ A1, sameParityLoss g x y := (Finset.sum_union hPA1).symm
      _ ≤ ∑ y ∈ B.erase x, sameParityLoss g x y :=
          Finset.sum_le_sum_of_subset (Finset.union_subset hPsub hA1sub)
  have hsum_A1 : ∀ x ∈ A1,
      8 * (A1.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card + A0.card ≤
      ∑ y ∈ B.erase x, sameParityLoss g x y := by
    intro x hx
    let P := A1.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)
    have hPsub : P ⊆ B.erase x := by
      intro y hy
      have hym := Finset.mem_filter.mp hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_of_mem_filter _ hym.1⟩
      intro hxy
      have := hym.2
      rw [hxy, show x + 8 * g - x = 8 * g by omega, Nat.mod_self] at this
      omega
    have hA0sub : A0 ⊆ B.erase x := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_of_mem_filter _ hy⟩
      intro hxy
      exact Finset.disjoint_left.mp hdisj (hxy ▸ hy) hx
    have hPA0 : Disjoint P A0 := hdisj.symm.mono (Finset.filter_subset _ _) Subset.rfl
    calc 8 * P.card + A0.card
        = ∑ y ∈ P, sameParityLoss g x y + ∑ y ∈ A0, sameParityLoss g x y := by
          rw [Finset.sum_congr rfl fun y hy => hanti_val x y (Finset.mem_filter.mp hy).2,
            Finset.sum_congr rfl fun y hy => (hcross_val y hy x hx).2]
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ y ∈ P ∪ A0, sameParityLoss g x y := (Finset.sum_union hPA0).symm
      _ ≤ ∑ y ∈ B.erase x, sameParityLoss g x y :=
          Finset.sum_le_sum_of_subset (Finset.union_subset hPsub hA0sub)
  have htot :
      8 * ∑ x ∈ A0, (A0.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card +
      8 * ∑ x ∈ A1, (A1.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card +
      2 * (A0.card * A1.card) ≤
      ∑ x ∈ B, ∑ y ∈ B.erase x, sameParityLoss g x y := by
    have hL : 8 * ∑ x ∈ A0, (A0.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card +
        A0.card * A1.card ≤ ∑ x ∈ A0, ∑ y ∈ B.erase x, sameParityLoss g x y := by
      have := Finset.sum_le_sum hsum_A0
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
        using this
    have hR : 8 * ∑ x ∈ A1, (A1.filter (fun y => (y + 8 * g - x) % (8 * g) = 4 * g)).card +
        A1.card * A0.card ≤ ∑ x ∈ A1, ∑ y ∈ B.erase x, sameParityLoss g x y := by
      have := Finset.sum_le_sum hsum_A1
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
        using this
    have hsum := Nat.add_le_add hL hR
    rw [mul_comm A1.card A0.card] at hsum
    have hBsplit : ∑ x ∈ B, ∑ y ∈ B.erase x, sameParityLoss g x y =
        ∑ x ∈ A0, ∑ y ∈ B.erase x, sameParityLoss g x y +
        ∑ x ∈ A1, ∑ y ∈ B.erase x, sameParityLoss g x y := by
      rw [← hunion, Finset.sum_union hdisj]
    rw [hBsplit]
    linarith
  have hblk := blockLoss_le_pair_loss ha0 ha1
  rw [hcard]
  omega

/-- For any subset `S ⊆ range h` representing one parity class (`t ↦ 2 * t + p`, `p < 2`)
when `8 ∣ h`, the ordered sum of pairwise §4 caps is at most
`2 * ExchangeBudget.withinParity h S.card`. -/
theorem ordered_sum_same_parity_le {h : ℕ} (hh : 8 ∣ h) {p : ℕ} (hp : p < 2)
    (S : Finset ℕ) (hS : S ⊆ Finset.range h) :
    ∑ x ∈ S, ∑ y ∈ S.erase x, pairParityCap h (2 * x + p) (2 * y + p) ≤
      2 * withinParity h S.card := by
  obtain ⟨g, rfl⟩ := hh
  by_cases hg0 : g = 0
  · subst hg0
    have : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst this; simp [withinParity]
  have hg : 0 < g := Nat.pos_of_ne_zero hg0
  have hrew : ∑ x ∈ S, ∑ y ∈ S.erase x, pairParityCap (8 * g) (2 * x + p) (2 * y + p) =
      ∑ x ∈ S, ∑ y ∈ S.erase x, (8 - sameParityLoss g x y) := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    exact pairParityCap_same_parity_eq g p x y hp (Finset.mem_range.mp (hS hx))
      (Finset.mem_range.mp (hS (Finset.mem_of_mem_erase hy)))
  have hle8 : ∀ x y, sameParityLoss g x y ≤ 8 := fun x y => by
    unfold sameParityLoss; dsimp only; split_ifs <;> omega
  have hsub : ∑ x ∈ S, ∑ y ∈ S.erase x, (8 - sameParityLoss g x y) =
      8 * S.card * (S.card - 1) - ∑ x ∈ S, ∑ y ∈ S.erase x, sameParityLoss g x y := by
    have hinner : ∀ x ∈ S, ∑ y ∈ S.erase x, (8 - sameParityLoss g x y) =
        8 * (S.card - 1) - ∑ y ∈ S.erase x, sameParityLoss g x y := by
      intro x hx
      have := sum_const_sub (S.erase x) 8 (fun y => sameParityLoss g x y) (fun y _ => hle8 x y)
      rwa [Finset.card_erase_of_mem hx] at this
    rw [Finset.sum_congr rfl hinner]
    have hsumle : ∀ x ∈ S, ∑ y ∈ S.erase x, sameParityLoss g x y ≤ 8 * (S.card - 1) := by
      intro x hx
      calc ∑ y ∈ S.erase x, sameParityLoss g x y
          ≤ ∑ _y ∈ S.erase x, 8 := Finset.sum_le_sum fun y _ => hle8 x y
        _ = 8 * (S.card - 1) := by simp [Finset.card_erase_of_mem hx, mul_comm]
    have := sum_const_sub S (8 * (S.card - 1))
      (fun x => ∑ y ∈ S.erase x, sameParityLoss g x y) hsumle
    rwa [show 8 * (S.card - 1) * S.card = 8 * S.card * (S.card - 1) by ring] at this
  let blk : Fin g → Finset ℕ := fun b => S.filter (fun t => t % g = b.val)
  have hblk_disj : ((Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint blk := by
    intro b1 _ b2 _ hne
    refine Finset.disjoint_filter.mpr fun t _ h1 h2 => hne (Fin.ext (by omega))
  have hblk_union : Finset.univ.biUnion blk = S := by
    ext t; simp only [blk, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, ht, _⟩ => ht, fun ht => ⟨⟨t % g, Nat.mod_lt t hg⟩, ht, rfl⟩⟩
  have hcard_sum : ∑ b : Fin g, (blk b).card = S.card := by
    rw [← Finset.card_biUnion hblk_disj, hblk_union]
  have hloss_ge_blks : ∑ b : Fin g, ∑ x ∈ blk b, ∑ y ∈ (blk b).erase x, sameParityLoss g x y ≤
      ∑ x ∈ S, ∑ y ∈ S.erase x, sameParityLoss g x y := by
    calc ∑ b : Fin g, ∑ x ∈ blk b, ∑ y ∈ (blk b).erase x, sameParityLoss g x y
        ≤ ∑ b : Fin g, ∑ x ∈ blk b, ∑ y ∈ S.erase x, sameParityLoss g x y :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum_of_subset (Finset.erase_subset_erase x (Finset.filter_subset _ _))
      _ = ∑ x ∈ Finset.univ.biUnion blk, ∑ y ∈ S.erase x, sameParityLoss g x y :=
          (Finset.sum_biUnion hblk_disj).symm
      _ = ∑ x ∈ S, ∑ y ∈ S.erase x, sameParityLoss g x y := by rw [hblk_union]
  have hblks_bound : 2 * ∑ b : Fin g, blockLoss (blk b).card ≤
      ∑ b : Fin g, ∑ x ∈ blk b, ∑ y ∈ (blk b).erase x, sameParityLoss g x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => single_block_ordered_loss_ge g hg b (blk b) ?_
    intro t ht
    exact Finset.mem_filter.mpr ⟨hS (Finset.mem_of_mem_filter _ ht), (Finset.mem_filter.mp ht).2⟩
  have hsum_loss := sum_blockLoss_ge (fun b : Fin g => (blk b).card)
  dsimp only at hsum_loss
  rw [hcard_sum] at hsum_loss
  have hloss_final :
      2 * (2 * (S.card - 2 * g) + 8 * (S.card - 4 * g) + 2 * (S.card - 6 * g)) ≤
      ∑ x ∈ S, ∑ y ∈ S.erase x, sameParityLoss g x y := by
    omega
  rw [hrew, hsub]
  unfold withinParity
  have hdiv : 8 * g / 8 = g := Nat.mul_div_cancel_left g (by decide)
  dsimp only
  rw [hdiv]
  have h2le : 2 * (2 * (S.card - 2 * g) + 8 * (S.card - 4 * g) + 2 * (S.card - 6 * g)) ≤
      8 * S.card * (S.card - 1) := by
    calc 2 * (2 * (S.card - 2 * g) + 8 * (S.card - 4 * g) + 2 * (S.card - 6 * g))
        ≤ ∑ x ∈ S, ∑ y ∈ S.erase x, sameParityLoss g x y := hloss_final
      _ ≤ ∑ x ∈ S, ∑ _y ∈ S.erase x, 8 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hle8 x y
      _ = 8 * S.card * (S.card - 1) := by
          have : ∀ x ∈ S, ∑ _y ∈ S.erase x, 8 = 8 * (S.card - 1) := fun x hx => by
            simp [Finset.card_erase_of_mem hx, mul_comm]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
          ring
  have h4eq : 8 * S.card * (S.card - 1) = 2 * (4 * S.card * (S.card - 1)) := by ring
  omega

/-- For any outside set `E ⊆ range (2 * h)` (`8 ∣ h`) with `r` even exponents and `s = |E| - r`
odd exponents, the ordered sum of `pairParityCap h` over distinct pairs in `E` is at most
`2 * (6 * r * s + withinParity h r + withinParity h s)`. -/
theorem ordered_sum_parity_cap_le {h : ℕ} (hh : 8 ∣ h)
    (E : Finset ℕ) (hE : E ⊆ Finset.range (2 * h)) :
    let r := (E.filter (fun u => u % 2 = 0)).card
    let s := E.card - r
    ∑ u ∈ E, ∑ v ∈ E.erase u, pairParityCap h u v ≤
      2 * (6 * r * s + withinParity h r + withinParity h s) := by
  dsimp only
  let E0 := E.filter (fun u => u % 2 = 0)
  let E1 := E.filter (fun u => ¬ (u % 2 = 0))
  have hdisj : Disjoint E0 E1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => h1 h0)
  have hunion : E0 ∪ E1 = E := filter_union_filter_not_eq E (fun u => u % 2 = 0)
  have hcard : E.card = E0.card + E1.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hs_eq : E.card - E0.card = E1.card := by omega
  rw [hs_eq]
  let S0 : Finset ℕ := E0.image (· / 2)
  let S1 : Finset ℕ := E1.image (· / 2)
  have hinj0 : Set.InjOn (· / 2) (E0 : Set ℕ) := by
    intro a ha b hb hab
    have h0 := (Finset.mem_filter.mp ha).2
    have h1 := (Finset.mem_filter.mp hb).2
    have da := Nat.div_add_mod a 2
    have db := Nat.div_add_mod b 2
    dsimp only at hab
    rw [← da, ← db, hab, h0, h1]
  have hinj1 : Set.InjOn (· / 2) (E1 : Set ℕ) := by
    intro a ha b hb hab
    have h0 := (Finset.mem_filter.mp ha).2
    have h1 := (Finset.mem_filter.mp hb).2
    have da := Nat.div_add_mod a 2
    have db := Nat.div_add_mod b 2
    have ma : a % 2 = 1 := by omega
    have mb : b % 2 = 1 := by omega
    dsimp only at hab
    rw [← da, ← db, hab, ma, mb]
  have hS0_card : S0.card = E0.card := Finset.card_image_of_injOn hinj0
  have hS1_card : S1.card = E1.card := Finset.card_image_of_injOn hinj1
  have hS0_sub : S0 ⊆ Finset.range h := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have := Finset.mem_range.mp (hE (Finset.mem_of_mem_filter _ hu))
    exact Finset.mem_range.mpr (by omega)
  have hS1_sub : S1 ⊆ Finset.range h := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have := Finset.mem_range.mp (hE (Finset.mem_of_mem_filter _ hu))
    exact Finset.mem_range.mpr (by omega)
  have heven : ∑ u ∈ E0, ∑ v ∈ E0.erase u, pairParityCap h u v ≤
      2 * withinParity h E0.card := by
    rw [← hS0_card]
    refine le_trans ?_ (ordered_sum_same_parity_le hh (by decide : 0 < 2) S0 hS0_sub)
    apply le_of_eq
    have h1 : ∀ u ∈ E0, ∑ v ∈ E0.erase u, pairParityCap h u v =
        ∑ t ∈ S0.erase (u / 2), pairParityCap h (2 * (u / 2) + 0) (2 * t + 0) := by
      intro u hu
      have himg : (E0.erase u).image (· / 2) = S0.erase (u / 2) := by
        ext t; simp only [S0, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨v, ⟨hvu, hv⟩, rfl⟩
          exact ⟨fun h => hvu (hinj0 hv hu h), v, hv, rfl⟩
        · rintro ⟨htu, v, hv, rfl⟩
          exact ⟨v, ⟨fun h => htu (by rw [h]), hv⟩, rfl⟩
      rw [← himg, Finset.sum_image (fun a ha b hb h =>
        hinj0 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) h)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hu0 := (Finset.mem_filter.mp hu).2
      have hv0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      rw [show 2 * (u / 2) + 0 = u by omega, show 2 * (v / 2) + 0 = v by omega]
    rw [Finset.sum_congr rfl h1]
    exact (Finset.sum_image (f := fun x => ∑ t ∈ S0.erase x,
      pairParityCap h (2 * x + 0) (2 * t + 0)) (fun a ha b hb hab => hinj0 ha hb hab)).symm
  have hodd : ∑ u ∈ E1, ∑ v ∈ E1.erase u, pairParityCap h u v ≤
      2 * withinParity h E1.card := by
    rw [← hS1_card]
    refine le_trans ?_ (ordered_sum_same_parity_le hh (by decide : 1 < 2) S1 hS1_sub)
    apply le_of_eq
    have h1 : ∀ u ∈ E1, ∑ v ∈ E1.erase u, pairParityCap h u v =
        ∑ t ∈ S1.erase (u / 2), pairParityCap h (2 * (u / 2) + 1) (2 * t + 1) := by
      intro u hu
      have himg : (E1.erase u).image (· / 2) = S1.erase (u / 2) := by
        ext t; simp only [S1, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨v, ⟨hvu, hv⟩, rfl⟩
          exact ⟨fun h => hvu (hinj1 hv hu h), v, hv, rfl⟩
        · rintro ⟨htu, v, hv, rfl⟩
          exact ⟨v, ⟨fun h => htu (by rw [h]), hv⟩, rfl⟩
      rw [← himg, Finset.sum_image (fun a ha b hb h =>
        hinj1 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) h)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hu1 := (Finset.mem_filter.mp hu).2
      have hv1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      rw [show 2 * (u / 2) + 1 = u by omega, show 2 * (v / 2) + 1 = v by omega]
    rw [Finset.sum_congr rfl h1]
    exact (Finset.sum_image (f := fun x => ∑ t ∈ S1.erase x,
      pairParityCap h (2 * x + 1) (2 * t + 1)) (fun a ha b hb hab => hinj1 ha hb hab)).symm
  have hcross01 : ∑ u ∈ E0, ∑ v ∈ E1, pairParityCap h u v = 6 * E0.card * E1.card := by
    have : ∀ u ∈ E0, ∑ v ∈ E1, pairParityCap h u v = 6 * E1.card := by
      intro u hu
      have h0 := (Finset.mem_filter.mp hu).2
      refine (Finset.sum_congr rfl fun v hv => ?_).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
      have h1 := (Finset.mem_filter.mp hv).2
      have hne : u % 2 ≠ v % 2 := by omega
      unfold pairParityCap; dsimp only; rw [ite_eq_left hne]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]; ring
  have hcross10 : ∑ u ∈ E1, ∑ v ∈ E0, pairParityCap h u v = 6 * E0.card * E1.card := by
    have : ∀ u ∈ E1, ∑ v ∈ E0, pairParityCap h u v = 6 * E0.card := by
      intro u hu
      have h1 := (Finset.mem_filter.mp hu).2
      refine (Finset.sum_congr rfl fun v hv => ?_).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
      have h0 := (Finset.mem_filter.mp hv).2
      have hne : u % 2 ≠ v % 2 := by omega
      unfold pairParityCap; dsimp only; rw [ite_eq_left hne]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]; ring
  have hsplit : ∑ u ∈ E, ∑ v ∈ E.erase u, pairParityCap h u v =
      (∑ u ∈ E0, ∑ v ∈ E0.erase u, pairParityCap h u v +
        ∑ u ∈ E0, ∑ v ∈ E1, pairParityCap h u v) +
      (∑ u ∈ E1, ∑ v ∈ E0, pairParityCap h u v +
        ∑ u ∈ E1, ∑ v ∈ E1.erase u, pairParityCap h u v) := by
    have h0 : ∀ u ∈ E0, ∑ v ∈ E.erase u, pairParityCap h u v =
        ∑ v ∈ E0.erase u, pairParityCap h u v + ∑ v ∈ E1, pairParityCap h u v := by
      intro u hu
      have hsub : E.erase u = E0.erase u ∪ E1 := by
        ext v; simp only [← hunion, Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hvu, hv0 | hv1⟩
          · exact Or.inl ⟨hvu, hv0⟩
          · exact Or.inr hv1
        · rintro (⟨hvu, hv0⟩ | hv1)
          · exact ⟨hvu, Or.inl hv0⟩
          · exact ⟨fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hv1), Or.inr hv1⟩
      rw [hsub, Finset.sum_union (hdisj.mono (Finset.erase_subset _ _) Subset.rfl)]
    have h1 : ∀ u ∈ E1, ∑ v ∈ E.erase u, pairParityCap h u v =
        ∑ v ∈ E0, pairParityCap h u v + ∑ v ∈ E1.erase u, pairParityCap h u v := by
      intro u hu
      have hsub : E.erase u = E0 ∪ E1.erase u := by
        ext v; simp only [← hunion, Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hvu, hv0 | hv1⟩
          · exact Or.inl hv0
          · exact Or.inr ⟨hvu, hv1⟩
        · rintro (hv0 | ⟨hvu, hv1⟩)
          · exact ⟨fun h => Finset.disjoint_left.mp hdisj (h ▸ hv0) hu, Or.inl hv0⟩
          · exact ⟨hvu, Or.inr hv1⟩
      rw [hsub, Finset.sum_union (hdisj.mono Subset.rfl (Finset.erase_subset _ _))]
    have houter : ∑ u ∈ E, ∑ v ∈ E.erase u, pairParityCap h u v =
        ∑ u ∈ E0, ∑ v ∈ E.erase u, pairParityCap h u v +
        ∑ u ∈ E1, ∑ v ∈ E.erase u, pairParityCap h u v := by
      conv_lhs => arg 1; rw [← hunion]
      exact Finset.sum_union hdisj
    rw [houter, Finset.sum_congr rfl h0, Finset.sum_congr rfl h1,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  change ∑ u ∈ E, ∑ v ∈ E.erase u, pairParityCap h u v ≤
    2 * (6 * E0.card * E1.card + withinParity h E0.card + withinParity h E1.card)
  linarith

/-- Equation `(4)` of `exchanged-hits.md` §4: if `E ⊆ range (2 * h)` has size `h - 2` and `r`
even exponents (`8 ∣ h`), every neighbor earns at least `2` units (`4 * deg ≤ ordered cap sum`),
and `cap u v ≤ pairParityCap h u v` on distinct pairs in `E`, then
`deg ≤ ExchangeBudget.degree h r`. -/
theorem degree_le_exchangeBudget {h : ℕ} (hh : 8 ∣ h)
    (E : Finset ℕ) (hE : E ⊆ Finset.range (2 * h)) (hcard : E.card = h - 2)
    (cap : ℕ → ℕ → ℕ)
    (hcap : ∀ u ∈ E, ∀ v ∈ E.erase u, cap u v ≤ pairParityCap h u v)
    (deg : ℕ) (hdeg : 4 * deg ≤ ∑ u ∈ E, ∑ v ∈ E.erase u, cap u v) :
    deg ≤ degree h (E.filter (fun u => u % 2 = 0)).card := by
  have h1 : ∑ u ∈ E, ∑ v ∈ E.erase u, cap u v ≤
      ∑ u ∈ E, ∑ v ∈ E.erase u, pairParityCap h u v :=
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hcap u hu v hv
  have h2 := ordered_sum_parity_cap_le hh E hE
  dsimp only at h2
  rw [hcard] at h2
  unfold degree
  dsimp only
  omega

end ProximityGap.ExchangedHitsParityDegree
