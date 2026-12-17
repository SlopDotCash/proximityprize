/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SepticHalfGrid
import ArkLib.Research.ProximityGap.Frontier.FourHeadQuotient
import ArkLib.Extensions.Data.CodingTheory.ProximityGap.Errors
import Mathlib.Tactic.LinearCombination

/-! # Half-rate MCA fails at 11/32 on the second designated prime

One field parameter separates all 2,164,260,867 scheduled label requests.
All six core counts, off-core mismatches and same-site directions are checked
at the actual order-16 quotient of the named field.
-/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.SepticHalf
open ArkLib.ProximityGap.PrizeShapePrimeP30Second (P prime_P)
open Polynomial Finset Code
open scoped NNReal ENNReal
local instance : Fact (Nat.Prime P) := ⟨prime_P⟩

private theorem mem_event {p : Σ _ : Fin 6, Site} (hp : p ∈ events) :
    p.2 ∈ fresh p.1 := (mem_sigma.mp hp).2

attribute [local irreducible] events fresh core common grid dropSite locator
attribute [local irreducible] A B du dv aRow bRow

/-- A request is assigned to one of six heads and a physical site. -/
abbrev Request := Σ _ : Fin 6, Site

private def key (p : Request) : F × F :=
  let w := grid dropSite - grid p.2
  (w * slope p.1 p.2.1, w)

private theorem key_inj : Set.InjOn key (↑events : Set Request) := by
  rintro ⟨i, x⟩ hx ⟨j, y⟩ hy he
  have ax := fresh_cases i x (mem_event hx)
  have ay := fresh_cases j y (mem_event hy)
  have snd : grid dropSite - grid x = grid dropSite - grid y := congrArg Prod.snd he
  have heq : x = y := grid.injective (sub_right_injective snd)
  subst y
  have first : (grid dropSite - grid x) * slope i x.1 =
      (grid dropSite - grid x) * slope j x.1 := congrArg Prod.fst he
  have nz : grid dropSite - grid x ≠ 0 := sub_ne_zero.mpr (grid.injective.ne ax.2.2.symm)
  have eq := distinct i j x.1 ax.1 ay.1 (mul_left_cancel₀ nz first)
  subst j
  rfl

def label (w : F) (p : Request) : F := (key p).1 + w * (key p).2

private theorem separate {T L : Type} [Field L] [Fintype L]
    (E : Finset T) (b : T → L × L) (good : Set.InjOn b (↑E : Set T))
    (room : E.card * E.card < Fintype.card L) :
    ∃ w : L, Set.InjOn (fun p => (b p).1 + w * (b p).2) (↑E : Set T) := by
  classical
  have size : (E.image b).card * (E.image b).card < Fintype.card L := by
    rwa [card_image_of_injOn good]
  obtain ⟨w, hw⟩ := FourHeadQuotient.exists_injective_affine_labels _ size
  refine ⟨w, fun p hp q hq eq => good hp hq ?_⟩
  exact hw (mem_image_of_mem b hp) (mem_image_of_mem b hq) eq

theorem parameter : ∃ w : F, Set.InjOn (label w) (↑events : Set Request) := by
  have room : total * total < P := by decide
  have cnt : events.card = total := counts.2.1
  have hq : Fintype.card F = P := ZMod.card P
  exact separate events key key_inj (by rw [cnt, hq]; exact room)

private theorem degree_generic {L : Type} [Field L] (H f h D : L[X]) (w y : L)
    (s k : ℕ) (hD : D.natDegree = s) (ha : f.natDegree ≤ 7) (hb : h.natDegree ≤ 7)
    (hd : H.natDegree ≤ s - 2) (room : 1 + (s - 2 + 7 * s) < k) :
    ((X - C y) * (H * f.comp D + C w * (H * h.comp D))).natDegree <
        k ∧ (H * h.comp D).natDegree < k := by
  have aux (p : L[X]) (hp : p.natDegree ≤ 7) :
      (H * p.comp D).natDegree ≤ s - 2 + 7 * s := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add hd
    apply natDegree_comp_le.trans
    rw [hD]
    exact Nat.mul_le_mul_right _ hp
  refine ⟨lt_of_le_of_lt ?_ room, (aux h hb).trans_lt (by omega)⟩
  apply natDegree_mul_le.trans
  rw [natDegree_X_sub_C]
  exact Nat.add_le_add_left (natDegree_add_le_of_degree_le (aux f ha)
    ((natDegree_C_mul_le w _).trans (aux h hb))) _


private theorem code_pair {L J : Type} [Field L] (dom : J ↪ L) (H f h : L[X])
    (s k : ℕ) (w y : L) (a : J → L) (power : ∀ x, dom x ^ s = a x)
    (ha : f.natDegree ≤ 7) (hb : h.natDegree ≤ 7)
    (hd : H.natDegree ≤ s - 2) (room : 1 + (s - 2 + 7 * s) < k) :
    ∃ r ∈ ReedSolomon.code dom k, ∃ t ∈ ReedSolomon.code dom k,
      ∀ x, r x = (dom x - y) * H.eval (dom x) * (f.eval (a x) + w * h.eval (a x)) ∧
        t x = H.eval (dom x) * h.eval (a x) := by
  let D := (X ^ s : L[X])
  let p := (X - C y) * (H * f.comp D + C w * (H * h.comp D))
  let q := H * h.comp D
  have deg : p.natDegree < k ∧ q.natDegree < k :=
    degree_generic H f h D w y s k (natDegree_X_pow _) ha hb hd room
  refine ⟨fun x => p.eval (dom x), ?_, fun x => q.eval (dom x), ?_, ?_⟩
  · exact ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval p deg.1 (fun _ => rfl)
  · exact ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval q deg.2 (fun _ => rfl)
  intro x
  constructor
  · simp only [p, D, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_comp, eval_pow, power]
    ring
  · simp only [q, D, eval_mul, eval_comp, eval_pow, eval_X, power]

private def word {L J : Type} [Field L] (dom : J ↪ L) (H : L[X])
    (w y : L) (R T : J → L) : WordStack L (Fin 2) J :=
  ![fun x => (dom x - y) * H.eval (dom x) * (R x + w * T x),
    fun x => H.eval (dom x) * T x]

def received (w : F) : WordStack F (Fin 2) Site :=
  word grid locator w (grid dropSite) (fun x => aRow x.1) (fun x => bRow x.1)

private theorem pair_difference {L J : Type} [Field L] (dom : J ↪ L) (H f h : L[X])
    (s k : ℕ) (w y : L) (a : J → L) (power : ∀ x, dom x ^ s = a x)
    (ha : f.natDegree ≤ 7) (hb : h.natDegree ≤ 7)
    (hd : H.natDegree ≤ s - 2) (room : 1 + (s - 2 + 7 * s) < k)
    (R T u v : J → L) (evf : ∀ x, R x - f.eval (a x) = u x)
    (evh : ∀ x, T x - h.eval (a x) = v x) :
    ∃ r ∈ ReedSolomon.code dom k, ∃ t ∈ ReedSolomon.code dom k,
    ∀ x, word dom H w y R T 0 x - r x =
      (dom x - y) * H.eval (dom x) * (u x + w * v x) ∧
      word dom H w y R T 1 x - t x = H.eval (dom x) * v x := by
  obtain ⟨r, hr, t, ht, eq⟩ := code_pair dom H f h s k w y a power ha hb hd room
  refine ⟨r, hr, t, ht, fun x => ?_⟩
  simp only [word, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(eq x).1, (eq x).2, ← evf x, ← evh x]
  constructor <;> ring

theorem difference (w : F) (i : Fin 6) :
    ∃ r ∈ ReedSolomon.code grid K, ∃ t ∈ ReedSolomon.code grid K,
    ∀ x, received w 0 x - r x =
      (grid x - grid dropSite) * locator.eval (grid x) * (du i x.1 + w * dv i x.1) ∧
      received w 1 x - t x = locator.eval (grid x) * dv i x.1 := by
  have room : 1 + (S - 2 + 7 * S) < K := by decide +kernel
  unfold received
  exact pair_difference grid locator (A i) (B i) S K w (grid dropSite)
    (fun x => omega16 ^ x.1.val) grid_power (degA i) (degB i) locator_degree room
    (fun x => aRow x.1) (fun x => bRow x.1) (fun x => du i x.1) (fun x => dv i x.1)
    (fun x => evalA i x.1) (fun x => evalB i x.1)

private theorem cancel {L : Type} [Field L] (a b h u v w : L) (hv : v ≠ 0) :
    (a - b) * h * (u + w * v) +
      ((b - a) * (u / v) + w * (b - a)) * (h * v) = 0 := by
  field_simp
  ring

/-- Every request belongs to the actual MCA event for the one received pair. -/
theorem event (w : F) (p : Request) (hp : p ∈ events) :
    mcaEvent (F := F) (ReedSolomon.code grid K : Set (Site → F)) (11 / 32)
      (received w 0) (received w 1) (label w p) := by
  classical
  obtain ⟨i, x⟩ := p
  obtain ⟨hi, nonroot, _⟩ := fresh_cases i x (mem_event hp)
  have off := (seed_checks i x.1).2.2 hi
  obtain ⟨f, af, r, ar, eqs⟩ := difference w i
  have coreValues (y : Site) (hy : y ∈ core i) :
      f y = received w 0 y ∧ r y = received w 1 y := by
    obtain ⟨hu, hv⟩ := eqs y
    have h : (grid y - grid dropSite) * locator.eval (grid y) *
        (du i y.1 + w * dv i y.1) = 0 ∧ locator.eval (grid y) * dv i y.1 = 0 := by
      rcases core_cases i y hy with h | h | ⟨h, he⟩
      · simp [(locator_zero y).mpr h]
      · obtain ⟨a, b⟩ := (seed_checks i y.1).1 h
        simp [a, b]
      · subst y
        have b := (seed_checks i dropSite.1).2.1 ⟨h, by rw [dropSite]⟩
        simp [b]
    exact ⟨(sub_eq_zero.mp (hu.trans h.1)).symm, (sub_eq_zero.mp (hv.trans h.2)).symm⟩
  have mis : received w 1 x ≠ r x := by
    apply sub_ne_zero.mp
    rw [(eqs x).2]
    exact mul_ne_zero (mt (locator_zero x).mp nonroot) off
  let γ := label w ⟨i, x⟩
  have count := counts.2.2 i
  have big : 704643071 ≤ (core i).card := by omega
  have newHit : x ∉ core i := fun hx => mis (coreValues x hx).2.symm
  have eq : f x + γ * r x = received w 0 x + γ * received w 1 x := by
    have h : (received w 0 x - f x) + γ * (received w 1 x - r x) = 0 := by
      rw [(eqs x).1, (eqs x).2]
      exact cancel (grid x) (grid dropSite) (locator.eval (grid x))
        (du i x.1) (dv i x.1) w off
    linear_combination -h
  let C := ReedSolomon.code grid K
  refine ⟨insert x (core i), ?_, ⟨f + γ • r, C.add_mem af (C.smul_mem γ ar), ?_⟩, ?_⟩
  · rw [card_insert_of_notMem newHit, card_sites]
    have hrq : (1 - 11 / 32 : ℝ≥0) * (N : ℝ≥0) = 704643072 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_sub (by apply div_le_one_of_le₀ <;> norm_num)]
      norm_num [N]
    rw [hrq]
    exact_mod_cast (show 704643072 ≤ (core i).card + 1 by omega)
  · intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact eq
    · change f y + γ * r y = received w 0 y + γ * received w 1 y
      rw [(coreValues y h).1, (coreValues y h).2]
  · rintro ⟨_, _, g, hg, eg⟩
    have ge : g = r := ReedSolomon.eq_of_agree_of_card_le hg ar
      (show K ≤ (core i).card by exact le_trans (by decide) big)
      (fun y h => (eg y (mem_insert_of_mem h)).2.trans (coreValues y h).2.symm)
    exact mis ((eg x (mem_insert_self ..)).2.symm.trans (congrFun ge x))

#print axioms parameter
#print axioms difference
#print axioms event
end ProximityGap.SepticHalf
