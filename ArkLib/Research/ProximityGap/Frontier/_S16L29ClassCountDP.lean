/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Lane 29 — verified subset-sum class counts (dynamic programming, kernel-evaluated)

`cnt n A m s` is the number of `m`-subsets of a finite set `A ⊆ ℕ` whose sum is `≡ s (mod n)`.
`dpRun n M l` computes the table `(m, s) ↦ cnt n l.toFinset m s` for `m ≤ M`, `s < n`, by the
recursion `cnt (insert a A) (m+1) s = cnt A (m+1) s + cnt A m (s - a)`; `dpRun_correct`
proves this. Evaluating the table with `decide +kernel` gives exact class counts, e.g. the
product-class sizes `P(n, k)` of the list inverse theorem (Theorem R1 of
`docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md`).
No `native_decide`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29DP

open Finset

/-- Number of `m`-subsets of `A` with sum `≡ s (mod n)`. -/
def cnt (n : ℕ) (A : Finset ℕ) (m s : ℕ) : ℕ :=
  ((A.powersetCard m).filter (fun S => S.sum id % n = s)).card

/-- One DP step: insert the element `a`. Row `m + 1` becomes
`row (m+1) + rotate (row m)`. -/
def dpStep (n a : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | r :: rs => r :: List.zipWith (List.zipWith (· + ·)) rs
      ((r :: rs).map fun row => row.rotate (n - a))

/-- The table of the empty set. -/
def dpInit (n M : ℕ) : List (List ℕ) :=
  (List.range (M + 1)).map fun m => (List.range n).map fun s => if m = 0 ∧ s = 0 then 1 else 0

/-- The table for the elements of `l`. -/
def dpRun (n M : ℕ) : List ℕ → List (List ℕ)
  | [] => dpInit n M
  | a :: l => dpStep n a (dpRun n M l)

/-- Entry `(m, s)` of a table. -/
def ent (t : List (List ℕ)) (m s : ℕ) : ℕ := (t.getD m []).getD s 0

theorem cnt_empty (n : ℕ) (_hn : 0 < n) (m s : ℕ) (hs : s < n) :
    cnt n ∅ m s = if m = 0 ∧ s = 0 then 1 else 0 := by
  rcases m with _ | m
  · simp only [cnt, powersetCard_zero, true_and]
    by_cases h : s = 0
    · subst h; simp [filter_singleton]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      simp only [card_eq_zero, filter_eq_empty_iff, mem_singleton]
      rintro S rfl
      simp only [sum_empty, Nat.zero_mod]
      exact Ne.symm h
  · simp [cnt]

theorem mod_shift {n a s : ℕ} (ha : a < n) (hs : s < n) (x : ℕ) :
    (a + x) % n = s ↔ x % n = (s + (n - a)) % n := by
  have h1 : (s + n) % n = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  have h2 : a + (s + (n - a)) = s + n := by omega
  constructor
  · intro h
    have : (a + x) ≡ (a + (s + (n - a))) [MOD n] := by
      unfold Nat.ModEq; rw [h2, h1, h]
    exact Nat.ModEq.add_left_cancel' a this
  · intro h
    have : (a + x) ≡ (a + (s + (n - a))) [MOD n] := Nat.ModEq.add_left a h
    unfold Nat.ModEq at this
    rw [this, h2, h1]

theorem cnt_insert_zero (n : ℕ) (A : Finset ℕ) (a s : ℕ) :
    cnt n (insert a A) 0 s = cnt n A 0 s := by
  simp [cnt]

theorem cnt_insert_succ (n : ℕ) (A : Finset ℕ) (a : ℕ) (haA : a ∉ A) (ha : a < n) (m s : ℕ)
    (hs : s < n) :
    cnt n (insert a A) (m + 1) s = cnt n A (m + 1) s + cnt n A m ((s + (n - a)) % n) := by
  unfold cnt
  rw [powersetCard_succ_insert haA, filter_union, card_union_of_disjoint]
  · congr 1
    rw [filter_image, card_image_of_injOn]
    · congr 1
      apply filter_congr
      intro S hS
      have haS : a ∉ S := fun h => haA ((mem_powersetCard.mp hS).1 h)
      rw [sum_insert haS, id]
      exact mod_shift ha hs _
    · intro S hS S' hS' h
      simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS hS'
      have haS : a ∉ S := fun h => haA (hS.1.1 h)
      have haS' : a ∉ S' := fun h => haA (hS'.1.1 h)
      rw [← erase_insert haS, h, erase_insert haS']
  · rw [disjoint_left]
    intro S hS hS'
    simp only [mem_filter, mem_image, mem_powersetCard] at hS hS'
    obtain ⟨⟨S', _, rfl⟩, _⟩ := hS'
    exact haA (hS.1.1 (mem_insert_self a S'))

/-! ## Table invariants -/

/-- The invariant: `t` has `M + 1` rows of length `n` holding `cnt n A`. -/
def Inv (n M : ℕ) (A : Finset ℕ) (t : List (List ℕ)) : Prop :=
  t.length = M + 1 ∧ (∀ m, m ≤ M → (t.getD m []).length = n) ∧
    ∀ m, m ≤ M → ∀ s, s < n → ent t m s = cnt n A m s

theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) (i : ℕ) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem ent_eq (t : List (List ℕ)) (m s : ℕ) (hm : m < t.length) (hs : s < t[m].length) :
    ent t m s = t[m][s] := by
  rw [ent, getD_eq_getElem' _ _ _ hm, getD_eq_getElem' _ _ _ hs]

theorem dpInit_length (n M : ℕ) : (dpInit n M).length = M + 1 := by
  rw [dpInit, List.length_map, List.length_range]

theorem dpInit_getElem (n M m : ℕ) (hm : m < (dpInit n M).length) :
    (dpInit n M)[m] = (List.range n).map fun s => if m = 0 ∧ s = 0 then 1 else 0 := by
  simp only [dpInit, List.getElem_map, List.getElem_range]

theorem inv_init (n M : ℕ) (hn : 0 < n) : Inv n M ∅ (dpInit n M) := by
  have hl := dpInit_length n M
  refine ⟨hl, fun m hm => ?_, fun m hm s hs => ?_⟩
  · rw [getD_eq_getElem' _ _ _ (by omega), dpInit_getElem, List.length_map, List.length_range]
  · have hm' : m < (dpInit n M).length := by omega
    have hs' : s < ((dpInit n M)[m]).length := by
      rw [dpInit_getElem, List.length_map, List.length_range]; exact hs
    rw [cnt_empty n hn m s hs, ent_eq _ _ _ hm' hs']
    simp only [dpInit_getElem, List.getElem_map, List.getElem_range]

theorem inv_step (n M : ℕ) (A : Finset ℕ) (a : ℕ) (haA : a ∉ A) (ha : a < n)
    (t : List (List ℕ)) (ht : Inv n M A t) : Inv n M (insert a A) (dpStep n a t) := by
  obtain ⟨hlen, hrow, hent⟩ := ht
  rcases t with _ | ⟨r, rs⟩
  · simp at hlen
  have hrs : rs.length = M := by simp at hlen; omega
  have hlenstep : (dpStep n a (r :: rs)).length = M + 1 := by
    simp [dpStep, List.length_zipWith, hrs]
  have hrowlen : ∀ m (h : m < (r :: rs).length), ((r :: rs)[m]).length = n := by
    intro m h
    have := hrow m (by simp at h; omega)
    rwa [getD_eq_getElem' _ _ _ h] at this
  have hentT : ∀ m (h : m < (r :: rs).length) s (hs : s < n), ((r :: rs)[m])[s]'(by
      rw [hrowlen m h]; exact hs) = cnt n A m s := by
    intro m h s hs
    rw [← hent m (by simp at h; omega) s hs, ent_eq]
  have hstep0 : ∀ h : 0 < (dpStep n a (r :: rs)).length, (dpStep n a (r :: rs))[0] = r := by
    intro h; simp [dpStep]
  have hstepS : ∀ m (h : m + 1 < (dpStep n a (r :: rs)).length),
      (dpStep n a (r :: rs))[m + 1]
        = List.zipWith (· + ·) ((r :: rs)[m + 1]'(by simp; omega))
            (((r :: rs)[m]'(by simp; omega)).rotate (n - a)) := by
    intro m h
    simp only [dpStep, List.getElem_cons_succ, List.getElem_zipWith, List.getElem_map]
  have hlen0 : r.length = n := hrowlen 0 (by simp)
  refine ⟨hlenstep, fun m hm => ?_, fun m hm s hs => ?_⟩
  · rw [getD_eq_getElem' _ _ _ (by omega)]
    rcases m with _ | m
    · rw [hstep0, hlen0]
    · rw [hstepS, List.length_zipWith, List.length_rotate, hrowlen, hrowlen, min_self]
  · rcases m with _ | m
    · rw [cnt_insert_zero, ← hent 0 (by omega) s hs, ent_eq _ _ _ (by omega)
        (by rw [hstep0, hlen0]; exact hs), ent_eq _ _ _ (by simp) (by simp [hlen0]; exact hs)]
      simp only [hstep0, List.getElem_cons_zero]
    · have hmod : (s + (n - a)) % n < n := Nat.mod_lt _ (by omega)
      have hl1 := hrowlen (m + 1) (by simp; omega)
      have hl2 := hrowlen m (by simp; omega)
      rw [cnt_insert_succ n A a haA ha m s hs, ent_eq _ _ _ (by omega)
        (by rw [hstepS, List.length_zipWith, List.length_rotate, hl1, hl2, min_self]; exact hs)]
      simp only [hstepS, List.getElem_zipWith, List.getElem_rotate]
      rw [hentT (m + 1) (by simp; omega) s hs]
      congr 1
      have := hentT m (by simp; omega) ((s + (n - a)) % n) hmod
      rw [← this]
      simp only [hl2]

/-- **Correctness of the DP.** For a duplicate-free list `l` of residues `< n`, the table
`dpRun n M l` holds `cnt n l.toFinset m s` for `m ≤ M`, `s < n`. -/
theorem dpRun_correct (n M : ℕ) (hn : 0 < n) (l : List ℕ) (hl : l.Nodup) (hlt : ∀ a ∈ l, a < n) :
    Inv n M l.toFinset (dpRun n M l) := by
  induction l with
  | nil => exact inv_init n M hn
  | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.toFinset_cons]
      exact inv_step n M l.toFinset a (by simpa using hl.1) (hlt a (by simp))
        (dpRun n M l) (ih hl.2 (fun b hb => hlt b (by simp [hb])))

theorem cnt_eq_ent (n M : ℕ) (hn : 0 < n) (l : List ℕ) (hl : l.Nodup) (hlt : ∀ a ∈ l, a < n)
    (m s : ℕ) (hm : m ≤ M) (hs : s < n) :
    cnt n l.toFinset m s = ((dpRun n M l).getD m []).getD s 0 :=
  ((dpRun_correct n M hn l hl hlt).2.2 m hm s hs).symm

/-- A bound valid for every entry of row `m`. -/
theorem cnt_le_of_row (n M : ℕ) (hn : 0 < n) (l : List ℕ) (hl : l.Nodup)
    (hlt : ∀ a ∈ l, a < n) (m : ℕ) (hm : m ≤ M) (B : ℕ)
    (hrow : ((dpRun n M l).getD m []).all (fun c => decide (c ≤ B)) = true) (s : ℕ) (hs : s < n) :
    cnt n l.toFinset m s ≤ B := by
  rw [cnt_eq_ent n M hn l hl hlt m s hm hs]
  have hlen := (dpRun_correct n M hn l hl hlt).2.1 m hm
  rw [getD_eq_getElem' _ _ _ (by rw [hlen]; exact hs)]
  rw [List.all_eq_true] at hrow
  exact of_decide_eq_true (hrow _ (List.getElem_mem _))

/-- An exact value valid for every entry of row `m`. -/
theorem cnt_eq_of_row (n M : ℕ) (hn : 0 < n) (l : List ℕ) (hl : l.Nodup)
    (hlt : ∀ a ∈ l, a < n) (m : ℕ) (hm : m ≤ M) (B : ℕ)
    (hrow : ((dpRun n M l).getD m []).all (fun c => decide (c = B)) = true) (s : ℕ) (hs : s < n) :
    cnt n l.toFinset m s = B := by
  rw [cnt_eq_ent n M hn l hl hlt m s hm hs]
  have hlen := (dpRun_correct n M hn l hl hlt).2.1 m hm
  rw [getD_eq_getElem' _ _ _ (by rw [hlen]; exact hs)]
  rw [List.all_eq_true] at hrow
  exact of_decide_eq_true (hrow _ (List.getElem_mem _))

end ArkLib.ProximityGap.Frontier.S16L29DP
