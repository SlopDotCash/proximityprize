/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ConicGeneratorGeometry
import ArkLib.Data.CodingTheory.ProximityGap.Jo26GeneratorMCA

/-! # The conic module code and its operational agreement dictionary -/

set_option linter.unusedSectionVars false

namespace ConicGenerator

open Finset
open scoped BigOperators NNReal ENNReal ProbabilityTheory
open ProximityGap.Jo26Gen Code

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The two-dimensional local contribution `L_i (a X + b Y)`. -/
def localMap (i : Option F) : Alphabet F →ₗ[F] Quad F where
  toFun u := match i with
    | none => (0, u.1, u.2)
    | some t => (u.1, u.2 + t * u.1, t * u.2)
  map_add' := by
    intro u v
    cases i <;> ext <;> simp <;> ring
  map_smul' := by
    intro c u
    cases i <;> ext <;> simp [smul_eq_mul] <;> ring

/-- The global parity check. The alphabet is genuinely `F × F`. -/
def syndrome : (Option F → Alphabet F) →ₗ[F] Quad F where
  toFun u := ∑ i, localMap i (u i)
  map_add' := by intro u v; simp [map_add, Finset.sum_add_distrib]
  map_smul' := by intro c u; simp [Finset.smul_sum]

/-- Length `q+1`, module alphabet `F²`, three parity coordinates. -/
def code : Submodule F (Option F → Alphabet F) := LinearMap.ker syndrome

@[simp] lemma mem_code (u : Option F → Alphabet F) : u ∈ code ↔ syndrome u = 0 := Iff.rfl

@[simp] lemma syndrome_single (i : Option F) (a : Alphabet F) :
    syndrome (Pi.single i a) = localMap i a := by
  classical
  change (∑ j, localMap j ((Pi.single i a : Option F → Alphabet F) j)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

@[simp] lemma ev_local (i : Option F) (a : Alphabet F) : ev i (localMap i a) = 0 := by
  cases i <;> simp [ev, localMap]
  ring

lemma local_range (i : Option F) (v : Quad F) :
    (∃ a : Alphabet F, localMap i a = v) ↔ ev i v = 0 := by
  constructor
  · rintro ⟨a, rfl⟩; exact ev_local i a
  · intro h
    cases i with
    | none =>
      refine ⟨(v.2.1, v.2.2), ?_⟩
      simp only [ev] at h
      ext <;> simp [localMap, h]
    | some t =>
      refine ⟨(v.1, v.2.1 - t * v.1), ?_⟩
      simp only [ev] at h
      ext <;> simp [localMap]
      linear_combination -h

/-- Projecting away one site is precisely membership of its factor plane. -/
theorem agrees_erase_iff (u : Option F → Alphabet F) (i : Option F) :
    (∃ w ∈ code (F := F), ∀ j ∈ (Finset.univ.erase i), w j = u j) ↔
      ev i (syndrome u) = 0 := by
  classical
  constructor
  · rintro ⟨w, hw, hag⟩
    have he : u - w = Pi.single i (u i - w i) := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hji, hag j (by simp [hji])]
    have hs : syndrome u = localMap i (u i - w i) := by
      have hh := congrArg (syndrome (F := F)) he
      simpa [map_sub, (mem_code w).mp hw] using hh
    rw [hs]; exact ev_local i _
  · intro h
    obtain ⟨a, ha⟩ := (local_range i (syndrome u)).mpr h
    refine ⟨u - Pi.single i a, ?_, ?_⟩
    · rw [mem_code, map_sub, syndrome_single, ha, sub_self]
    · intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp [Pi.single_eq_of_ne hji]

/-- Explicit surjective section of the syndrome map, supported at `X` and `Y`. -/
def lift (v : Quad F) : Option F → Alphabet F :=
  Pi.single (some 0) (v.1, v.2.1) + Pi.single none (0, v.2.2)

@[simp] lemma syndrome_lift (v : Quad F) : syndrome (lift v) = v := by
  simp [lift, map_add, syndrome_single, localMap]

/-- Every projective direction, once. -/
def generator (s : Option F) : Fin 2 → F :=
  match s with
  | none => ![0, 1]
  | some t => ![1, t]

/-- The one-site error radius. -/
noncomputable def radius (F : Type) [Fintype F] : ℝ≥0 :=
  1 / (Fintype.card F + 1)

lemma radius_size : (1 - radius F) * (Fintype.card (Option F) : ℝ≥0) =
    (Fintype.card F : ℝ≥0) := by
  have hq : (0 : ℝ≥0) < Fintype.card F + 1 := by positivity
  have hr : radius F ≤ 1 := by
    unfold radius
    apply (div_le_one hq).mpr
    simp
  rw [tsub_mul, one_mul, Fintype.card_option]
  simp only [radius, Nat.cast_add, Nat.cast_one]
  rw [div_mul_cancel₀ _ (ne_of_gt hq)]
  exact add_tsub_cancel_right _ _

lemma erase_size (i : Option F) :
    (((Finset.univ : Finset (Option F)).erase i).card : ℝ≥0) ≥
      (1 - radius F) * Fintype.card (Option F) := by
  rw [radius_size]
  simp

lemma large_support (S : Finset (Option F))
    (hS : (S.card : ℝ≥0) ≥ (1 - radius F) * Fintype.card (Option F)) :
    S = Finset.univ ∨ ∃ i, S = Finset.univ.erase i := by
  rw [radius_size] at hS
  have hc : Fintype.card F ≤ S.card := by exact_mod_cast hS
  by_cases he : S = Finset.univ
  · exact Or.inl he
  · right
    obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
      by_contra! hall
      exact he (Finset.eq_univ_of_forall hall)
    refine ⟨i, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact fun h => hi (h ▸ hj)
    · simpa using hc

lemma ev_separates (v : Quad F) (h : ∀ i, ev i v = 0) : v = 0 := by
  have h0 := h none
  have h1 := h (some 0)
  have h2 := h (some 1)
  simp only [ev] at h0 h1 h2
  ext <;> simp_all

lemma ev_add (i : Option F) (v w : Quad F) : ev i (v + w) = ev i v + ev i w := by
  cases i <;> simp [ev]
  ring

lemma ev_smul (i : Option F) (a : F) (v : Quad F) :
    ev i (a • v) = a * ev i v := by
  cases i <;> simp [ev, smul_eq_mul]
  ring

lemma syndrome_comb (u : Fin 2 → Option F → Alphabet F) (s : Option F) :
    syndrome (genComb generator u s) =
      generator s 0 • syndrome (u 0) + generator s 1 • syndrome (u 1) := by
  have he : genComb generator u s = generator s 0 • u 0 + generator s 1 • u 1 := by
    funext i
    simp [genComb, Fin.sum_univ_two]
  rw [he, map_add, map_smul, map_smul]

lemma ev_comb (u : Fin 2 → Option F → Alphabet F) (s i : Option F) :
    ev i (syndrome (genComb generator u s)) =
      pairing s (ev i (syndrome (u 0))) (ev i (syndrome (u 1))) := by
  rw [syndrome_comb, ev_add, ev_smul, ev_smul]
  cases s <;> simp [generator, pairing]

lemma joint_erase_iff (u : Fin 2 → Option F → Alphabet F) (i : Option F) :
    ProximityGapP.pairJointAgreesOnP (code (F := F) : Set (Option F → Alphabet F)) (Finset.univ.erase i) u ↔
      ev i (syndrome (u 0)) = 0 ∧ ev i (syndrome (u 1)) = 0 := by
  classical
  constructor
  · rintro ⟨w, hw, hag⟩
    constructor
    · exact (agrees_erase_iff (u 0) i).mp ⟨w 0, hw 0, fun j hj => hag j hj 0⟩
    · exact (agrees_erase_iff (u 1) i).mp ⟨w 1, hw 1, fun j hj => hag j hj 1⟩
  · intro h
    have hex : ∀ k : Fin 2, ∃ w ∈ code (F := F),
        ∀ j ∈ Finset.univ.erase i, w j = u k j := by
      intro k
      apply (agrees_erase_iff (u k) i).mpr
      fin_cases k
      · exact h.1
      · exact h.2
    choose w hw hag using hex
    exact ⟨w, hw, fun j hj k => hag k j hj⟩

/-- Exact bridge, including full supports and all degenerate syndrome pairs. -/
theorem event_iff_incidence (u : Fin 2 → Option F → Alphabet F) (s : Option F) :
    genMCAEvent (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F)) (radius F) u s ↔
      IncidenceBad (syndrome (u 0)) (syndrome (u 1)) s := by
  classical
  constructor
  · rintro ⟨S, hS, ⟨w, hw, hag⟩, hnj⟩
    rcases large_support S hS with rfl | ⟨i, rfl⟩
    · have hcomb : syndrome (genComb generator u s) = 0 := by
        have he : w = genComb generator u s := funext (fun i => hag i (Finset.mem_univ i))
        exact he ▸ (mem_code w).mp hw
      have hn : ∃ i, ev i (syndrome (u 0)) ≠ 0 ∨ ev i (syndrome (u 1)) ≠ 0 := by
        by_contra! hz
        apply hnj
        refine ⟨u, ?_, fun _ _ _ => rfl⟩
        intro k
        change syndrome (u k) = 0
        apply ev_separates
        intro i
        fin_cases k
        · exact (hz i).1
        · exact (hz i).2
      obtain ⟨i, hi⟩ := hn
      refine ⟨i, ?_, hi⟩
      rw [← ev_comb, hcomb]
      cases i <;> simp [ev]
    · refine ⟨i, ?_, ?_⟩
      · rw [← ev_comb]
        exact (agrees_erase_iff _ i).mp ⟨w, hw, hag⟩
      · simpa only [joint_erase_iff, not_and_or] using hnj
  · rintro ⟨i, hh, hn⟩
    refine ⟨Finset.univ.erase i, erase_size i, ?_, ?_⟩
    · apply (agrees_erase_iff _ i).mpr
      rwa [ev_comb]
    · rw [joint_erase_iff]
      exact fun h => hn.elim (fun ha => ha h.1) (fun hb => hb h.2)

open Classical in
/-- Universal operational bad-seed count. -/
theorem base_count_le (hodd : (2 : F) ≠ 0) (u : Fin 2 → Option F → Alphabet F) :
    (Finset.univ.filter (genMCAEvent (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F)) (radius F) u)).card
      ≤ Fintype.card F := by
  simpa only [event_iff_incidence] using incidence_count_le hodd (syndrome (u 0)) (syndrome (u 1))

/-- The base extremizer has syndrome pair `(X², XY)`. -/
def baseStack : Fin 2 → Option F → Alphabet F :=
  ![lift (1, 0, 0), lift (0, 1, 0)]

lemma base_event_iff (s : Option F) :
    genMCAEvent (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F)) (radius F) baseStack s ↔ s ≠ some 0 := by
  rw [event_iff_incidence]
  simp only [baseStack, Matrix.cons_val_zero, Matrix.cons_val_one,
    syndrome_lift]
  constructor
  · rintro ⟨i, hh, hn⟩ hs
    subst s
    cases i with
    | none => simp [ev, pairing] at hh
    | some t =>
      simp [ev, pairing] at hh hn
      exact hn hh
  · intro hs
    cases s with
    | none => exact ⟨none, by simp [ev, pairing], by simp [ev]⟩
    | some t =>
      have ht : t ≠ 0 := by simpa using hs
      refine ⟨some t, ?_, Or.inl ?_⟩
      · simp [ev, pairing]; ring
      · simpa [ev] using pow_ne_zero 2 ht

open Classical in
lemma base_count_eq :
    (Finset.univ.filter (genMCAEvent (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F)) (radius F) baseStack)).card
      = Fintype.card F := by
  simp only [base_event_iff]
  rw [Finset.filter_ne']
  simp

#print axioms event_iff_incidence
#print axioms base_count_le
#print axioms base_count_eq
#print axioms agrees_erase_iff
#print axioms syndrome_lift
#print axioms large_support
end ConicGenerator
