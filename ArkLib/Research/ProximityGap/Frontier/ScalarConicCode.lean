/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ConicGeneratorOperational

/-! # Ordinary scalar conic code

Three scalar coordinates per projective block. Tags are parity-check coordinates.
The received alphabet is `F`, and the width-two alphabet is `Fin 2 → F`.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset Code ProximityGap.Jo26Gen
open scoped BigOperators NNReal ENNReal ProbabilityTheory
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
abbrev Coord (F : Type) := Option F × Fin 3
abbrev Syn (F : Type) := (Option F → F) × Quad F

def vertex (i : Option F) (k : Fin 3) : Quad F :=
  match i with
  | none => ![(0,0,0), (0,1,0), (0,2,2)] k
  | some t => ![(0,0,0), (1,2*t+1,t*(t+1)), (2,4*t+4,2*t*(t+2))] k

def column (c : Coord F) : Syn F := (Pi.single c.1 1, vertex c.1 c.2)

def checkMap : (Coord F → F) →ₗ[F] Syn F where
  toFun u := ∑ c, u c • column c
  map_add' := by intro u v; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intro a u; simp [Finset.smul_sum, smul_smul]

def code : Submodule F (Coord F → F) := LinearMap.ker checkMap

@[simp] lemma checkMap_single (c : Coord F) (a : F) :
    checkMap (Pi.single c a) = a • column c := by
  classical
  change (∑ d, (Pi.single c a : Coord F → F) d • column d) = _
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hd; simp [Pi.single_eq_of_ne hd]
  · simp

/-- A sparse error with zero tags, representing `L_i(aX+bY)`. -/
def localLift (i : Option F) (a : Alphabet F) : Coord F → F :=
  let t := i.getD 0
  let b := if i = none then a.1 - a.2 else (t+2)*a.1-a.2
  let c := if i = none then a.2/2 else (a.2-(t+1)*a.1)/2
  Pi.single (i,0) (-b-c) + Pi.single (i,1) b + Pi.single (i,2) c

lemma checkMap_localLift (h2 : (2 : F) ≠ 0) (i : Option F) (a : Alphabet F) :
    checkMap (localLift i a) = (0, localMap i a) := by
  simp only [localLift, map_add, checkMap_single]
  cases i <;> ext <;> simp [column, vertex, localMap, Pi.single_apply, smul_eq_mul]
  all_goals (try split_ifs) <;> simp_all <;> field_simp <;> ring

lemma localLift_off (i : Option F) (a : Alphabet F) (c : Coord F) (h : c.1 ≠ i) :
    localLift i a c = 0 := by
  have h0 : c ≠ (i,0) := fun he => h (congrArg Prod.fst he)
  have h1 : c ≠ (i,1) := fun he => h (congrArg Prod.fst he)
  have h2 : c ≠ (i,2) := fun he => h (congrArg Prod.fst he)
  simp [localLift, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

def lift (v : Quad F) : Coord F → F :=
  localLift (some 0) (v.1,v.2.1) + localLift none (0,v.2.2)

@[simp] lemma checkMap_lift (h2 : (2 : F) ≠ 0) (v : Quad F) :
    checkMap (lift v) = (0,v) := by
  rw [lift, map_add, checkMap_localLift h2, checkMap_localLift h2]
  ext <;> simp [localMap]

/-- All parity-check coordinates are reached by ordinary scalar words. -/
theorem checkMap_surjective (h2 : (2 : F) ≠ 0) :
    Function.Surjective (checkMap (F := F)) := by
  rintro ⟨tag,z⟩
  let w : Coord F → F := ∑ i, Pi.single (i,0) (tag i)
  have hv (i : Option F) : vertex i (0 : Fin 3) = 0 := by cases i <;> rfl
  have hw : checkMap w = (tag,0) := by
    simp only [w, map_sum, checkMap_single, column, hv, Prod.smul_mk, smul_zero]
    apply Prod.ext
    · simp only [Prod.fst_sum]
      funext i
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
    · simp only [Prod.snd_sum, Finset.sum_const_zero]
  refine ⟨w + lift z, ?_⟩
  rw [map_add, hw, checkMap_lift h2]
  simp

/-- The span of columns in an erased set, as images of supported scalar errors. -/
def erasedSpace (E : Finset (Coord F)) : Submodule F (Syn F) :=
  Submodule.map checkMap (Submodule.pi (Eᶜ : Set (Coord F)) (fun _ => ⊥))

lemma mem_erasedSpace (E : Finset (Coord F)) (z : Syn F) :
    z ∈ erasedSpace E ↔ ∃ e : Coord F → F, (∀ c ∉ E, e c = 0) ∧ checkMap e = z := by
  simp [erasedSpace, Submodule.mem_map, Submodule.mem_pi]

/-- Exact operational dictionary, including the empty erased set. -/
theorem agrees_iff (u : Coord F → F) (E : Finset (Coord F)) :
    (∃ w ∈ code (F := F), ∀ c ∈ Eᶜ, w c = u c) ↔ checkMap u ∈ erasedSpace E := by
  rw [mem_erasedSpace]
  constructor
  · rintro ⟨w,hw,hag⟩
    refine ⟨u-w, ?_, ?_⟩
    · intro c hc; simp [hag c (by simpa using hc)]
    · change checkMap w = 0 at hw
      simp [map_sub, hw]
  · rintro ⟨e,he,hz⟩
    refine ⟨u-e, ?_, ?_⟩
    · change checkMap (u-e) = 0
      simp [map_sub, hz]
    · intro c hc; simp [he c (by simpa using hc)]

lemma erasedSpace_mono {E D : Finset (Coord F)} (h : E ⊆ D) :
    erasedSpace (F := F) E ≤ erasedSpace D := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := (mem_erasedSpace E z).mp hz
  exact (mem_erasedSpace D _).mpr ⟨e,fun c hc => he c (fun hE => hc (h hE)),rfl⟩

/-- Removing unused columns preserves nonjointness. -/
theorem shrink_nonjoint {E D : Finset (Coord F)} (h : E ⊆ D) (u v : Syn F)
    (hn : u ∉ erasedSpace D ∨ v ∉ erasedSpace D) :
    u ∉ erasedSpace E ∨ v ∉ erasedSpace E := by
  rcases hn with hu | hv
  · exact Or.inl (fun he => hu (erasedSpace_mono h he))
  · exact Or.inr (fun he => hv (erasedSpace_mono h he))

#print axioms checkMap_localLift
#print axioms checkMap_surjective
#print axioms agrees_iff
#print axioms shrink_nonjoint
end ScalarConic
