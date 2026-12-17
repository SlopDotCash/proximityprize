/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicSides

/-! # The two distinct factors of every scalar block edge -/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def leftVertex (k : Fin 3) : Fin 3 := ![0,0,1] k
def rightVertex (k : Fin 3) : Fin 3 := ![1,2,2] k
def edgeScale (k : Fin 3) : F := ![1,2,1] k
def otherFactor (i : Option F) (k : Fin 3) : Option F :=
  match i with
  | none => some k.val
  | some t => some (t + (k.val+1))

def pairSupport (i : Option F) (k : Fin 3) : Finset (Coord F) :=
  {(i,leftVertex k),(i,rightVertex k)}

def pairLift (i : Option F) (k : Fin 3) (a : F) : Coord F → F :=
  Pi.single (i,rightVertex k) a - Pi.single (i,leftVertex k) a

lemma edge_identity (i : Option F) (k : Fin 3) :
    vertex i (rightVertex k) - vertex i (leftVertex k) = edgeScale (F := F) k • side k i := by
  cases i <;> fin_cases k <;> ext <;>
    simp [vertex,leftVertex,rightVertex,edgeScale,side,smul_eq_mul] <;> ring

lemma edgeScale_ne (h2 : (2 : F) ≠ 0) (k : Fin 3) : edgeScale (F := F) k ≠ 0 := by
  fin_cases k <;> simpa [edgeScale] using h2

lemma otherFactor_ne (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (i : Option F) (k : Fin 3) :
    otherFactor i k ≠ i := by
  cases i with
  | none => simp [otherFactor]
  | some t =>
    simp only [otherFactor,ne_eq,Option.some.injEq]
    fin_cases k <;> norm_num <;> first
      | exact h2
      | exact h3
      | intro h; apply h2; linear_combination h
      | intro h; apply h3; linear_combination h

lemma ev_side (i : Option F) (k : Fin 3) :
    ev i (side k i) = 0 ∧ ev (otherFactor i k) (side k i) = 0 := by
  cases i <;> constructor <;> simp [ev,side,otherFactor] <;> ring

/-- A quadratic vanishing at the two factors is a multiple of their product. -/
lemma two_factor_span (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (i : Option F) (k : Fin 3) (z : Quad F)
    (hi : ev i z = 0) (hj : ev (otherFactor i k) z = 0) :
    ∃ a : F, z = a • side k i := by
  cases i with
  | none =>
    refine ⟨z.2.1,?_⟩
    simp only [ev,otherFactor] at hi hj
    ext <;> simp [side,smul_eq_mul,hi] <;> linear_combination hj - (k.val : F)^2 * hi
  | some t =>
    have hc : (k.val+1 : F) ≠ 0 := by
      fin_cases k <;> norm_num <;> assumption
    have hmid : z.2.1 = (2*t+(k.val+1))*z.1 := by
      apply mul_left_cancel₀ hc
      simp only [ev,otherFactor] at hi hj
      linear_combination hi-hj
    refine ⟨z.1,?_⟩
    ext <;> simp [side,smul_eq_mul]
    · linear_combination hmid
    · simp only [ev] at hi
      linear_combination hi + t*hmid

lemma checkMap_pairLift (i : Option F) (k : Fin 3) (a : F) :
    checkMap (pairLift i k a) = (0,a • (vertex i (rightVertex k)-vertex i (leftVertex k))) := by
  rw [pairLift,map_sub,checkMap_single,checkMap_single]
  ext <;> simp [column,smul_eq_mul] <;> ring

/-- Two-column agreement for zero-tag syndromes is exactly the intersection
of two distinct factor planes. -/
theorem zero_mem_pair_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (i : Option F) (k : Fin 3) (z : Quad F) :
    (0,z) ∈ erasedSpace (pairSupport i k) ↔
      ev i z = 0 ∧ ev (otherFactor i k) z = 0 := by
  constructor
  · intro hz
    obtain ⟨e,he,heq⟩ := (mem_erasedSpace _ _).mp hz
    have hlr : leftVertex k ≠ rightVertex k := by fin_cases k <;> decide
    have hlr' : (i,leftVertex k) ≠ (i,rightVertex k) := by simpa using hlr
    have hew : e = Pi.single (i,leftVertex k) (e (i,leftVertex k)) +
        Pi.single (i,rightVertex k) (e (i,rightVertex k)) := by
      funext c
      by_cases hl : c = (i,leftVertex k)
      · subst c; simp [Pi.single_eq_of_ne hlr']
      · by_cases hr : c = (i,rightVertex k)
        · subst c; simp [Pi.single_eq_of_ne hlr'.symm]
        · simp [Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hr,
            he c (by simp [pairSupport,hl,hr])]
    rw [hew,map_add,checkMap_single,checkMap_single] at heq
    have ht : e (i,leftVertex k)+e (i,rightVertex k)=0 := by
      have hh := congrArg (fun x : Syn F => x.1 i) heq
      simpa [column,smul_eq_mul] using hh
    have hz : z = e (i,rightVertex k) • (vertex i (rightVertex k)-vertex i (leftVertex k)) := by
      have hh := congrArg Prod.snd heq
      simp only [column,Prod.smul_mk,Prod.mk_add_mk] at hh
      rw [← hh]
      have ha : e (i,leftVertex k) = -e (i,rightVertex k) := by linear_combination ht
      rw [ha]
      module
    rw [hz,edge_identity,ev_smul,ev_smul,ev_smul,ev_smul,(ev_side i k).1,(ev_side i k).2]
    simp
  · rintro ⟨hi,hj⟩
    obtain ⟨a,rfl⟩ := two_factor_span h2 h3 i k z hi hj
    apply (mem_erasedSpace _ _).mpr
    refine ⟨pairLift i k (a/edgeScale k),?_,?_⟩
    · intro c hc
      have hl : c ≠ (i,leftVertex k) := by simpa [pairSupport] using fun h => hc (by simp [pairSupport,h])
      have hr : c ≠ (i,rightVertex k) := fun h => hc (by simp [pairSupport,h])
      simp [pairLift,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hr]
    · rw [checkMap_pairLift,edge_identity,smul_smul,div_mul_cancel₀ _ (edgeScale_ne h2 k)]

#print axioms otherFactor_ne
#print axioms zero_mem_pair_iff
end ScalarConic
