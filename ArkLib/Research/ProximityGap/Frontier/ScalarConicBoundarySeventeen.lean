/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicOneTagComplete

/-! # The scalar construction already has error one over F17

Eighteen explicit sparse primal/dual certificates cover the whole projective
line. Each uses at most three scalar coordinates. The dual annihilates those
columns and separates one input syndrome, certifying operational nonjointness.
Finite arithmetic is checked by the kernel, not by native evaluation.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset Code ProximityGap.Jo26Gen
open scoped BigOperators NNReal ENNReal ProbabilityTheory
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def syndromeDual (w : Syn F) : Syn F →ₗ[F] F where
  toFun z := (∑ i, w.1 i * z.1 i) + dot w.2 z.2
  map_add' := by
    intro u v
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib,dot_add]
    ring
  map_smul' := by
    intro a u
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,dot_smul,RingHom.id_apply]
    rw [mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

structure SparseDualCertificate (F : Type) [Field F] where
  coords : Fin 3 → Coord F
  coeff : Fin 3 → F
  normal : Syn F

def SparseDualCertificate.Valid (c : SparseDualCertificate F) (u v : Syn F) (s : Option F) : Prop :=
  combSyn u v s = ∑ k : Fin 3, c.coeff k • column (c.coords k) ∧
  (∀ k : Fin 3, syndromeDual c.normal (column (c.coords k)) = 0) ∧
  (syndromeDual c.normal u ≠ 0 ∨ syndromeDual c.normal v ≠ 0)

instance (c : SparseDualCertificate F) (u v : Syn F) (s : Option F) :
    Decidable (c.Valid u v s) := by
  unfold SparseDualCertificate.Valid
  infer_instance

/-- A sparse explanation plus a separating parity functional gives the full
operational syndrome event, including its nonjointness clause. -/
theorem SparseDualCertificate.bad (c : SparseDualCertificate F) (u v : Syn F) (s : Option F)
    (hc : c.Valid u v s) : Bad u v s := by
  let E := Finset.univ.image c.coords
  refine ⟨E,?_,?_,?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · rw [hc.1]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    apply (mem_erasedSpace E _).mpr
    refine ⟨Pi.single (c.coords k) 1,?_,by simp⟩
    intro d hd
    have hne : d ≠ c.coords k := fun h => hd (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,h.symm⟩)
    simp [Pi.single_eq_of_ne hne]
  · have hvan : ∀ z ∈ erasedSpace E, syndromeDual c.normal z = 0 := by
      intro z hz
      obtain ⟨e,he,rfl⟩ := (mem_erasedSpace _ _).mp hz
      rw [checkMap_eq_sum E e he,map_sum]
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hd
      rw [map_smul,hc.2.1 k,smul_zero]
    exact hc.2.2.elim (fun h => Or.inl (fun hz => h (hvan u hz)))
      (fun h => Or.inr (fun hz => h (hvan v hz)))

/-- A universal upper probability bound, with a matching all-seed input pair. -/
theorem scalar_error_one_of_all_bad (h2 : (2 : F) ≠ 0) (u v : Syn F)
    (hb : ∀ s, Bad u v s) :
    epsMCAGen (generator (F := F)) (code (F := F) : Set (Coord F → F)) (radius F) = 1 := by
  classical
  apply le_antisymm
  · unfold epsMCAGen
    refine iSup_le fun w => ?_
    rw [Pr_uniform_eq_natCast_div]
    apply (ENNReal.div_le_iff (by simp) (by simp)).mpr
    simpa using (Nat.cast_le (α := ℝ≥0∞)).mpr (Finset.card_filter_le (s := Finset.univ)
      (p := genMCAEvent (generator (F := F)) (code (F := F) : Set (Coord F → F)) (radius F) w))
  · obtain ⟨wu,hwu⟩ := checkMap_surjective h2 u
    obtain ⟨wv,hwv⟩ := checkMap_surjective h2 v
    let w : Fin 2 → Coord F → F := ![wu,wv]
    have hs (s : Option F) : genMCAEvent (generator (F := F))
        (code (F := F) : Set (Coord F → F)) (radius F) w s := by
      rw [event_iff_bad]
      simpa only [w,Matrix.cons_val_zero,Matrix.cons_val_one,hwu,hwv] using hb s
    have h := le_iSup (fun w : Fin 2 → Coord F → F =>
        Pr_{let s ← $ᵖ (Option F)}[genMCAEvent (generator (F := F))
          (code (F := F) : Set (Coord F → F)) (radius F) w s]) w
    rw [Pr_uniform_eq_natCast_div] at h
    have hf : Finset.univ.filter (genMCAEvent (generator (F := F))
        (code (F := F) : Set (Coord F → F)) (radius F) w) = Finset.univ := by
      ext s
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      exact hs s
    rw [hf,Finset.card_univ,ENNReal.div_self (by simp) (by simp)] at h
    exact h

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def boundary17U : Syn (ZMod 17) := (Pi.single (some 9) 1,(0,13,11))
def boundary17V : Syn (ZMod 17) := (0,(1,10,0))
def boundary17Certificates : List (SparseDualCertificate (ZMod 17)) := [
  ⟨![(some 9,1), (some 10,1), (some 10,2)], ![1,1,16], (Pi.single (some 9) 1 + Pi.single (some 10) 9,(7,13,0))⟩,
  ⟨![(some 9,0), (some 10,1), (some 10,2)], ![1,16,1], (Pi.single (some 10) 9,(7,13,0))⟩,
  ⟨![(some 9,2), (none,0), (none,1)], ![1,7,10], (Pi.single (some 9) 15,(1,0,0))⟩,
  ⟨![(some 9,2), (some 0,1), (some 0,2)], ![1,16,1], (Pi.single (some 0) 10,(2,5,0))⟩,
  ⟨![(some 9,1), (some 7,1), (some 7,2)], ![1,14,3], (Pi.single (some 7) 7 + Pi.single (some 9) 10,(0,12,0))⟩,
  ⟨![(some 9,2), (some 0,0), (some 0,2)], ![1,7,10], (Pi.single (some 9) 4,(4,15,0))⟩,
  ⟨![(some 9,1), (some 10,0), (some 10,1)], ![1,12,5], (Pi.single (some 9) 6,(5,3,0))⟩,
  ⟨![(some 9,1), (some 10,0), (some 10,2)], ![1,14,3], (Pi.single (some 9) 4,(16,7,0))⟩,
  ⟨![(some 9,0), (some 8,0), (some 8,2)], ![1,13,4], (0,(15,2,0))⟩,
  ⟨![(some 9,0), (some 9,1), (some 9,2)], ![9,9,0], (0,(8,1,15))⟩,
  ⟨![(some 9,1), (some 8,0), (some 8,2)], ![1,4,13], (Pi.single (some 9) 15,(15,2,0))⟩,
  ⟨![(some 9,0), (some 10,0), (some 10,2)], ![1,3,14], (0,(16,7,0))⟩,
  ⟨![(some 9,0), (some 10,0), (some 10,1)], ![1,5,12], (0,(5,3,0))⟩,
  ⟨![(some 9,2), (some 14,1), (some 14,2)], ![1,6,11], (Pi.single (some 9) 3 + Pi.single (some 14) 8,(12,4,0))⟩,
  ⟨![(some 9,0), (some 7,1), (some 7,2)], ![1,3,14], (Pi.single (some 7) 7,(0,12,0))⟩,
  ⟨![(some 9,2), (some 16,0), (some 16,1)], ![1,4,13], (Pi.single (some 9) 7,(14,14,0))⟩,
  ⟨![(some 9,2), (some 0,0), (some 0,1)], ![1,3,14], (Pi.single (some 9) 9,(15,2,0))⟩,
  ⟨![(some 0,0), (some 0,1), (some 0,2)], ![12,9,13], (Pi.single (some 9) 1,(0,0,0))⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- All eighteen certificates are checked using exact kernel reduction. -/
theorem boundary17_certificates_valid : ∀ s : Option (ZMod 17),
    ∃ c ∈ boundary17Certificates, c.Valid boundary17U boundary17V s := by decide

/-- This concrete one-tag input pair is bad at every projective seed. -/
theorem boundary17_all_bad (s : Option (ZMod 17)) : Bad boundary17U boundary17V s := by
  obtain ⟨c,_,hc⟩ := boundary17_certificates_valid s
  exact c.bad _ _ _ hc

/-- The ordinary scalar construction has error one over F17. Hence its
q/(q+1) sharpness range cannot extend to every characteristic >=5 field of order >=17. -/
theorem canonical_scalar_error_f17 :
    letI := SampleableType.ofFintype (Option (ZMod 17))
    CoreDefinitions.mcaError (generator (F := ZMod 17)) (code (F := ZMod 17))
      (radius (ZMod 17) : ℝ) = 1 := by
  letI := SampleableType.ofFintype (Option (ZMod 17))
  rw [← ProximityGap.OperationalGeneratorJo26.epsMCAGen_eq_mcaError]
  exact scalar_error_one_of_all_bad (by decide) boundary17U boundary17V boundary17_all_bad

#print axioms SparseDualCertificate.bad
#print axioms boundary17_certificates_valid
#print axioms boundary17_all_bad
#print axioms canonical_scalar_error_f17
end ScalarConic
