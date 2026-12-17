/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThree
import Batteries.Tactic.OpenPrivate

/-! # Triangular contact reduction within one homogeneous jet grade

The reduction of `TriangularContact.rank_le_budget` preserves total jet degree.
Restrict its spanning family to one grade before counting scalar coefficients.
-/
set_option autoImplicit false
namespace ProximityGap.TriangularContact
open Module Finset
open private remaining decreases Plan.sound Tail.map_mem
  from ArkLib.Research.ProximityGap.Frontier.TriangularContact
noncomputable section
variable {R F M : Type*} [CommRing R] [Field F] [AddCommGroup M] [Module F M]
/-- The contact output of exactly one total jet degree. -/
def gradeOutput (s : Caps) (t : ℕ) (q : Chart R) (f : R →+ M) : Set M :=
  {y | ∃ e, Fits s e ∧ e.total = t ∧ ∃ n : ℕ, f (q.T^n * col q e) = y}
/-- Remaining parameter powers in the selected grade. -/
def gradeBudget (s : Caps) (m t : ℕ) : ℕ :=
  ∑ j : ↥((jets s).filter (fun e => e.total = t)), (m - depth s m j.val)
/-- Triangular reduction stays in one grade, including all of its tail terms. -/
theorem rank_le_grade (s : Caps) (m t : ℕ) (q : Chart R) (f : R →+ M)
    (hf : ∀ P : R, q.T^m ∣ P → f P = 0) :
    finrank F (Submodule.span F (gradeOutput s t q f)) ≤ gradeBudget s m t := by
  classical
  let J := Σ j : ↥((jets s).filter (fun e => e.total = t)), Fin (m - depth s m j.val)
  let vec : J → M := fun j => f (q.T^j.2.val * col q j.1.val)
  let S := Submodule.span F (Set.range vec)
  have red (e : Jet) (he : Fits s e) (het : e.total = t) (n : ℕ) : f (q.T^n * col q e) ∈ S := by
    induction hn : remaining s e using Nat.strong_induction_on generalizing e n with
    | ind d ih =>
      by_cases h : n < m - depth s m e
      · exact Submodule.subset_span (show f (q.T^n * col q e) ∈ Set.range vec from
          ⟨⟨⟨e,mem_filter.mpr ⟨mem_jets.mpr he,het⟩⟩,⟨n,h⟩⟩, rfl⟩)
      obtain ⟨z,c,u,k,hp,hk,hz,hc,hu⟩ := depth_spec he m
      obtain ⟨v,hv,dv⟩ := Plan.sound hp q
      have kill : f (q.T^n * (col q e + v)) = 0 := by
        apply hf
        apply dvd_trans (pow_dvd_pow q.T (show m ≤ n+k by omega))
        rw [pow_add]
        exact mul_dvd_mul (dvd_refl _) dv
      rw [mul_add, map_add] at kill
      rw [eq_neg_of_add_eq_zero_left kill]
      apply S.neg_mem
      apply Tail.map_mem hv f S n
      intro j hj l
      have hj' : Fits s j := by
        have hh := hj.1
        unfold Fits
        rw [hh]
        have := he.1
        unfold Jet.Later at hj
        omega
      exact ih _ ((decreases he hz hj).trans_eq hn) j hj' (hj.1.trans het) l rfl
  have le : Submodule.span F (gradeOutput s t q f) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,het,n,rfl⟩
    exact red e he het n
  let : Module.Finite F S := Module.Finite.span_of_finite F (Set.finite_range vec)
  refine (Submodule.finrank_mono le).trans ?_
  change (Set.range vec).finrank F ≤ _
  refine (finrank_range_le_card (R := F) vec).trans ?_
  simp only [J, Fintype.card_sigma, Fintype.card_fin, gradeBudget, le_refl]

#print axioms rank_le_grade
end
end ProximityGap.TriangularContact

namespace ProximityGap.ThirdTriangularGrade
open TriangularContact TriangularThree Finset ThirdOrderAllWidthLists
open private point from ArkLib.Research.ProximityGap.Frontier.TriangularThree
noncomputable section
/-- One homogeneous layer of the triangular order-three rank bound. -/
def rankCount (m W t : ℕ) : ℕ :=
  sumTo (fun a => sumTo (fun j => sumTo (fun i =>
    if a+j+i ≤ t then
      m-(t-a-j-i)-min (3*(t-a-j-i)) (allowance W i j a) else 0)
    (W+1-3*a-2*j)) ((W-3*a)/2+1)) (W/3+1)
private abbrev Index := Σ _ : ℕ, Σ _ : ℕ, ℕ
private def board (W : ℕ) : Finset Index :=
  (range (W/3+1)).sigma fun a =>
    (range ((W-3*a)/2+1)).sigma fun j => range (W+1-3*a-2*j)
private def price (m W t : ℕ) (p : Index) : ℕ :=
  if p.1+p.2.1+p.2.2 ≤ t then
    m-(t-p.1-p.2.1-p.2.2)-min (3*(t-p.1-p.2.1-p.2.2))
      (allowance W p.2.2 p.2.1 p.1) else 0
/-- The abstract homogeneous reduction has an explicitly computable cost. -/
theorem budget_le_count (m W t : ℕ) :
    gradeBudget (caps W t) m t ≤ rankCount m W t := by
  classical
  let J := ↥((jets (caps W t)).filter (fun e => e.total = t))
  let key (e : J) : Index := ⟨e.val.a,e.val.j,e.val.i⟩
  have inj : Function.Injective key := by
    rintro ⟨⟨b,i,j,a,r⟩,he⟩ ⟨⟨b',i',j',a',r'⟩,hf⟩ eq
    have h₁ := (mem_jets.mp (mem_filter.mp he).1).2.2.1
    have h₂ := (mem_jets.mp (mem_filter.mp hf).1).2.2.1
    have ht₁ := (mem_filter.mp he).2
    have ht₂ := (mem_filter.mp hf).2
    change r ≤ 0 at h₁
    change r' ≤ 0 at h₂
    have ea : a=a' := congrArg (fun p : Index => p.1) eq
    have ej : j=j' := congrArg (fun p : Index => p.2.1) eq
    have ei : i=i' := congrArg (fun p : Index => p.2.2) eq
    simp only [Jet.total,Jet.pos] at ht₁ ht₂
    have eb : b=b' := by omega
    have er : r=r' := by omega
    subst a' j' i' b' r'
    rfl
  calc
    _ ≤ ∑ p ∈ board W, price m W t p := by
      unfold gradeBudget
      refine sum_le_sum_of_injOn key inj.injOn ?_ ?_ (fun _ _ _ => Nat.zero_le _)
      · intro p hp
        obtain ⟨e,_,rfl⟩ := mem_image.mp hp
        have he := mem_jets.mp (mem_filter.mp e.property).1
        simp only [Fits,caps,Jet.wt] at he
        simp only [board,key,mem_sigma,mem_range]
        omega
      · intro e _
        have he := mem_jets.mp (mem_filter.mp e.property).1
        have ht := (mem_filter.mp e.property).2
        have hr : e.val.r = 0 := Nat.eq_zero_of_le_zero he.2.2.1
        have hb : e.val.b = t-e.val.a-e.val.j-e.val.i := by
          simp only [Jet.total,Jet.pos,hr] at ht
          omega
        have ha : e.val.a+e.val.j+e.val.i ≤ t := by
          simp only [Jet.total,Jet.pos] at ht
          omega
        have hp := point m (⟨e.val,(mem_filter.mp e.property).1⟩ : ↥(jets (caps W t)))
        simpa only [price,key,ite_eq_left ha,← hb] using hp
    _ = rankCount m W t := by
      simp only [rankCount,sumTo_eq,board,sum_sigma,price]
#print axioms budget_le_count
end
end ProximityGap.ThirdTriangularGrade
