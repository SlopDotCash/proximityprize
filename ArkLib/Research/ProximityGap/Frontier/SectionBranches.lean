/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Batteries.Tactic.OpenPrivate
import ArkLib.Research.ProximityGap.Frontier.SectionLeading
import ArkLib.Research.ProximityGap.Frontier.SectionChart
import ArkLib.Research.ProximityGap.Frontier.SectionFraction

/-! # Filtered coordinate rings, one fraction and three local equations -/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert
open MvPolynomial Module
open private finite_slice mem_slice from ArkLib.Research.ProximityGap.Frontier.SectionHilbert

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

def levels (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (d w r : ℕ) : Submodule K A :=
  (slice K (fun j : Fin 5 => j.val) (d*r) (w*r) 0 0).map φ.toLinearMap

variable (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (d w : ℕ)

theorem levels_mono : Monotone (levels φ d w) := by
  intro r s h
  apply Submodule.map_mono
  intro P hP i hi
  have hh : i ∈ indices (fun j : Fin 5 => j.val) (d*r) (w*r) 0 0 := hP hi
  exact ⟨hh.1.trans (Nat.mul_le_mul_left d h),hh.2.trans (Nat.mul_le_mul_left w h)⟩

theorem levels_finite (r : ℕ) : FiniteDimensional K (levels φ d w r) := by
  have hf := finite_slice (fun j : Fin 5 => j.val) (d*r) (w*r) K 0 0
  unfold levels
  infer_instance

theorem levels_one : (1:A) ∈ levels φ d w 0 := by
  refine ⟨1,?_,map_one φ⟩
  change (1 : MvPolynomial (Fin 5) K) ∈ slice K (fun j : Fin 5 => j.val) (d*0) (w*0) 0 0
  rw [mem_slice _ _ _ (one_ne_zero : (1 : MvPolynomial (Fin 5) K) ≠ 0)]
  have zero (a : Fin 5 → ℕ) : weightedTotalDegree a (1 : MvPolynomial (Fin 5) K) = 0 := by
    have h := weightedTotalDegree_mul a (1 : MvPolynomial (Fin 5) K) 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  simp [deg,zero]

theorem levels_mul {r s : ℕ} {x y : A} (hx : x ∈ levels φ d w r) (hy : y ∈ levels φ d w s) :
    x*y ∈ levels φ d w (r+s) := by
  obtain ⟨P,hP,rfl⟩ := hx
  obtain ⟨Q,hQ,rfl⟩ := hy
  refine ⟨P*Q,?_,map_mul φ P Q⟩
  by_cases hp : P = 0
  · rw [hp,zero_mul]; exact Submodule.zero_mem _
  by_cases hq : Q = 0
  · rw [hq,mul_zero]; exact Submodule.zero_mem _
  change P ∈ slice K (fun j : Fin 5 => j.val) (d*r) (w*r) 0 0 at hP
  change Q ∈ slice K (fun j : Fin 5 => j.val) (d*s) (w*s) 0 0 at hQ
  change P*Q ∈ slice K (fun j : Fin 5 => j.val) (d*(r+s)) (w*(r+s)) 0 0
  rw [mem_slice _ _ _ hp] at hP
  rw [mem_slice _ _ _ hq] at hQ
  rw [mem_slice _ _ _ (mul_ne_zero hp hq)]
  simp only [Nat.zero_add,deg,Nat.mul_add] at hP hQ ⊢
  rw [weightedTotalDegree_mul _ _ _ hp hq,weightedTotalDegree_mul _ _ _ hp hq]
  exact ⟨Nat.add_le_add hP.1 hQ.1,Nat.add_le_add hP.2 hQ.2⟩

private theorem graphExtend (F : ℕ → Submodule K A) (t : A) {x : A} {r : ℕ}
    (h : ∀ s y, y ∈ F s → x*y ∈ graph F t (r+s))
    {s : ℕ} {y : A} (hy : y ∈ graph F t s) : x*y ∈ graph F t (r+s) := by
  induction s generalizing y with
  | zero => exact h _ _ hy
  | succ s ih =>
    rw [graph] at hy
    obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add]
    refine Submodule.add_mem _ (h _ _ hu) ?_
    change x*(t*v) ∈ graph F t (r+s+1)
    rw [mul_left_comm,graph]
    exact Submodule.mem_sup_right ⟨x*v,ih hv,rfl⟩

theorem graph_mul (t : A) {r s : ℕ} {x y : A}
    (hx : x ∈ graph (levels φ d w) t r) (hy : y ∈ graph (levels φ d w) t s) :
    x*y ∈ graph (levels φ d w) t (r+s) := by
  refine graphExtend _ _ (fun i v hv => ?_) hy
  rw [mul_comm,Nat.add_comm]
  exact graphExtend _ _ (fun j u hu => graph_base _ _ _ (levels_mul φ d w hv hu)) hx

/-- Under the local branch hypothesis for three equations of cost k,
produce exactly the numerical input required by SectionPopulation.
The two multiplications by S and t*S are charged at levels 1 and 2. -/
theorem branchEstimate {T : Type*} [Fintype T] [DecidableEq T] (t S u x y z : A)
    (k : ℕ) (hs : Function.Injective (fun a : A => S*a))
    (hS : S ∈ levels φ d w 1) (hN : t*S ∈ levels φ d w 2)
    (hu : u ∈ levels φ d w 1)
    (hx : x ∈ graph (levels φ d w) t k)
    (hy : y ∈ graph (levels φ d w) t k)
    (hz : z ∈ graph (levels φ d w) t k)
    (p : T → A →ₐ[K] MvPowerSeries (Fin 3) K)
    (px : ∀ i, p i x = MvPowerSeries.X 0) (py : ∀ i, p i y = MvPowerSeries.X 1)
    (pz : ∀ i, p i z = MvPowerSeries.X 2)
    (ev : T → A →ₐ[K] K) (evp : ∀ i a, MvPowerSeries.constantCoeff (p i a) = ev i a)
    (inj : Function.Injective (fun i => ev i u)) :
    ∃ L E : ℕ, ∀ r : ℕ, 108*Fintype.card T*r^3 ≤
      1728*hilbert φ d w (k*r+L) + E*(r+1)^2 := by
  refine ⟨Fintype.card T+1,0,fun r => ?_⟩
  let F := levels φ d w
  let n := k*r+Fintype.card T
  have hf := levels_finite φ d w
  have hm := levels_mono φ d w
  have hg := graph_finite F t hf
  have hn := graph_mono F t hm
  have low : Fintype.card T * r^3 ≤ 6 * finrank K (graph F t n) :=
    branchLower _ hg hn (graph_base _ _ _ (levels_one φ d w)) u
      (fun i a ha => by rw [Nat.add_comm]; exact graph_mul φ d w t (graph_base _ _ _ hu) ha)
      x y z k (fun _ _ => graph_mul φ d w t hx)
      (fun _ _ => graph_mul φ d w t hy) (fun _ _ => graph_mul φ d w t hz)
      p px py pz ev evp inj r
  have upper := fractionBound F t S hf hs
    (fun i a ha => by rw [Nat.add_comm]; exact levels_mul φ d w hS ha)
    (fun i a ha => by rw [Nat.add_comm]; exact levels_mul φ d w hN ha) n
  have hF : FiniteDimensional K (F (n+1)) := hf _
  have hG := hg (n+1)
  have hi := Submodule.finrank_mono (hn (show n ≤ n+1 by omega))
  have hj : finrank K (F n) ≤ finrank K (F (n+1)) := Submodule.finrank_mono (hm (show n ≤ n+1 by omega))
  rw [← Nat.add_assoc,zero_mul,Nat.add_zero]
  change _ ≤ 1728 * finrank K (F (n+1))
  linarith only [low,upper,hi,hj,Nat.zero_le (finrank K (F (n+1)))]

#print axioms branchEstimate
end ProximityGap.SectionHilbert
