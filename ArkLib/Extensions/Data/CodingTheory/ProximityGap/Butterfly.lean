/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: František Silváši, Julian Sutherland, Ilia Vlasov, Dom Henderson, Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1832 at 5a8126f0384380c9ca4cafd86b8ef34e729c055d
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Folding

/-! # Indexed butterfly for iterated folds -/

@[expose] public section

namespace ProximityGap

open NNReal Finset Function
open scoped ProbabilityTheory
open scoped BigOperators LinearCode
open Code Affine ReedSolomon
open Polynomial Domain
open CosetFftDomain CosetFftDomainClass

variable {F : Type} [Field F] [DecidableEq F]

/-! ### The indexed butterfly

`butterfly` computes `iteratedFoldWord` by pairing each index with the index half a domain away.
It needs no `DecidableEq F` and no logarithm in the domain. It follows `foldAtPointRec` of the
WHIR formalization by Julian Sutherland, František Silváši and Dom Henderson (ArkLib pull request
#1669). -/

section Butterfly

variable {N : ℕ}

/-- The first of the two roots of the point at index `i`. -/
def butterflyLeft (i : Fin (2 ^ (N - 1))) : Fin (2 ^ N) :=
  ⟨i.val, i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩

/-- The opposite root lies half a domain away. -/
def butterflyRight (h : 0 < N) (i : Fin (2 ^ (N - 1))) : Fin (2 ^ N) :=
  ⟨i.val + 2 ^ (N - 1), by
    have hn : 2 ^ N = 2 ^ (N - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel h]
    omega⟩

/-- The two roots of a point are different indices. -/
theorem butterflyLeft_ne_butterflyRight (h : 0 < N) (i : Fin (2 ^ (N - 1))) :
    butterflyLeft i ≠ butterflyRight h i := by
  simp [butterflyLeft, butterflyRight]

omit [DecidableEq F] in
/-- Both roots of the point at index `i` square to point `i` of the next subdomain. -/
theorem sq_butterflyLeft_and_butterflyRight (D : SmoothCosetFftDomain N F) (h : 0 < N)
    (i : Fin (2 ^ (N - 1))) :
    D (butterflyLeft i) ^ 2 = D.subdomain 1 i ∧
      D (butterflyRight h i) ^ 2 = D.subdomain 1 i := by
  have he (j : Fin (2 ^ N)) (hj : j.val % 2 ^ (N - 1) = i.val) :
      D j ^ 2 = D.subdomain 1 i := by
    have hi : CosetFftDomainClass.sqFoldMapGen (i := 1) j = i := Fin.ext hj
    simpa only [hi, pow_one] using
      (CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen (ω := D) (i := 1) j).symm
  exact ⟨he _ (Nat.mod_eq_of_lt i.isLt), he _ (by simp [butterflyRight, Nat.mod_eq_of_lt i.isLt])⟩

omit [DecidableEq F] in
/-- Evaluate a sequence of binary folds by pairing indices from the two halves of each domain. -/
def butterfly (D : SmoothCosetFftDomain N F) (f : Fin (2 ^ N) → F) :
    (m : ℕ) → m ≤ N → (Fin m → F) → Fin (2 ^ (N - m)) → F
  | 0, _, _, i => f i
  | m + 1, hm, α, i =>
    let h : 0 < N - m := by omega
    let prev := butterfly D f m (by omega) (fun j => α j.castSucc)
    let a := prev (butterflyLeft i)
    let b := prev (butterflyRight h i)
    (a + b) / 2 + α (Fin.last m) * ((a - b) / (2 * D.subdomain m (butterflyLeft i)))

/-- `butterfly` computes the iterated binary fold. -/
theorem butterfly_eq_iteratedFoldWord (D : SmoothCosetFftDomain N F)
    (f : Fin (2 ^ N) → F) {m : ℕ} (hm : m ≤ N) (α : Fin m → F) :
    butterfly D f m hm α = iteratedFoldWord D f m α := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    have h : 0 < N - m := by omega
    obtain ⟨hl, hr⟩ := sq_butterflyLeft_and_butterflyRight (D.subdomain m) h i
    rw [iteratedFoldWord_succ',
      foldWord_k_1_of_sq_roots (butterflyLeft_ne_butterflyRight h i) hl hr, butterfly, ih]

end Butterfly

end ProximityGap
