/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aryaethn

Adapted from Verified-zkEVM/ArkLib PR #1628 (38480091dcc93aafdbc6e42b2d81f1e406d3671e).
-/

import Lean.Util.CollectAxioms
import
 ArkLib.Extensions.OracleReduction.Security.CoordinateWiseSpecialSoundness.LayoutBlockFinderContract

/-! # A computably sampled block with error 11/15 and cost 4 -/

open CoordinateWise
open scoped ENNReal NNReal

namespace LayoutBlockFinderContractTest

/-- The alphabet of coordinate `0` is `Fin 5`, that of coordinate `1` is `Fin 3`. -/
def alph : Fin 2 → Type
  | 0 => Fin 5
  | 1 => Fin 3

local instance : ∀ u, DecidableEq (alph u)
  | 0 => inferInstanceAs (DecidableEq (Fin 5))
  | 1 => inferInstanceAs (DecidableEq (Fin 3))

local instance : ∀ u, Fintype (alph u)
  | 0 => inferInstanceAs (Fintype (Fin 5))
  | 1 => inferInstanceAs (Fintype (Fin 3))

local instance : ∀ u, FinEnum (alph u)
  | 0 => inferInstanceAs (FinEnum (Fin 5))
  | 1 => inferInstanceAs (FinEnum (Fin 3))

local instance : ∀ u, Nonempty (alph u)
  | 0 => inferInstanceAs (Nonempty (Fin 5))
  | 1 => inferInstanceAs (Nonempty (Fin 3))

def k : Fin 2 → ℕ := ![3, 2]

abbrev block : Block := ⟨2, alph, k⟩

/-- The points of the block have the computable sampler of their `FinEnum` instance. -/
example : SampleableType block.Point := inferInstance

/-- The error of the block is `2/5 + 1/3 = 11/15`. -/
theorem error_block : block.error = 11 / 15 := by
  simp only [Block.error, Fin.sum_univ_two]
  have h5 : Fintype.card (alph 0) = 5 := by decide
  have h3 : Fintype.card (alph 1) = 3 := by decide
  simp only [k, h5, h3]
  norm_num

/-- VCVio's block finder of the block meets the finder contract at error `11/15` and cost `4`,
evaluated from the statement of `Block.isFinder_blockFinder`. -/
example : Rewinding.IsFinder
    (fun ρ X => IsBlockSpecialSound block.threshold X ∧ ∀ c ∈ X, ρ c = true)
    (OracleComp.blockFinder (S := block.Alphabet) block.threshold)
    (((11 / 15 : ℚ≥0) : ℝ≥0) : ℝ≥0∞) 4 := by
  have h := block.isFinder_blockFinder
  rw [error_block, show block.arity = 4 by decide] at h
  exact_mod_cast h

end LayoutBlockFinderContractTest

run_cmd do
  for decl in [``CoordinateWise.Block.isFinder_blockFinder] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
