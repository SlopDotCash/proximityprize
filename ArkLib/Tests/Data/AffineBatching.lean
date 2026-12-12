/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Data.MvPolynomial.BatchingProbability

/-! # Kernel dependencies of AffineBatching -/

run_cmd do
  for decl in [``Probability.prob_affine_dotProduct_eq_zero_le,
      ``Probability.prob_affine_batch_eq_zero_le,
      ``Probability.prob_MLE_affine_batch_eq_zero_le] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
