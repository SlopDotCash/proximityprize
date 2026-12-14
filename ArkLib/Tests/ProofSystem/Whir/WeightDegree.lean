/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Whir.Spec.WeightDegree

/-! # WHIR weight and partial substitution degree bounds -/

run_cmd do
  for decl in [``Whir.Spec.Utils.composePolynomials_degree,
      ``Whir.Spec.Utils.eval₂_C_mem_restrictDegree,
      ``Whir.Spec.Utils.whirWeightPolynomial_mem_restrictDegree,
      ``Whir.Spec.Utils.eval₂_vappend_C_X_mem_restrictDegree_one] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
