/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Data.MvPolynomial.BooleanSigned

/-! # Kernel dependencies of SignedCube -/

run_cmd do
  for decl in [``MvPolynomial.signedToBoolean_booleanToSigned,
      ``MvPolynomial.bind₁_MLE_halfShift,
      ``MvPolynomial.MLE_eval_signedToBoolean,
      ``MvPolynomial.degreeOf_bind₁_MLE_halfShift_le] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
