/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ToCompPoly.Univariate.Raw.Horner
import ArkLib.Extensions.ToCompPoly.Univariate.Raw.Basic
import ArkLib.Extensions.ToCompPoly.Univariate.Raw.Fold

/-! # Kernel dependencies of HornerFold -/

run_cmd do
  for decl in [``CompPoly.CPolynomial.Raw.evalHornerSeeded_eq_evalHorner,
      ``CompPoly.CPolynomial.Raw.toPoly_subRaw,
      ``CompPoly.CPolynomial.Raw.map_toPoly_fractionSum,
      ``CompPoly.CPolynomial.Raw.size_fractionSum_le] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
