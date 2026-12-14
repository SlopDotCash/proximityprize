/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Data.Fraction
import ArkLib.Extensions.Data.Finset.SumFiber
import ArkLib.Extensions.Data.Polynomial.PartialFractions
import ArkLib.Extensions.Data.Polynomial.TaggedTuple
import ArkLib.Extensions.Data.Polynomial.TaggedTupleProbability
import ArkLib.Extensions.ToMathlib.List.Count
import ArkLib.Extensions.Data.Vector.Histogram
import ArkLib.Extensions.Data.Vector.Lookup
import ArkLib.Extensions.Data.Vector.LookupNormalization

/-! # Kernel dependencies of LookupAlgebra -/

run_cmd do
  for decl in [``FractionPair.sum_flatten_numerator_eq_zero,
      ``PartialFractions.clearedNumerator_eq_zero_iff,
      ``PartialFractions.natDegree_clearedNumerator_le,
      ``TaggedTuple.Schema.polynomial_injective,
      ``TaggedTuple.Schema.prob_fingerprint_balanced_le,
      ``Vector.sumFiber_cast_histogram,
      ``Vector.perm_of_cast_count_eq_of_length_lt_char,
      ``Vector.sumFiber_normalizedLookupWeights_of_length_lt_char] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
