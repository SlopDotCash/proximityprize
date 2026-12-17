/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (851245c6dfdeb4f8983103f7cb1393b75b82e0f5).
-/

import ArkLib.Extensions.Data.Lattices.CyclotomicRing.NormBounds.NegacyclicSpectrum

/-!
# Negacyclic multiplication in dimension two

Multiplying $3 + 2X$ by $X$ gives $-2 + 3X$ modulo $X^2 + 1$.
Both odd frequencies of $X$ have magnitude one, so the bound is tight.

Parts of this file were produced with OpenAI Codex.
-/

open ArkLib.Lattices.CyclotomicModulus

example :
    ∑ j : Fin 2, ((![(-2), 3] j : ℤ) : ℝ) ^ 2 ≤
      (1 : ℝ) ^ 2 * ∑ j : Fin 2, ((![3, 2] j : ℤ) : ℝ) ^ 2 := by
  refine NegacyclicSpectrum.sum_sq_le_of_spectrum_le (d := 2) (c := ![0, 1]) (by decide)
    Complex.isPrimitiveRoot_I ?_ ?_
  · refine ⟨2, ?_⟩
    norm_num [NegacyclicSpectrum.reprPoly, Fin.sum_univ_two]
    ring
  · intro k _
    simp [NegacyclicSpectrum.spectrum, Fin.sum_univ_two, norm_pow]
