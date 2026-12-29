/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Comparing Inverse Squares Across Projective Charts

Formalizes the exact algebraic identities behind comparing inverse square roots
across two distinct finite branch sites `t, r`, showing that the product of the
difference factor and the ratio-difference factor eliminates `t` up to a scalar
and individual vertex factors, and that the quotient of the sum and difference
ratio factors recovers `x - y` up to squares.

Main results:
- `paley_root_chart_recover`: `s_x * (2 * u_x) = s_x^2 + d` and
  `s_x * (2 * c_x) = s_x^2 - d` where `s_x = u_x + c_x` and `d = r - t`.
- `paley_root_chart_identity`: the cleared-denominator comparison identity
  `2 * s_x * s_y * (u_x - u_y) * (u_x * c_y - u_y * c_x) =
  -d * (s_x - s_y)^2 * (c_x + c_y)`.
- `paley_root_chart_s_injective`: if `s_x = s_y` and `s_x ≠ 0` in a field of
  characteristic not `2`, then `x = y`.
- `paley_root_chart_ratio_product`:
  `(u_x * c_y + u_y * c_x) * (u_x * c_y - u_y * c_x) = d * (y - x)`.
- `paley_root_chart_inf_degree_even`: if every finite vertex degree in a
  multigraph is even and the sum of all degrees is even, then the infinite
  vertex degree is even.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- From `u^2 = x - t`, `c^2 = x - r`, `s = u + c`, and `d = r - t`, we recover
`u` and `c` from `s` via `s * (2 * u) = s^2 + d` and `s * (2 * c) = s^2 - d`. -/
theorem paley_root_chart_recover {R : Type*} [CommRing R]
    (x t r u c s d : R)
    (hu : u ^ 2 = x - t) (hc : c ^ 2 = x - r)
    (hs : s = u + c) (hd : d = r - t) :
    s * (2 * u) = s ^ 2 + d ∧ s * (2 * c) = s ^ 2 - d := by
  subst hs hd
  constructor
  · linear_combination hu - hc
  · linear_combination hc - hu

/-- Exact cleared-denominator comparison identity across two finite branch sites
`t` and `r`: multiplying `(u_x - u_y) * (u_x / c_x - u_y / c_y)` by
`2 * s_x * s_y * c_x * c_y` eliminates `t` except for `d = r - t` and the
factor `(s_x - s_y)^2 * (c_x + c_y)`. -/
theorem paley_root_chart_identity {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (x y t r u_x c_x u_y c_y s_x s_y d : K)
    (hux : u_x ^ 2 = x - t) (hcx : c_x ^ 2 = x - r)
    (huy : u_y ^ 2 = y - t) (hcy : c_y ^ 2 = y - r)
    (hsx : s_x = u_x + c_x) (hsy : s_y = u_y + c_y)
    (hd : d = r - t) (hsx_ne : s_x ≠ 0) (hsy_ne : s_y ≠ 0) :
    2 * s_x * s_y * (u_x - u_y) * (u_x * c_y - u_y * c_x) =
      -d * (s_x - s_y) ^ 2 * (c_x + c_y) := by
  have hx : u_x ^ 2 - c_x ^ 2 = d := by rw [hux, hcx, hd]; ring
  have hy : u_y ^ 2 - c_y ^ 2 = d := by rw [huy, hcy, hd]; ring
  have hsx_d : s_x * (u_x - c_x) = d := by
    rw [hsx]; linear_combination hx
  have hsy_d : s_y * (u_y - c_y) = d := by
    rw [hsy]; linear_combination hy
  have h2ux : 2 * u_x * s_x = s_x ^ 2 + d := by
    linear_combination (paley_root_chart_recover x t r u_x c_x s_x d hux hcx hsx hd).1
  have h2cx : 2 * c_x * s_x = s_x ^ 2 - d := by
    linear_combination (paley_root_chart_recover x t r u_x c_x s_x d hux hcx hsx hd).2
  have h2uy : 2 * u_y * s_y = s_y ^ 2 + d := by
    linear_combination (paley_root_chart_recover y t r u_y c_y s_y d huy hcy hsy hd).1
  have h2cy : 2 * c_y * s_y = s_y ^ 2 - d := by
    linear_combination (paley_root_chart_recover y t r u_y c_y s_y d huy hcy hsy hd).2
  have hstep1 :
      2 * s_x * s_y * (u_x - u_y) = (s_x - s_y) * (s_x * s_y - d) := by
    linear_combination s_y * h2ux - s_x * h2uy
  have hstep2 :
      2 * s_x * s_y * (u_x * c_y - u_y * c_x) =
        -d * (s_x - s_y) * (s_x + s_y) := by
    have hdiff : 2 * (u_x * c_y - u_y * c_x) =
        (u_x - c_x) * s_y - (u_y - c_y) * s_x := by
      rw [hsx, hsy]; ring
    calc 2 * s_x * s_y * (u_x * c_y - u_y * c_x)
        = (s_x * (u_x - c_x)) * (s_y * s_y) - (s_y * (u_y - c_y)) * (s_x * s_x) := by
          linear_combination s_x * s_y * hdiff
      _ = d * s_y ^ 2 - d * s_x ^ 2 := by rw [hsx_d, hsy_d]; ring
      _ = -d * (s_x - s_y) * (s_x + s_y) := by ring
  have hstep3 :
      2 * s_x * s_y * (c_x + c_y) = (s_x + s_y) * (s_x * s_y - d) := by
    linear_combination s_y * h2cx + s_x * h2cy
  have hne : 2 * s_x * s_y ≠ 0 := mul_ne_zero (mul_ne_zero h2 hsx_ne) hsy_ne
  apply mul_left_cancel₀ hne
  calc (2 * s_x * s_y) * (2 * s_x * s_y * (u_x - u_y) * (u_x * c_y - u_y * c_x))
      = (2 * s_x * s_y * (u_x - u_y)) * (2 * s_x * s_y * (u_x * c_y - u_y * c_x)) := by ring
    _ = ((s_x - s_y) * (s_x * s_y - d)) * (-d * (s_x - s_y) * (s_x + s_y)) := by
        rw [hstep1, hstep2]
    _ = -d * (s_x - s_y) ^ 2 * ((s_x + s_y) * (s_x * s_y - d)) := by ring
    _ = -d * (s_x - s_y) ^ 2 * (2 * s_x * s_y * (c_x + c_y)) := by rw [hstep3]
    _ = (2 * s_x * s_y) * (-d * (s_x - s_y) ^ 2 * (c_x + c_y)) := by ring

/-- If `s_x = s_y` and `s_x ≠ 0` in a field with `2 ≠ 0`, then `x = y`. -/
theorem paley_root_chart_s_injective {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (x y t r u_x c_x u_y c_y s_x s_y d : K)
    (hux : u_x ^ 2 = x - t) (hcx : c_x ^ 2 = x - r)
    (huy : u_y ^ 2 = y - t) (hcy : c_y ^ 2 = y - r)
    (hsx : s_x = u_x + c_x) (hsy : s_y = u_y + c_y)
    (hd : d = r - t) (hs_eq : s_x = s_y) (hs_ne : s_x ≠ 0) :
    x = y := by
  have ⟨hx_u, _⟩ := paley_root_chart_recover x t r u_x c_x s_x d hux hcx hsx hd
  have ⟨hy_u, _⟩ := paley_root_chart_recover y t r u_y c_y s_y d huy hcy hsy hd
  rw [← hs_eq] at hy_u
  have hu_eq : u_x = u_y := by
    have hmul : s_x * (2 * u_x) = s_x * (2 * u_y) := by rw [hx_u, hy_u]
    have h2u : 2 * u_x = 2 * u_y := mul_left_cancel₀ hs_ne hmul
    exact mul_left_cancel₀ h2 h2u
  rw [hu_eq] at hux
  linear_combination huy - hux

/-- The product of the sum and difference ratio numerators recovers `x - y` up
to the nonzero branch gap `d = r - t`. -/
theorem paley_root_chart_ratio_product {R : Type*} [CommRing R]
    (x y t r u_x c_x u_y c_y d : R)
    (hux : u_x ^ 2 = x - t) (hcx : c_x ^ 2 = x - r)
    (huy : u_y ^ 2 = y - t) (hcy : c_y ^ 2 = y - r)
    (hd : d = r - t) :
    (u_x * c_y + u_y * c_x) * (u_x * c_y - u_y * c_x) = d * (y - x) := by
  subst hd
  calc (u_x * c_y + u_y * c_x) * (u_x * c_y - u_y * c_x)
      = u_x ^ 2 * c_y ^ 2 - u_y ^ 2 * c_x ^ 2 := by ring
    _ = (x - t) * (y - r) - (y - t) * (x - r) := by rw [hux, hcy, huy, hcx]
    _ = (r - t) * (y - x) := by ring

/-- If every finite vertex degree is even and the sum of all degrees (including
the vertex at infinity) is even, then the infinite vertex degree is even. -/
theorem paley_root_chart_inf_degree_even {ι : Type*} (S : Finset ι)
    (deg : ι → ℕ) (dInf : ℕ)
    (hfin : ∀ i ∈ S, Even (deg i))
    (hsum : Even (dInf + ∑ i ∈ S, deg i)) :
    Even dInf := by
  have hS : Even (∑ i ∈ S, deg i) := by
    rw [even_iff_two_dvd]
    apply Finset.dvd_sum
    intro i hi
    exact (even_iff_two_dvd).mp (hfin i hi)
  rw [even_iff_two_dvd] at hsum hS ⊢
  exact (Nat.dvd_add_left hS).mp hsum

end ArkLib.Research.ProximityGap.Frontier
