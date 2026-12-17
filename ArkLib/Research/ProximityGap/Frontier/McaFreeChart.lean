/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaTriangularLayer

/-! # Full Taylor contact from the backward Taylor chart

At a site, vary the scalar and all four jets simultaneously. The
error coordinate absorbs the fourth power of the local parameter. -/

set_option autoImplicit false

namespace ProximityGap.McaTriangularLayer
open Polynomial
open McaTaylorRestoration (expand)
noncomputable section

variable {R : Type*} [CommRing R]

/-- The equation solved for the value jet in the free chart. -/
def backward (t b s z v w u e : R) : R :=
  b + s * z + t * v - t ^ 2 * w + t ^ 3 * u - t ^ 4 * e

theorem move (t b s z v w u e ε ξ p q r a : R) :
    backward t b s (z + ε * ξ) (v + ε * (t * q + p)) (w + ε * (t * r + q))
        (u + ε * (t * a + r)) (e + ε * a) =
      backward t b s z v w u e + ε * (t * p + s * ξ) := by
  unfold backward
  ring

/-- In the target of the free chart, variable 1 is the error E. -/
def freeChart (t b s : R) : MvPolynomial Dir R →+* MvPolynomial Dir R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    if i = 1 then
      backward (MvPolynomial.C t) (MvPolynomial.C b) (MvPolynomial.C s)
        (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3)
        (MvPolynomial.X 4) (MvPolynomial.X 1)
    else MvPolynomial.X i

abbrev liftC : R →+* Polynomial (MvPolynomial Dir R) := C.comp MvPolynomial.C

def perturb (t s : R) (a : Dir → R) (i : Dir) : Polynomial (MvPolynomial Dir R) :=
  liftC (a i) + X * C (change t s (MvPolynomial.X i))

def chartLift (t s e : R) (a : Dir → R) :
    MvPolynomial Dir R →+* Polynomial (MvPolynomial Dir R) :=
  MvPolynomial.eval₂Hom liftC fun i =>
    if i = 1 then liftC e + X * C (MvPolynomial.X 4) else perturb t s a i

theorem perturb_scalar (t s : R) (a : Dir → R) :
    perturb t s a 0 = liftC (a 0) + X * C (MvPolynomial.X 0) := by
  simp [perturb, change]

theorem perturb_jet (t s : R) (a : Dir → R) (i : Dir) (hi : 1 < i.val) :
    perturb t s a i = liftC (a i) + X *
      (liftC t * C (MvPolynomial.X i) + C (MvPolynomial.X (prev i))) := by
  simp only [perturb, change, MvPolynomial.eval₂Hom_X', show i.val ≠ 0 by omega,
    show i.val ≠ 1 by omega, ↓reduceIte, map_one, one_mul, map_add, map_mul]
  rfl

theorem perturb_value (t s : R) (a : Dir → R) :
    perturb t s a 1 = liftC (a 1) + X *
      (liftC t * C (MvPolynomial.X 1) + liftC s * C (MvPolynomial.X 0)) := by
  simp [perturb, change, liftC, show prev 1 = 0 by rfl]

theorem lift_variable {t b s e : R} {a : Dir → R}
    (ha : a 1 = backward t b s (a 0) (a 2) (a 3) (a 4) e) (i : Dir) :
    chartLift t s e a (freeChart t b s (MvPolynomial.X i)) = perturb t s a i := by
  by_cases hi : i = 1
  · subst i
    simp only [freeChart, MvPolynomial.eval₂Hom_X', ↓reduceIte]
    have h : liftC (a 1) = backward (liftC t) (liftC b) (liftC s) (liftC (a 0))
        (liftC (a 2)) (liftC (a 3)) (liftC (a 4)) (liftC e) := by
      rw [ha]
      simp only [backward, map_add, map_sub, map_mul, map_pow]
    rw [perturb_value, h]
    simp only [backward, chartLift, map_add, map_mul, map_sub, map_pow,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', show (0 : Dir) ≠ 1 by decide,
      show (2 : Dir) ≠ 1 by decide, show (3 : Dir) ≠ 1 by decide,
      show (4 : Dir) ≠ 1 by decide, ↓reduceIte]
    rw [perturb_scalar, perturb_jet _ _ _ 2 (by decide),
      perturb_jet _ _ _ 3 (by decide), perturb_jet _ _ _ 4 (by decide)]
    exact move _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [freeChart, MvPolynomial.eval₂Hom_X', hi, ↓reduceIte, chartLift]

theorem lift_chart {t b s e : R} {a : Dir → R}
    (ha : a 1 = backward t b s (a 0) (a 2) (a 3) (a 4) e) (p : MvPolynomial Dir R) :
    chartLift t s e a (freeChart t b s p) = (expand a p).map (change t s) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [chartLift, freeChart, liftC, change]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, lift_variable ha, map_mul, Polynomial.map_mul,
      McaTaylorRestoration.expand_X]
    simp [perturb, liftC, Polynomial.map_add, Polynomial.map_mul, change]

/-- No choice of a leading coefficient or reduction modulo a field
extension is needed to pass chart divisibility to each Taylor layer. -/
theorem layer_contact {t b s e : R} {a : Dir → R}
    (ha : a 1 = backward t b s (a 0) (a 2) (a 3) (a 4) e) {p : MvPolynomial Dir R}
    {m : ℕ} (hc : MvPolynomial.C (t ^ m) ∣ freeChart t b s p) (r : ℕ) :
    MvPolynomial.C (t ^ m) ∣ change t s ((expand a p).coeff r) := by
  obtain ⟨q, hq⟩ := hc
  rw [← coeff_map, ← lift_chart ha, hq, map_mul]
  simp only [chartLift, MvPolynomial.eval₂Hom_C, liftC, RingHom.comp_apply, coeff_C_mul]
  exact dvd_mul_right _ _

end
end ProximityGap.McaTriangularLayer
