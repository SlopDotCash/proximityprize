/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-!
# Higher last-degree generators on a regular fourth-order graph

Use the positive convention t₁ = C₂ R / S, so the graph derivative of S
is P S − t₁. The coefficient reductions use no differential structure and
remain valid for independently deformed coefficients. The differential
identities use a single chain rule on the ambient ring. All recurrences
are identities before division by any integer pivot.
-/

noncomputable section
namespace ProximityGap.SeparantLadder

variable {K : Type*} [Field K]

/-- The last partials Cᵢ and horizontal derivative R are already evaluated
in the graph field. The denominator C₁ is the separant. -/
def t (C : ℕ → K) (R : K) (j : ℕ) : K := C (j + 1) * R ^ j / C 1

theorem t_zero {C : ℕ → K} (nz : C 1 ≠ 0) (R : K) : t C R 0 = 1 := by
  simp [t, nz]

theorem t_terminal {C : ℕ → K} {q : ℕ} (last : C (q + 1) = 0) (R : K) :
    t C R q = 0 := by simp [t, last]

theorem clear {C : ℕ → K} (nz : C 1 ≠ 0) (R : K) (j : ℕ) :
    C 1 * t C R j = C (j + 1) * R ^ j := by
  exact mul_div_cancel₀ _ nz

/-- Multiplying by a lower partial reduces the generator index. The case
i = 1 also recovers the denominator-clearing relation when C₁ is nonzero. -/
theorem reduce (C : ℕ → K) (R : K) {i j : ℕ} (hi : 1 ≤ i) (le : i ≤ j) :
    C i * t C R j = C (j + 1) * R ^ (j - i + 1) * t C R (i - 1) := by
  have e : R ^ (j - i + 1) * R ^ (i - 1) = R ^ j := by rw [← pow_add]; congr 1; omega
  unfold t
  rw [Nat.sub_add_cancel hi]
  calc
    _ = C (j + 1) * C i * (R ^ (j - i + 1) * R ^ (i - 1)) / C 1 := by rw [e]; ring
    _ = _ := by ring

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] [Algebra k K]

/-- P keeps the last jet fixed and Z differentiates in that jet. The graph
derivation D is specified only on images of ambient elements. -/
structure Graph (k B K : Type*) [CommRing k] [CommRing B] [Field K]
    [Algebra k B] [Algebra k K] where
  ev : B →+* K
  H : B
  P : Derivation k B B
  Z : Derivation k B B
  D : Derivation k K K
  regular : ev (Z H) ≠ 0
  chain : ∀ b, D (ev b) = ev (P b) - ev (P H) / ev (Z H) * ev (Z b)

namespace Graph
variable (G : Graph k B K)

/-- Ambient last partial of order i. -/
def partialZ (i : ℕ) : B := G.Z^[i] G.H

def C (i : ℕ) : K := G.ev (G.partialZ i)
def R : K := G.ev (G.P G.H)
def S : K := G.C 1
def A (u : K) : K := G.S * G.D u

theorem S_ne : G.S ≠ 0 := G.regular

theorem on_base (b : B) :
    G.A (G.ev b) = G.S * G.ev (G.P b) - G.R * G.ev (G.Z b) := by
  have h : G.D (G.ev b) = G.ev (G.P b) - G.R / G.S * G.ev (G.Z b) := G.chain b
  rw [A, h, mul_sub, ← mul_assoc, mul_div_cancel₀ _ G.S_ne]

theorem next_partial (i : ℕ) :
    G.D (G.C i) = G.ev (G.P (G.partialZ i)) - G.R / G.S * G.C (i + 1) := by
  simp only [C, partialZ, Function.iterate_succ_apply']
  exact G.chain _

theorem separant :
    G.D G.S = G.ev (G.P (G.Z G.H)) - t G.C G.R 1 := by
  change G.D (G.C 1) = G.ev (G.P (G.partialZ 1)) - _
  rw [next_partial]
  simp only [t, S, pow_one]
  ring

private theorem quotient (u : K) :
    G.A (u / G.S) = G.D u - u / G.S * G.D G.S := by
  have e := G.D.leibniz G.S (u / G.S)
  rw [mul_div_cancel₀ _ G.S_ne, smul_eq_mul, smul_eq_mul] at e
  exact eq_sub_of_add_eq e.symm

/-- Differentiation introduces at most the next generator. For j = q−1
it drops out by `t_terminal` when the (q+1)-st last partial vanishes. -/
theorem step (j : ℕ) (pos : 0 < j) :
    G.A (t G.C G.R j) =
      G.ev (G.P (G.partialZ (j + 1))) * G.R ^ j +
      j * G.C (j + 1) * G.R ^ (j - 1) * G.ev (G.P (G.P G.H)) -
      t G.C G.R (j + 1) - j * t G.C G.R j * G.ev (G.Z (G.P G.H)) -
      t G.C G.R j * (G.ev (G.P (G.Z G.H)) - t G.C G.R 1) := by
  have dr : G.D G.R = G.ev (G.P (G.P G.H)) - G.R / G.S * G.ev (G.Z (G.P G.H)) :=
    G.chain _
  cases j with
  | zero => omega
  | succ i =>
    change G.A (G.C (i + 1 + 1) * G.R ^ (i + 1) / G.S) = _
    rw [quotient, separant, G.D.leibniz, G.D.leibniz_pow, next_partial, dr]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, t, S, pow_succ]
    ring

/-- For arbitrary last degree q, no generator with index q is required. -/
theorem terminal {q : ℕ} (last : G.partialZ (q + 1) = 0) : t G.C G.R q = 0 := by
  apply t_terminal
  rw [C, last, map_zero]

/-- Numerator at Taylor index 4+h. -/
def N (c : ℕ → K) (h : ℕ) := G.S ^ h * c (4 + h)

theorem numerator (c : ℕ → K) (h : ℕ)
    (recurrence : G.D (c (4 + h)) = (5 + (h : K)) * c (5 + h)) :
    (5 + (h : K)) * G.N c (h + 1) =
      G.A (G.N c h) - h * (G.ev (G.P (G.Z G.H)) - t G.C G.R 1) * G.N c h := by
  rw [← separant, A, N, N, G.D.leibniz, G.D.leibniz_pow, recurrence,
    show 4 + (h + 1) = 5 + h by omega]
  cases h <;> simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ,
    Nat.cast_zero, Nat.cast_succ] <;> ring

/-- If the fourth coefficient is the last coordinate, the first cleared
Taylor equation needs no generator, even before dividing by five. -/
theorem first (c : ℕ → K) {z : B} (fixed : G.P z = 0) (unit : G.Z z = 1)
    (base : c 4 = G.ev z) (recurrence : G.D (c 4) = 5 * c 5) :
    G.N c 0 = G.ev z ∧ 5 * G.N c 1 = -G.R := by
  have e := G.on_base z
  rw [fixed, unit, map_zero, map_one, mul_zero, mul_one, zero_sub, A, ← base, recurrence] at e
  constructor
  · simp [N, base]
  · rw [N, pow_one, ← e]
    change 5 * (G.S * c 5) = G.S * (5 * c 5)
    ring

end Graph

#print axioms reduce
#print axioms Graph.step
#print axioms Graph.terminal
#print axioms Graph.numerator
#print axioms Graph.first
end ProximityGap.SeparantLadder
