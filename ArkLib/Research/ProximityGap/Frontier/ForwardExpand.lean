/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedBivar
import ArkLib.Research.ProximityGap.Frontier.ForwardPicks

/-! # Expansion in the forward coordinates

A positive jet monomial times a bivariate coefficient has a finite
fourfold binomial expansion. Each summand is an actual monomial of
the forward polynomial with a known exponent and coefficient.
-/
set_option autoImplicit false
open Finset MvPolynomial PolynomialDifferential
open Polynomial (taylor)
noncomputable section
namespace ProximityGap.GradedChart
open TraceBands

variable {K : Type} [Field K]

def part (P : Polynomial (Polynomial K)) (f : Key) : DifferentialPolynomial K 4 :=
  embed P * X (some 1)^f.i * X (some 2)^f.j * X (some 3)^f.a * X (some 4)^f.r

def index (b : Picks) : JetVariable 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | none => b.1
    | some i => ![b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,b.2.2.2.2.2] i

theorem index_inj : Function.Injective index := by
  intro b c h
  have he (v : JetVariable 4) := DFunLike.congr_fun h v
  apply Prod.ext (he none)
  apply Prod.ext (he (some 0))
  apply Prod.ext (he (some 1))
  apply Prod.ext (he (some 2))
  exact Prod.ext (he (some 3)) (he (some 4))

def binom (s : Fin 4) (n k : ℕ) : DifferentialPolynomial K 4 :=
  (X none * X (some s.succ))^k * X (some s.castSucc)^(n-k) * C (n.choose k : K)

theorem expand_jet (x y : K) (s : Fin 4) (n : ℕ) :
    forward x y (X (some s.succ)) ^ n =
      ∑ k ∈ range (n+1), binom s n k := by
  rw [forward_jet,add_comm,add_pow]
  simp only [binom,C_eq_coe_nat]

set_option maxHeartbeats 800000 in
theorem product_term (f : Key) (v : K) (u j i l a r : ℕ) :
    C v * X none ^ u * (X none * X (some 0)) ^ j *
       binom 0 f.i i * binom 1 f.j l * binom 2 f.a a * binom 3 f.r r =
    monomial (index (output f (u,j,i,l,a,r))) ((price f (u,j,i,l,a,r) : K) * v) := by
  simp only [binom,mul_pow,X_pow_eq_monomial,C_apply,monomial_mul_monomial,one_mul,mul_one]
  refine congrArg₂ (fun e z => (monomial e z : DifferentialPolynomial K 4)) ?_ ?_
  · ext w
    rcases w with _ | s
    · simp [index,output]
    · fin_cases s <;> simp [index,output]
  · simp only [price,Nat.cast_mul]
    ring

set_option maxHeartbeats 800000 in
theorem expand_part (x y : K) (P : Polynomial (Polynomial K)) (f : Key) :
    forward x y (part P f) =
      ∑ j ∈ (taylor (Polynomial.C y) P).support,
      ∑ u ∈ (taylor x ((taylor (Polynomial.C y) P).coeff j)).support,
      ∑ i ∈ range (f.i+1), ∑ l ∈ range (f.j+1),
      ∑ a ∈ range (f.a+1), ∑ r ∈ range (f.r+1),
      monomial (index (output f (u,j,i,l,a,r))) ((price f (u,j,i,l,a,r) : K) *
        (taylor x ((taylor (Polynomial.C y) P).coeff j)).coeff u) := by
  simp only [part,map_mul,map_pow,forward_embed]
  rw [show (1 : Fin 5) = (0 : Fin 4).succ from rfl,
    show (2 : Fin 5) = (1 : Fin 4).succ from rfl,
    show (3 : Fin 5) = (2 : Fin 4).succ from rfl,
    show (4 : Fin 5) = (3 : Fin 4).succ from rfl]
  simp only [sum_mul]
  simp only [expand_jet x y 0,mul_sum,sum_mul]
  simp only [expand_jet x y 1,mul_sum,sum_mul]
  simp only [expand_jet x y 2,mul_sum,sum_mul]
  simp only [expand_jet x y 3,mul_sum,product_term]

#print axioms product_term
#print axioms expand_part
end ProximityGap.GradedChart
