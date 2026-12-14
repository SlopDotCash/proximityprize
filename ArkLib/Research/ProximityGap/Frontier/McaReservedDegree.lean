/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A three-unit reservation for half-rate MCA

The actual section directions, integer price numerators and two possible
final budgets in mca-reserved-degree.md. The input rank, geometric
degree and coverage estimates are separate written arguments.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace ProximityGap.McaReservedDegree

open Finset

/-- One coordinate of the sum over actual factor degrees. Only the
reserved part of the last factor has to keep its own frozen rate. -/
theorem reservation {ι : Type*} (s : Finset ι) (mass rate : ι → ℚ)
    {a r f p b : ℚ} (ha : r ≤ a) (hf : f ≤ p) (hp : 0 ≤ p)
    (hm : ∀ i ∈ s, 0 ≤ mass i) (hr : ∀ i ∈ s, rate i ≤ p)
    (hs : (∑ i ∈ s, mass i) + a ≤ b) :
    (∑ i ∈ s, mass i * rate i) + a*f ≤ (b-r)*p + r*f := by
  have he : (∑ i ∈ s, mass i * rate i) ≤ (∑ i ∈ s, mass i)*p := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr i hi) (hm i hi)
  linarith only [he, mul_le_mul_of_nonneg_right hs hp,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hf)]

/-- The new weight is constant on the first three quarters. -/
theorem quarters :
    ((1 : ℚ)+1+1-3)/4 = 0 ∧ ((1 : ℚ)^2+1^2+1^2+(-3)^2)/4 = 3 := by
  norm_num

/-- The two fourth-index estimates can be added before dividing. -/
theorem thirds {g a b x y c e z j : ℕ} (ha : g ≤ a) (hb : 2*g ≤ b+j)
    (hx : a + b ≤ 3*x + 6*c + 3*e + z) (hy : g ≤ x+c+e+j)
    (h : y = x+c+e) :
    g ≤ y + min j ((j+3*c+z)/3) := by omega

/-- In the five-letter case a unit of content adds just one to the
excess in the numerator of the second bound. -/
theorem fourths {g x c e z : ℕ} (h : g ≤ x+c+e+5)
    (h' : 3*g ≤ 3*x+4*c+3*e+z+10) :
    g ≤ x+c+e+min 5 ((10+c+z)/3) := by omega

abbrev Triple := ℕ × ℕ × ℕ

def dot (u v : Triple) : ℕ := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def plus (u v : Triple) : Triple := (u.1+v.1, u.2.1+v.2.1, u.2.2+v.2.2)

def fits (u v : Triple) : Bool :=
  decide (u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2)

/-- The numerator of the second difference, with C/4320 factored out. -/
def hess (body cut : Triple) : Triple :=
  let (a,d,w) := body
  let (x,y,z) := cut
  let c := w+2
  let p := 720*c^3
  let q := 2160*d*c^2 - 1320*c^3
  let s := 2160*(a-d)*c^2
  let t := 2160*(2*a*d-d^2)*c - 3960*a*c^2 + 1700*c^3
  (p*y+q*z, p*(x-y)+s*z, q*x+s*y+t*z)

/-- Twice the gradient of the normalized four-volume. -/
def grad (body : Triple) : Triple :=
  let (a,d,c) := body
  (6*c^2*(2*d-c), 12*c^2*(a-d), 12*c*(2*a*d-d^2)-18*a*c^2+7*c^3)

def frozen := hess (2300,44,14) (2300,44,14)

def later : List Triple :=
  [frozen,
   plus frozen (hess (2300,44,14) (30000,339,145)),
   plus frozen (hess (2300,30,9) (400000,1834,810)),
   hess (4104,130,31) (9000,217,93),
   let (a,d,c) := grad (4104,130,57)
   (540*a,540*d,540*c)]

def heights : List ℕ :=
  [6166,5855,5573,5353,5165,4994,4856,4738,4629,4541,4465,4397,
   4341,4294,4252,4218,4190,4167,4148,4134,4123,4115,4110,4107]

def individual (i : ℕ) := hess (4104,130,32+i) (heights[i]!,130,55)

def prices (last : ℕ) := later ++ (List.range (last-31)).map individual

theorem dominance :
    (prices 55).all (fun v => fits v (individual 23)) = true ∧
    (prices 52).all (fun v => fits v (individual 20)) = true := by decide

def A : ℕ := 729550000
def k : ℕ := 2^29
def n : ℕ := 2^30
def bls : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513

/-- Numerator of C over A squared. -/
def coeff := 4*k^3*A^2 + 2*(3*(k*n)^2 + 2*k*n*A + A^2)

theorem lower_orders :
    let v := 130*(2*4104-130)
    40*4104*A^2 + v*(2*k*n+A)*A +
      (3*57*(v-4104*57)+57^3)*(3*(k*n)^2+2*k*n*A+A^2) < 10^30*A^2 := by
  decide

/-- Fix x=i+j+ℓ. The number of choices for j is one more than
min(x-ℓ,W-x-2ℓ), summed over admissible third exponents ℓ.
The first term is smaller on the initial interval of length b. -/
def multiplicity (W L x : ℕ) : ℕ :=
  let a := min (min x L) ((W-x)/2)
  let b := min (a+1) (W+1-2*x)
  (x+1)*b - b*(b-1)/2 + (a+1-b)*(W-x+1-a-b)

def loss (i : ℕ) :=
  let w := 32+i
  let d := (w+2)/3
  let h := heights[i]! - d
  let v := 130-d
  let W := 55-w
  ((List.range (W+1)).map fun x =>
    multiplicity W 14 x * (v-x+1) * (2*h+2-v-x) / 2).sum

/-- Net dimension from the supplied population, moment, rank and
division population. Subtraction is truncated only after summing costs. -/
def net (m N J R debit : ℕ) :=
  m*A*N - ((k-1)*J + n*R + (A-(k-1))*debit)

def mixed (h debit : ℕ) :=
  net 96 ((h+1)*559734-42948922) ((h+1)*42948922-3831661328)
    ((h+1)*15005429-763283001) debit

theorem mixed_positive :
    mixed 4104 0 = 9269871515642 ∧
    (List.range 24).all (fun i => decide (3572870402306 ≤ mixed heights[i]! (loss i))) =
      true := by decide

theorem intermediate :
    0 < net 160 37970279409 4864208489530 1686712917173 49613784078 ∧
    0 < net 250 724349211752 145142114077428 50024101992511 2426159439425 ∧
    0 < net 1350 8517290406333471 9268644046998418222 3135437777589425581
      236637931025285752 ∧
    0 < net 1350 7325030229108696 7916907631242530274 2725086594781657888
      195628760250595704 ∧
    0 < net 1350 6696238811834553 7247756724010083264 2488534744692776238
      164506695508404495 := by decide


def roundUp (x y : ℕ) := (x + y - 1) / y

def charge (x : ℕ) := roundUp (x*coeff) (4320*A^2)

def prefixPrice (r : ℕ) : ℕ :=
  10^30 + charge (dot (4104,130,55-r) (individual (23-r)) + r*frozen.2.2)

/-- Each entry uses the actual caps stated in the table, including the
allowance for the omitted factors in the low-degree comparison. -/
def graph (w d H V W L : ℕ) :=
  let y := if w = 5 then (4598,2*d-2,5) else (2299,d-1,w-2)
  let p := (H+2299*L+2300,V+(d-1)*L+d,W+(w-3)*L)
  roundUp ((k+4)^3 * dot (grad y) p) 8

def terminal : List ℕ :=
  [graph 3 13 40000000 5440 2352 576,
   graph 3 20 100000000 5440 2960 720,
   graph 4 13 40000000 5440 2352 576,
   graph 4 20 100000000 5440 2720 720,
   graph 5 12 40000000 5440 2352 576,
   graph 5 20 36000000 8160 3600 1080,
   charge (dot (2300,20,6) (hess (2300,20,6) (4000000,2720,1060)))]

theorem prices_checked :
    prefixPrice 0 = 153716101138635580400159368251028363640 ∧
    prefixPrice 3 = 136465753610674128389866122782973331311 ∧
    terminal.foldl max 0 = 15072526825198896126308957949453188779 ∧
    prefixPrice 3 + terminal.foldl max 0 ≤ prefixPrice 0 ∧
    2^128 * prefixPrice 0 < bls ∧ n+1-A = 344191825 := by decide

theorem tolerance {P labels : ℕ} (hp : bls ≤ P)
    (h : labels ≤ prefixPrice 0 ∨ labels ≤ prefixPrice 3 + terminal.foldl max 0) :
    2^128*labels < P := by
  have le := h.elim id fun h' => h'.trans prices_checked.2.2.2.1
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ le)
    (lt_of_lt_of_le prices_checked.2.2.2.2.1 hp)

#print axioms reservation
#print axioms quarters
#print axioms thirds
#print axioms fourths
#print axioms mixed_positive
#print axioms intermediate
#print axioms dominance
#print axioms lower_orders
#print axioms prices_checked
#print axioms tolerance

end ProximityGap.McaReservedDegree
