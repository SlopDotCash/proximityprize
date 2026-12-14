/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaReservedDegree

/-! # The mixed fourth-jet graph and the final charge at half rate

Checks the common charge, the two reserves, and the interpolation
dimension after each division from the data in mca-mixed-graph.md.
The mixed-volume coefficients and rank counts are inputs. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace ProximityGap.McaMixedGraph

open McaReservedDegree (Triple k n bls hess grad plus dot fits multiplicity roundUp)

/-- The excess of the minimum over the product for two packets
of slopes u/(u+v), x/(x+y), after clearing both denominators. -/
theorem packet (u v x y : ℕ) :
    min (u*(x+y)) (x*(u+v)) = u*x + min (u*y) (v*x) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm x u, Nat.mul_comm x v]
  omega

/-- A discarded copy with fractional valuation forces saturation
at every exposed vertex, according to which side its packet is on. -/
theorem saturated {a r j t : ℕ} (ht : min a j ≤ t) (hp : j ≤ a ∨ j ≤ r) :
    j ≤ t+r := by omega

/-- The correction to the average degree credit is at most the
excess degree E when applied to the summed discriminant bound. -/
theorem credit {u N E C : ℚ} (hu : 0 ≤ u) (he : 0 ≤ E)
    (hn : 2*u ≤ N) (hc : C ≤ 2*E) : u*C ≤ N*E := by
  linarith only [mul_le_mul_of_nonneg_left hc hu, mul_le_mul_of_nonneg_right hn he]

/-- Sum the site comparisons (N) after taking the local convex bound.
Here a is the degree removed, b the total degree, and r the marked
row penalty Mθ. The debit may vary with the site and has either sign. -/
theorem sum_comparisons {ι : Type*} (s : Finset ι) (cost award : ι → ℚ)
    {K r a b low base : ℚ} (hn : s.Nonempty) (hk : 0 ≤ K) (hr : r ≤ K)
    (hl : low ≤ a) (hw : (∑ i ∈ s, award i) ≤ b-a)
    (h : ∀ i ∈ s, 0 < base + (K-r)*low + (s.card : ℚ)*(K*award i - cost i)) :
    0 < base + K*b - r*a - ∑ i ∈ s, cost i := by
  have hs := Finset.sum_pos h hn
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← mul_add] at hs
  have hc : 0 ≤ (s.card : ℚ) := Nat.cast_nonneg _
  have ht := pos_of_mul_pos_right hs hc
  linarith only [ht, mul_le_mul_of_nonneg_left hw hk,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr)]

def A : ℕ := 729394000

def heights : List ℕ :=
  [6891,6446,6107,5821,5559,5350,5171,5004,4869,4751,4642,4551,4473,4400,
   4340,4288,4241,4201,4168,4138,4114,4094,4078,4064,4054,4046,4040,4036,4034]

def loss (i : ℕ) :=
  let w := 30+i
  let d := (w+2)/3
  let h := heights[i]! - d
  let v := 138-d
  let W := 58-w
  ((List.range (W+1)).map fun x =>
    multiplicity W 15 x * (v-x+1) * (2*h+2-v-x) / 2).sum

def net (m N J R debit : ℕ) :=
  m*A*N - ((k-1)*J + n*R + (A-(k-1))*debit)

def mixed (h debit : ℕ) :=
  net 102 ((h+1)*694127-56495593) ((h+1)*56495593-5348940387)
    ((h+1)*19804478-1067060031) debit

theorem mixed_positive :
    mixed 4032 0 = 4440412920966 ∧
    (List.range 29).all (fun i => decide (3897595321731 ≤ mixed heights[i]! (loss i))) =
      true := by decide

theorem intermediate :
    0 < net 180 61802918352 8904614775084 3087556194394 94174871416 ∧
    0 < net 350 8711741675280 2440423606688188 842655431411830 45290998678853 ∧
    0 < net 650 141928028242271 73900996155573900 25425085891786879 1593412693057231 ∧
    0 < net 2600 320467475010097556 671730264333736758474 227040249415531413347
      17280225393850773744 ∧
    0 < net 2600 275227585803496724 572951127156725507776 197070890585580056408
      14244640017957832034 ∧
    0 < net 2600 251358289473132875 524022734812232948250 179788227828515876841
      11960738998859776114 := by decide

def den := 4320*A^2
def border (a : ℕ) := 2*(3*(k*n)^2 + 2*k*n*a + a^2)
def coeff (a : ℕ) := 4*k^3*a^2 + border a
def scale (x : ℕ) (p : Triple) : Triple := (x*p.1, x*p.2.1, x*p.2.2)
def top (p q : Triple) : Triple :=
  (max p.1 q.1, max p.2.1 q.2.1, max p.2.2 q.2.2)

def P : Triple := (4032,138,58)
def G : Triple := (2300,44,14)
def frozen := hess G G

/-- Prices in this pool are in units of coeff A / den. -/
def pool (w : ℕ) : Triple :=
  [hess (4032,138,w) (9200,244,105),
   plus frozen (hess G (100000,475,199)),
   plus frozen (hess (2300,30,8) (140000,883,370)),
   plus frozen (hess (2300,30,min 7 w) (1100000,3532,1560)),
   scale 540 (grad (4032,138,60))].foldl top frozen

theorem lower_orders :
    let one : Triple := (138,4032-138,0)
    let two : Triple := (2*60*138-60^2, 2*60*(4032-138),
      2*4032*138-138^2-2*4032*60+60^2)
    fits (scale (4320*(2*k*n+A)*A) one) (scale (coeff A) frozen) = true ∧
    fits (scale (2160*border A) two) (scale (coeff A) frozen) = true := by decide

def ordinary (i : ℕ) :=
  top (pool 29) (hess (4032,138,30+i) (heights[i]!,138,58))

def before (i : ℕ) :=
  40*4032 + roundUp (coeff A * dot P (ordinary i)) den

/-- The six coefficients are affine in the section height.
Their common factor is k cubed divided by eight. -/
def first (t : ℕ) : Triple :=
  scale (k^3/8) (392393694,11771268616+729458*t,61271337002+3785896*t)

def last (t : ℕ) : Triple :=
  scale (k^3/8) (2029099968+118720*t,13155465190+830439*t,7879266201+470098*t)

def large (i : ℕ) :=
  let h := heights[22+i]!
  let t := h-4034
  let bill := dot (4032,138,52+i) (first t) + dot (174,32,53) (last t)
  let edge := border A * dot P (hess P (h,138,58))
  40*4032 + bill + roundUp (edge + (6-i)*(pool 6).2.2*coeff A) den

def budget : ℕ := 153812955796986742648358580844193780307

theorem price_ceiling :
    40*4032 + roundUp (coeff A * dot P (pool 29)) den ≤ budget ∧
    (List.range 22).all (fun i => decide (before i ≤ budget)) = true ∧
    (List.range 7).all (fun i => decide (large i ≤ budget)) = true ∧
    large 6 = budget ∧
    budget < 40*4032 + roundUp (coeff A * dot P (hess P (4034,138,58))) den := by
  decide

theorem rates :
    fits (scale (coeff A) (pool 6)) (scale den (first 0)) = true ∧
    (pool 29).2.1*coeff A ≥ frozen.2.1*coeff A + 14*10^34*den ∧
    (pool 29).2.2*coeff A ≥ frozen.2.2*coeff A + 140*10^34*den ∧
    (first 0).2.1*den ≥ frozen.2.1*coeff A + 22*10^34*den ∧
    (pool 6).2.2*coeff A ≥ frozen.2.2*coeff A + 110*10^34*den := by decide

def graph (w d H V W L : ℕ) :=
  let y := if w = 5 then (4598,2*d-2,5) else (2299,d-1,w-2)
  let p := (H+2299*L,V+(d-1)*L,W+(w-3)*L)
  roundUp ((k+4)^3 * dot (grad y) p) 8

def six (d H V W : ℕ) :=
  let a := 729200000
  let l := (2300,d,6)
  roundUp (dot l (hess l (H,V,W))*coeff a) (4320*a^2)

def locator := 2*(2*k-1)*20*2300

def fees : List Triple :=
  [(3,1,locator + graph 3 13 60000000 6800 3000 720),
   (3,14,graph 3 20 100000000 5440 2960 720),
   (4,2,locator + graph 4 14 60000000 6800 3000 720),
   (4,15,graph 4 20 140000000 8160 4200 1080),
   (5,2,locator + graph 5 15 12000000 4080 1788 432),
   (5,16,graph 5 20 24000000 5440 2520 720),
   (6,2,locator + six 15 1500000 1496 616),
   (6,16,six 20 2300000 2312 1020)]

theorem fees_fit :
    locator = 98784247716000 ∧
    fees.all (fun (w,d,c) =>
      decide (c < min (14*d+140*w) (22*d+110*w)*10^34)) = true := by decide

theorem tolerance {p labels : ℕ} (hp : bls ≤ p) (h : labels ≤ budget) :
    2^128*labels < p ∧ n+1-A = 344347825 := by
  have hb : 2^128*budget < bls := by decide
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (lt_of_lt_of_le hb hp), by decide⟩

#print axioms packet
#print axioms saturated
#print axioms credit
#print axioms sum_comparisons
#print axioms mixed_positive
#print axioms intermediate
#print axioms lower_orders
#print axioms price_ceiling
#print axioms rates
#print axioms fees_fit
#print axioms tolerance

end ProximityGap.McaMixedGraph
