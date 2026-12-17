/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.MvPolynomial.WeightedDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The two-product derivative flow

The variables are `(x,u₀,u₁,u₂,u₃,r,b,c,z)`. The auxiliary variables `(r,b,c)` have weights
`(3,1,2)`, and the other variables have weight zero. This file proves the
support bounds and ordinary-derivative identities in §2 of
`mca-derivative-products.md` from the actual polynomial vector field. The
intersection and counting bounds still need separate proofs.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section
namespace ProximityGap.DerivativeProductFlow
open MvPolynomial

variable {F : Type*} [CommRing F]
abbrev Poly (F : Type*) [CommRing F] := MvPolynomial (Fin 9) F

def weight (i : Fin 9) : ℕ := if i = 5 then 3 else if i = 6 then 1 else if i = 7 then 2 else 0

def Bounded (P : Poly F) (d : ℕ) : Prop := weightedTotalDegree weight P ≤ d

lemma bound_mono {P : Poly F} {d e : ℕ} (h : Bounded P d) (hde : d ≤ e) :
    Bounded P e := h.trans hde

lemma bound_add {P Q : Poly F} {d : ℕ} (hP : Bounded P d) (hQ : Bounded Q d) :
    Bounded (P + Q) d := by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  exact (restrictWeightedDegree weight d).add_mem
    (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hP)
    (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hQ)

lemma bound_neg {P : Poly F} {d : ℕ} (hP : Bounded P d) : Bounded (-P) d := by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  exact (restrictWeightedDegree (R := F) weight d).neg_mem
    (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hP)

lemma bound_sub {P Q : Poly F} {d : ℕ} (hP : Bounded P d) (hQ : Bounded Q d) :
    Bounded (P - Q) d := by simpa [sub_eq_add_neg] using bound_add hP (bound_neg hQ)

lemma bound_mul {P Q : Poly F} {d e : ℕ} (hP : Bounded P d) (hQ : Bounded Q e) :
    Bounded (P * Q) (d + e) :=
  (weightedTotalDegree_mul_le weight P Q).trans (Nat.add_le_add hP hQ)

lemma bound_C (a : F) : Bounded (C a : Poly F) 0 := by
  simp [Bounded, weightedTotalDegree_C]

lemma bound_X (i : Fin 9) : Bounded (X i : Poly F) (weight i) := by
  exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    (X_mem_restrictWeightedDegree weight (weight i) i le_rfl)

lemma bound_partial {P : Poly F} {d : ℕ} (hP : Bounded P d) (i : Fin 9) :
    Bounded (pderiv i P) d := (weightedTotalDegree_pderiv_le weight i P).trans hP

/-- A coefficient of weight at most `wᵢ+e` times a partial derivative raises
weighted degree by at most `e`. The vanishing case is essential at small degrees. -/
theorem bound_vector_term {σ R : Type*} [CommRing R] (w : σ → ℕ)
    (i : σ) (P Q : MvPolynomial σ R) (d e : ℕ)
    (hP : weightedTotalDegree w P ≤ d) (hQ : weightedTotalDegree w Q ≤ w i + e) :
    weightedTotalDegree w (Q * pderiv i P) ≤ d + e := by
  by_cases h : weightedTotalDegree w P < w i
  · rw [pderiv_eq_zero_of_weightedTotalDegree_lt w i P h, mul_zero]
    simp [weightedTotalDegree_zero]
  · have hd := weightedTotalDegree_pderiv_le_sub w i P
    have hm := weightedTotalDegree_mul_le w Q (pderiv i P)
    omega

/-- Truncated ordinary-jet differentiation. -/
def baseD (P : Poly F) : Poly F :=
  pderiv 0 P + X 2 * pderiv 1 P + X 3 * pderiv 2 P + X 4 * pderiv 3 P

def sep (M : Poly F) : Poly F := pderiv 4 M
def second (M : Poly F) : Poly F := pderiv 4 (sep M)
def third (M : Poly F) : Poly F := pderiv 4 (second M)
def fourth (M : Poly F) : Poly F := pderiv 4 (third M)
def numerator (M : Poly F) : Poly F := baseD M
def accel (M : Poly F) : Poly F := baseD (numerator M)
def cross (M : Poly F) : Poly F := 2 * baseD (sep M) + pderiv 3 M

def velocityR (M : Poly F) : Poly F := -accel M - X 5 * cross M - X 5 * X 6

def velocityB (M : Poly F) : Poly F :=
  -numerator M * baseD (second M) - numerator M * X 7 - second M * accel M -
    X 6 * cross M - X 6 * X 6

def velocityC (M : Poly F) : Poly F :=
  -numerator M * baseD (third M) - numerator M * X 5 * fourth M -
    third M * accel M - X 7 * cross M - X 7 * X 6

/-- Polynomial lift of `S δ` to the graph with `b=r M₃₃` and `c=r M₃₃₃`. -/
def flow (M P : Poly F) : Poly F :=
  sep M * baseD P - numerator M * pderiv 4 P + velocityR M * pderiv 5 P +
    velocityB M * pderiv 6 P + velocityC M * pderiv 7 P

/-- On the graph this is `δS`. -/
def denominatorD (M : Poly F) : Poly F := baseD (sep M) + X 6

/-- Numerator of the `i`th ordinary derivative of `r`, with denominator `S^i`. -/
def iterated (M : Poly F) : ℕ → Poly F
  | 0 => X 5
  | i + 1 => flow M (iterated M i) - C (i : F) * denominatorD M * iterated M i

lemma bound_baseD {P : Poly F} {d : ℕ} (hP : Bounded P d) : Bounded (baseD P) d := by
  have h2 : Bounded (X 2 * pderiv 1 P) d := by
    simpa [weight] using bound_mul (bound_X (F := F) 2) (bound_partial hP 1)
  have h3 : Bounded (X 3 * pderiv 2 P) d := by
    simpa [weight] using bound_mul (bound_X (F := F) 3) (bound_partial hP 2)
  have h4 : Bounded (X 4 * pderiv 3 P) d := by
    simpa [weight] using bound_mul (bound_X (F := F) 4) (bound_partial hP 3)
  exact bound_add (bound_add (bound_add (bound_partial hP 0) h2) h3) h4

lemma bound_cross {M : Poly F} (hM : Bounded M 0) : Bounded (cross M) 0 := by
  have h2 : Bounded (2 : Poly F) 0 := by
    convert bound_C (F := F) 2 using 1
    exact (map_ofNat C 2).symm
  exact bound_add (bound_mul h2 (bound_baseD (bound_partial hM 4))) (bound_partial hM 3)

/-- The three auxiliary velocities have weights at most `(4,2,3)`. -/
theorem bound_velocities {M : Poly F} (hM : Bounded M 0) :
    Bounded (velocityR M) 4 ∧ Bounded (velocityB M) 2 ∧ Bounded (velocityC M) 3 := by
  have hN := bound_baseD hM
  have hJ := bound_baseD hN
  have hF := bound_partial (bound_partial hM 4) 4
  have hK := bound_partial hF 4
  have hL := bound_partial hK 4
  have hI := bound_cross hM
  have hr : Bounded (X 5 : Poly F) 3 := by simpa [weight] using bound_X (F := F) 5
  have hb : Bounded (X 6 : Poly F) 1 := by simpa [weight] using bound_X (F := F) 6
  have hc : Bounded (X 7 : Poly F) 2 := by simpa [weight] using bound_X (F := F) 7
  refine ⟨?_, ?_, ?_⟩
  · exact bound_sub (bound_sub (bound_mono (bound_neg hJ) (by decide))
      (bound_mono (bound_mul hr hI) (by decide))) (bound_mul hr hb)
  · exact bound_sub (bound_sub (bound_sub (bound_sub
      (bound_mono (bound_mul (bound_neg hN) (bound_baseD hF)) (by decide))
      (bound_mul hN hc)) (bound_mono (bound_mul hF hJ) (by decide)))
      (bound_mono (bound_mul hb hI) (by decide))) (bound_mul hb hb)
  · exact bound_sub (bound_sub (bound_sub (bound_sub
      (bound_mono (bound_mul (bound_neg hN) (bound_baseD hK)) (by decide))
      (bound_mul (bound_mul hN hr) hL)) (bound_mono (bound_mul hK hJ) (by decide)))
      (bound_mono (bound_mul hc hI) (by decide))) (bound_mul hc hb)

/-- The actual two-product vector field raises auxiliary weight by at most one. -/
theorem bound_flow {M P : Poly F} {d : ℕ} (hM : Bounded M 0) (hP : Bounded P d) :
    Bounded (flow M P) (d + 1) := by
  obtain ⟨hr, hb, hc⟩ := bound_velocities hM
  have hR := bound_vector_term weight 5 P (velocityR M) d 1 hP (by simpa [weight, Bounded] using hr)
  have hB := bound_vector_term weight 6 P (velocityB M) d 1 hP (by simpa [weight, Bounded] using hb)
  have hC := bound_vector_term weight 7 P (velocityC M) d 1 hP (by simpa [weight, Bounded] using hc)
  exact bound_add (bound_add (bound_add
    (bound_sub (bound_mono (bound_mul (bound_partial hM 4) (bound_baseD hP)) (by omega))
      (bound_mono (bound_mul (bound_baseD hM) (bound_partial hP 4)) (by omega))) hR) hB) hC

/-- Every derivative numerator has `3 deg r + deg b + 2 deg c ≤ i + 3`
monomial by monomial, in arbitrary characteristic and at every depth. -/
theorem bound_iterated {M : Poly F} (hM : Bounded M 0) (i : ℕ) :
    Bounded (iterated M i) (i + 3) := by
  induction i with
  | zero => simpa [iterated, weight] using bound_X (F := F) 5
  | succ i hi =>
    have hT : Bounded (denominatorD M) 1 := bound_add
      (bound_mono (bound_baseD (bound_partial hM 4)) (by decide))
      (by simpa [weight] using bound_X (F := F) 6)
    have h := bound_sub (bound_flow hM hi)
      (bound_mono (bound_mul (bound_mul (bound_C (i : F)) hT) hi) (by omega))
    simpa [iterated, Nat.add_assoc] using h

lemma baseD_add (P Q : Poly F) : baseD (P + Q) = baseD P + baseD Q := by
  simp only [baseD, map_add]
  ring

lemma baseD_mul (P Q : Poly F) : baseD (P * Q) = baseD P * Q + P * baseD Q := by
  simp only [baseD, pderiv_mul]
  ring

lemma flow_add (M P Q : Poly F) : flow M (P + Q) = flow M P + flow M Q := by
  simp only [flow, baseD_add, map_add]
  ring

lemma flow_sub (M P Q : Poly F) : flow M (P - Q) = flow M P - flow M Q := by
  simp only [flow, baseD, map_sub]
  ring

lemma flow_mul (M P Q : Poly F) : flow M (P * Q) = flow M P * Q + P * flow M Q := by
  simp only [flow, baseD_mul, pderiv_mul]
  ring

lemma partial_aux_zero {P : Poly F} (hP : Bounded P 0) (i : Fin 9)
    (hi : 0 < weight i) : pderiv i P = 0 :=
  pderiv_eq_zero_of_weightedTotalDegree_lt weight i P (hP.trans_lt hi)

lemma flow_base (M : Poly F) {P : Poly F} (hP : Bounded P 0) :
    flow M P = sep M * baseD P - numerator M * pderiv 4 P := by
  simp [flow, partial_aux_zero hP 5 (by decide), partial_aux_zero hP 6 (by decide),
    partial_aux_zero hP 7 (by decide)]

lemma flow_R (M : Poly F) : flow M (X 5) = velocityR M := by
  simp [flow, baseD, pderiv_X]

lemma flow_B (M : Poly F) : flow M (X 6) = velocityB M := by
  simp [flow, baseD, pderiv_X]

lemma flow_C (M : Poly F) : flow M (X 7) = velocityC M := by
  simp [flow, baseD, pderiv_X]

/-- The commutator term is the penultimate jet partial, rather than zero. -/
theorem last_partial_baseD (P : Poly F) :
    pderiv 4 (baseD P) = baseD (pderiv 4 P) + pderiv 3 P := by
  simp [baseD, pderiv_comm (4 : Fin 9) 0, pderiv_comm (4 : Fin 9) 1,
    pderiv_comm (4 : Fin 9) 2, pderiv_comm (4 : Fin 9) 3, pderiv_X]
  ring

def graph0 (M : Poly F) : Poly F := numerator M + sep M * X 5
def graph1 (M : Poly F) : Poly F := X 6 - X 5 * second M
def graph2 (M : Poly F) : Poly F := X 7 - X 5 * third M

/-- The first graph equation is preserved modulo all three graph equations. -/
theorem flow_graph0 {M : Poly F} (hM : Bounded M 0) :
    flow M (graph0 M) =
      -graph0 M * (baseD (sep M) + pderiv 3 M + X 5 * second M) -
        sep M * X 5 * graph1 M := by
  rw [graph0, flow_add, flow_mul, flow_base M (P := numerator M) (bound_baseD hM),
    flow_base M (P := sep M) (bound_partial hM 4), flow_R]
  simp only [numerator, last_partial_baseD, velocityR, cross, accel, graph1,
    sep, second]
  ring

/-- The first product coordinate is compatible with the lifted derivative. -/
theorem flow_graph1 {M : Poly F} (hM : Bounded M 0) :
    flow M (graph1 M) = -graph0 M * baseD (second M) - numerator M * graph2 M -
      graph1 M * (cross M + X 6) := by
  rw [graph1, flow_sub, flow_mul, flow_B, flow_R,
    flow_base M (P := second M) (bound_partial (bound_partial hM 4) 4)]
  simp only [velocityB, velocityR, graph0, graph2, third]
  ring

/-- The second product coordinate closes the system; no third product is required. -/
theorem flow_graph2 {M : Poly F} (hM : Bounded M 0) :
    flow M (graph2 M) = -graph0 M * baseD (third M) - graph2 M * (cross M + X 6) := by
  rw [graph2, flow_sub, flow_mul, flow_C, flow_R,
    flow_base M (P := third M) (bound_partial (bound_partial (bound_partial hM 4) 4) 4)]
  simp only [velocityC, velocityR, graph0, fourth]
  ring

/-- The three equations defining the enlarged graph. -/
def graphIdeal (M : Poly F) : Ideal (Poly F) := Ideal.span {graph0 M, graph1 M, graph2 M}

/-- The polynomial vector field preserves the entire graph ideal, so it is
well-defined on the graph ring even before localizing at the separant. -/
theorem flow_preserves_graph {M P : Poly F} (hm : Bounded M 0)
    (hp : P ∈ graphIdeal M) : flow M P ∈ graphIdeal M := by
  let I := graphIdeal M
  have h0 : graph0 M ∈ I := Ideal.subset_span (by simp)
  have h1 : graph1 M ∈ I := Ideal.subset_span (by simp)
  have h2 : graph2 M ∈ I := Ideal.subset_span (by simp)
  have hv0 : flow M (graph0 M) ∈ I := by
    rw [flow_graph0 hm]
    exact I.sub_mem (I.mul_mem_right _ (I.neg_mem h0)) (I.mul_mem_left _ h1)
  have hv1 : flow M (graph1 M) ∈ I := by
    rw [flow_graph1 hm]
    exact I.sub_mem (I.sub_mem (I.mul_mem_right _ (I.neg_mem h0))
      (I.mul_mem_left _ h2)) (I.mul_mem_right _ h1)
  have hv2 : flow M (graph2 M) ∈ I := by
    rw [flow_graph2 hm]
    exact I.sub_mem (I.mul_mem_right _ (I.neg_mem h0)) (I.mul_mem_right _ h2)
  induction hp using Submodule.span_induction with
  | mem P hP =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact hv0
    · exact hv1
    · exact hv2
  | zero => simp [flow, baseD]
  | add P Q _ _ hP hQ => rw [flow_add]; exact I.add_mem hP hQ
  | smul a P hP hv =>
    rw [smul_eq_mul, flow_mul]
    exact I.add_mem (I.mul_mem_left _ hP) (I.mul_mem_left _ hv)

section Grades
/-- An independent nonnegative grading, used alongside the auxiliary grading. -/
def Grade (w : Fin 9 → ℕ) (P : Poly F) (d : ℕ) : Prop := weightedTotalDegree w P ≤ d

private lemma gmono {w : Fin 9 → ℕ} {P : Poly F} {d e : ℕ}
    (h : Grade w P d) (hde : d ≤ e) : Grade w P e := h.trans hde

private lemma gadd {w : Fin 9 → ℕ} {P Q : Poly F} {d : ℕ}
    (hp : Grade w P d) (hq : Grade w Q d) : Grade w (P + Q) d := by
  exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    ((restrictWeightedDegree w d).add_mem
      (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hp)
      (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hq))

private lemma gneg {w : Fin 9 → ℕ} {P : Poly F} {d : ℕ}
    (hp : Grade w P d) : Grade w (-P) d := by
  exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    ((restrictWeightedDegree (R := F) w d).neg_mem
      (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hp))

private lemma gsub {w : Fin 9 → ℕ} {P Q : Poly F} {d : ℕ}
    (hp : Grade w P d) (hq : Grade w Q d) : Grade w (P - Q) d := by
  simpa [sub_eq_add_neg] using gadd hp (gneg hq)

private lemma gmul {w : Fin 9 → ℕ} {P Q : Poly F} {d e : ℕ}
    (hp : Grade w P d) (hq : Grade w Q e) : Grade w (P * Q) (d + e) :=
  (weightedTotalDegree_mul_le w P Q).trans (Nat.add_le_add hp hq)

private lemma gpartial {w : Fin 9 → ℕ} {P : Poly F} {d : ℕ}
    (hp : Grade w P d) (i : Fin 9) : Grade w (pderiv i P) (d - w i) :=
  (weightedTotalDegree_pderiv_le_sub w i P).trans (Nat.sub_le_sub_right hp _)

private lemma gC (w : Fin 9 → ℕ) (a : F) : Grade w (C a) 0 := by
  simp [Grade, weightedTotalDegree_C]

private lemma gX (w : Fin 9 → ℕ) (i : Fin 9) : Grade w (X i : Poly F) (w i) :=
  mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    (X_mem_restrictWeightedDegree w (w i) i le_rfl)

/-- Conditions for one base grading. `u` is the third-jet weight, `s` is
one jet-shift cost, and `e,l,r` are the weights of the three auxiliary variables.
The four-partial condition holds for the high-index order-three caps in the written bound. -/
structure GradeSystem (w : Fin 9 → ℕ) (b s u e l r : ℕ) : Prop where
  jet : w 4 = u
  auxR : w 5 = r
  auxB : w 6 = e
  auxC : w 7 = l
  shift0 : w 2 ≤ w 1 + s
  shift1 : w 3 ≤ w 2 + s
  shift2 : w 4 ≤ w 3 + s
  four : 4*u ≤ b
  degreeB : e + u = b + s
  degreeC : l + u = e
  degreeR : r = u + s

private lemma grade_baseD {w : Fin 9 → ℕ} {b s u e l r d : ℕ}
    (g : GradeSystem w b s u e l r) {P : Poly F} (hp : Grade w P d) :
    Grade w (baseD P) (d+s) := by
  have h2 := bound_vector_term w 1 P (X 2) d s hp ((gX w 2).trans g.shift0)
  have h3 := bound_vector_term w 2 P (X 3) d s hp ((gX w 3).trans g.shift1)
  have h4 := bound_vector_term w 3 P (X 4) d s hp ((gX w 4).trans g.shift2)
  exact gadd (gadd (gadd (gmono (gpartial hp 0) (by omega)) h2) h3) h4

/-- Both the mixed base-grade costs and the auxiliary velocities are derived
from the active equation's degree, without assuming a recurrence bound. -/
theorem grade_velocities {w : Fin 9 → ℕ} {b s u e l r : ℕ}
    (g : GradeSystem w b s u e l r) {M : Poly F} (hm : Grade w M b) :
    Grade w (velocityR M) (r+e) ∧ Grade w (velocityB M) (e+e) ∧
      Grade w (velocityC M) (l+e) ∧ Grade w (denominatorD M) e := by
  have hS : Grade w (sep M) (b-u) := by simpa [g.jet, sep] using gpartial hm 4
  have hF : Grade w (second M) (b-2*u) := gmono (gpartial hS 4) (by rw [g.jet]; omega)
  have hK : Grade w (third M) (b-3*u) := gmono (gpartial hF 4) (by rw [g.jet]; omega)
  have hL : Grade w (fourth M) (b-4*u) := gmono (gpartial hK 4) (by rw [g.jet]; omega)
  have hN := grade_baseD g hm
  have hJ := grade_baseD g hN
  have htwo : Grade w (2 : Poly F) 0 := by
    convert gC (F := F) w 2 using 1
    exact (map_ofNat C 2).symm
  have he := g.degreeB
  have hl := g.degreeC
  have hr := g.degreeR
  have hfour := g.four
  have hshift := g.shift2
  rw [g.jet] at hshift
  have hI : Grade w (cross M) e := gadd
    (gmono (gmul htwo (grade_baseD g hS)) (by omega))
    (gmono (gpartial hm 3) (by omega))
  have hR : Grade w (X 5 : Poly F) r := by simpa [g.auxR] using gX (F := F) w 5
  have hB : Grade w (X 6 : Poly F) e := by simpa [g.auxB] using gX (F := F) w 6
  have hC : Grade w (X 7 : Poly F) l := by simpa [g.auxC] using gX (F := F) w 7
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact gsub (gsub (gmono (gneg hJ) (by omega)) (gmul hR hI)) (gmul hR hB)
  · exact gsub (gsub (gsub (gsub
      (gmono (gmul (gneg hN) (grade_baseD g hF)) (by omega))
      (gmono (gmul hN hC) (by omega))) (gmono (gmul hF hJ) (by omega)))
      (gmul hB hI)) (gmul hB hB)
  · exact gsub (gsub (gsub (gsub
      (gmono (gmul (gneg hN) (grade_baseD g hK)) (by omega))
      (gmono (gmul (gmul hN hR) hL) (by omega))) (gmono (gmul hK hJ) (by omega)))
      (gmul hC hI)) (gmul hC hB)
  · exact gadd (gmono (grade_baseD g hS) (by omega)) hB

/-- The same vector field respects each mixed base grade. -/
theorem grade_flow {w : Fin 9 → ℕ} {b s u e l r d : ℕ}
    (g : GradeSystem w b s u e l r) {M P : Poly F} (hm : Grade w M b)
    (hp : Grade w P d) : Grade w (flow M P) (d+e) := by
  obtain ⟨hR, hB, hC, _⟩ := grade_velocities g hm
  have hrt := bound_vector_term w 5 P (velocityR M) d e hp (by simpa [Grade, g.auxR] using hR)
  have hbt := bound_vector_term w 6 P (velocityB M) d e hp (by simpa [Grade, g.auxB] using hB)
  have hct := bound_vector_term w 7 P (velocityC M) d e hp (by simpa [Grade, g.auxC] using hC)
  have hN := grade_baseD g hm
  have he := g.degreeB
  have hf := g.four
  have hnt := bound_vector_term w 4 P (numerator M) d e hp (by
    apply hN.trans
    rw [g.jet]
    omega)
  have hS := gpartial hm 4
  have hs : Grade w (sep M * baseD P) (d+e) :=
    gmono (gmul hS (grade_baseD g hp)) (by rw [g.jet]; omega)
  exact gadd (gadd (gadd (gsub hs hnt) hrt) hbt) hct

/-- The numerator simultaneously fits the mixed base cap `r+i e`. -/
theorem grade_iterated {w : Fin 9 → ℕ} {b s u e l r : ℕ}
    (g : GradeSystem w b s u e l r) {M : Poly F} (hm : Grade w M b) (i : ℕ) :
    Grade w (iterated M i) (r+i*e) := by
  induction i with
  | zero => simpa [iterated, g.auxR] using gX (F := F) w 5
  | succ i hi =>
    have ht := (grade_velocities g hm).2.2.2
    have hn := gsub (grade_flow g hm hi)
      (gmono (gmul (gmul (gC w (i : F)) ht) hi) (by omega))
    simpa [iterated, Nat.add_mul, Nat.add_assoc, Nat.one_mul] using hn

/-- Third-jet weights for the six written grades, in their stated order. -/
def writtenU (j : Fin 6) : ℕ := match j.val with
  | 0 | 1 => 1
  | 2 | 5 => 3
  | _ => 2

/-- The cost of one ordinary-jet shift in each written grade. -/
def writtenShift (j : Fin 6) : ℕ := match j.val with
  | 0 | 1 => 0
  | 5 => 2
  | _ => 1

/-- The six gradings `c+t, t, I, t+x, j+2ℓ, 2j+3ℓ`, extended to
`(r,b,c)` by their product-coordinate costs. The site variable has weight zero. -/
def writtenWeight (j : Fin 6) (b : ℕ) (i : Fin 9) : ℕ :=
  match i.val with
  | 1 => if j.val ≤ 1 ∨ j.val = 3 then 1 else 0
  | 2 => if j.val ≤ 2 then 1 else if j.val = 3 then 2 else 0
  | 3 => if j.val ≤ 1 ∨ j.val = 4 then 1 else 2
  | 4 => writtenU j
  | 5 => writtenU j + writtenShift j
  | 6 => b + writtenShift j - writtenU j
  | 7 => b + writtenShift j - 2 * writtenU j
  | 8 => if j.val = 0 then 1 else 0
  | _ => 0

/-- All six numerical shift systems satisfy the general degree theorem. -/
theorem written_system (j : Fin 6) (b : ℕ) (hb : 4 * writtenU j ≤ b) :
    GradeSystem (writtenWeight j b) b (writtenShift j) (writtenU j)
      (b + writtenShift j - writtenU j) (b + writtenShift j - 2 * writtenU j)
      (writtenU j + writtenShift j) := by
  fin_cases j <;> constructor <;>
    simp_all [writtenWeight, writtenU, writtenShift] <;> omega

/-- The actual support satisfies the projected simplex and every applicable
mixed base-grade inequality, simultaneously. -/
theorem mixed_support {M : Poly F} (hm : Bounded M 0) (caps : Fin 6 → ℕ)
    (hcaps : ∀ j, 4 * writtenU j ≤ caps j)
    (hgrades : ∀ j, Grade (writtenWeight j (caps j)) M (caps j))
    (i : ℕ) {a : Fin 9 →₀ ℕ} (ha : a ∈ (iterated M i).support) :
    a.weight weight ≤ i + 3 ∧ ∀ j,
      a.weight (writtenWeight j (caps j)) ≤ writtenU j + writtenShift j +
        i * (caps j + writtenShift j - writtenU j) := by
  refine ⟨(le_weightedTotalDegree weight ha).trans (bound_iterated hm i), ?_⟩
  intro j
  exact (le_weightedTotalDegree (writtenWeight j (caps j)) ha).trans
    (grade_iterated (written_system j (caps j) (hcaps j)) (hgrades j) i)

end Grades

section Evaluation
variable {T : Type*} [CommRing T] [Algebra F T]

/-- Chain rule for substitution into any differential algebra. -/
theorem eval_chain (D : Derivation F T T) (q : Fin 9 → T) (P : Poly F) :
    D (aeval q P) = ∑ i : Fin 9, aeval q (pderiv i P) * D (q i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P j hP =>
    simp [hP, D.leibniz, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum, pderiv_X, Pi.single_apply, add_mul, apply_ite, ite_mul, mul_assoc]

/-- Ordinary jets and the two products, satisfying the active equation.
No nonvanishing or characteristic hypothesis is part of this definition. -/
structure Solution (M : Poly F) (D : Derivation F T T) (q : Fin 9 → T) : Prop where
  equation : aeval q M = 0
  dx : D (q 0) = 1
  du0 : D (q 1) = q 2
  du1 : D (q 2) = q 3
  du2 : D (q 3) = q 4
  du3 : D (q 4) = q 5
  dz : D (q 8) = 0
  productB : q 6 = q 5 * aeval q (second M)
  productC : q 7 = q 5 * aeval q (third M)

lemma eval_base {M P : Poly F} {D : Derivation F T T} {q : Fin 9 → T}
    (h : Solution M D q) (hP : Bounded P 0) :
    D (aeval q P) = aeval q (baseD P) + q 5 * aeval q (pderiv 4 P) := by
  rw [eval_chain]
  simp [Fin.sum_univ_succ, h.dx, h.du0, h.du1, h.du2, h.du3, h.dz,
    partial_aux_zero hP 5 (by decide), partial_aux_zero hP 6 (by decide),
    partial_aux_zero hP 7 (by decide), baseD]
  ring

lemma solution_graph0 {M : Poly F} {D : Derivation F T T} {q : Fin 9 → T}
    (h : Solution M D q) (hM : Bounded M 0) :
    aeval q (numerator M) + aeval q (sep M) * q 5 = 0 := by
  have hg := eval_base h hM
  rw [h.equation, map_zero] at hg
  simpa [numerator, sep, mul_comm] using hg.symm

lemma solution_denominator {M : Poly F} {D : Derivation F T T} {q : Fin 9 → T}
    (h : Solution M D q) (hM : Bounded M 0) :
    D (aeval q (sep M)) = aeval q (denominatorD M) := by
  rw [eval_base h (P := sep M) (bound_partial hM 4)]
  simp only [denominatorD, map_add, aeval_X, h.productB, second]

/-- The fourth-jet velocity follows by differentiating the active equation twice. -/
theorem solution_velocityR {M : Poly F} {D : Derivation F T T} {q : Fin 9 → T}
    (h : Solution M D q) (hM : Bounded M 0) :
    aeval q (sep M) * D (q 5) = aeval q (velocityR M) := by
  have hg := congrArg D (solution_graph0 h hM)
  rw [map_add, D.leibniz, map_zero,
    eval_base h (P := numerator M) (bound_baseD hM), solution_denominator h hM] at hg
  simp only [smul_eq_mul, numerator, last_partial_baseD, map_add, denominatorD,
    aeval_X] at hg
  simp only [velocityR, map_sub, map_neg, map_mul, aeval_X, cross, accel,
    map_add, map_ofNat, numerator, sep] at hg ⊢
  linear_combination hg

lemma solution_velocityB {M : Poly F} {D : Derivation F T T} {q : Fin 9 → T}
    (h : Solution M D q) (hM : Bounded M 0) :
    aeval q (sep M) * D (q 6) = aeval q (velocityB M) := by
  have hg := solution_graph0 h hM
  have hr := solution_velocityR h hM
  have hb := congrArg D h.productB
  rw [D.leibniz, eval_base h (P := second M)
    (bound_partial (bound_partial hM 4) 4)] at hb
  simp only [smul_eq_mul] at hb
  change D (q 6) = q 5 * (aeval q (baseD (second M)) + q 5 * aeval q (third M)) +
    aeval q (second M) * D (q 5) at hb
  simp only [velocityB, velocityR, map_sub, map_neg, map_mul, aeval_X,
    h.productB, h.productC] at hr hb ⊢
  linear_combination aeval q (sep M) * hb + aeval q (second M) * hr +
    (aeval q (baseD (second M)) + q 5 * aeval q (third M)) * hg

lemma solution_velocityC {M : Poly F} {D : Derivation F T T} {q : Fin 9 → T}
    (h : Solution M D q) (hM : Bounded M 0) :
    aeval q (sep M) * D (q 7) = aeval q (velocityC M) := by
  have hg := solution_graph0 h hM
  have hr := solution_velocityR h hM
  have hc := congrArg D h.productC
  rw [D.leibniz, eval_base h (P := third M)
    (bound_partial (bound_partial (bound_partial hM 4) 4) 4)] at hc
  simp only [smul_eq_mul] at hc
  change D (q 7) = q 5 * (aeval q (baseD (third M)) + q 5 * aeval q (fourth M)) +
    aeval q (third M) * D (q 5) at hc
  simp only [velocityC, velocityR, map_sub, map_neg, map_mul, aeval_X,
    h.productB, h.productC] at hr hc ⊢
  linear_combination aeval q (sep M) * hc + aeval q (third M) * hr +
    (aeval q (baseD (third M)) + q 5 * aeval q (fourth M)) * hg

/-- The lifted vector field agrees with `S δ` on every polynomial, including
those involving all three auxiliary variables. -/
theorem solution_flow {M : Poly F} {D : Derivation F T T} {q : Fin 9 → T}
    (h : Solution M D q) (hM : Bounded M 0) (P : Poly F) :
    aeval q (flow M P) = aeval q (sep M) * D (aeval q P) := by
  have hg := solution_graph0 h hM
  have hr := solution_velocityR h hM
  have hb := solution_velocityB h hM
  have hc := solution_velocityC h hM
  rw [eval_chain]
  simp only [flow, baseD, map_add, map_sub, map_mul, aeval_X]
  simp [Fin.sum_univ_succ, h.dx, h.du0, h.du1, h.du2, h.du3, h.dz]
  linear_combination -(aeval q (pderiv 4 P)) * hg -
    (aeval q (pderiv 5 P)) * hr - (aeval q (pderiv 6 P)) * hb -
    (aeval q (pderiv 7 P)) * hc

/-- The recurrence represents every ordinary derivative. This polynomial
identity is valid even on singular trajectories where the separant vanishes. -/
theorem eval_iterated {M : Poly F} {D : Derivation F T T} {q : Fin 9 → T}
    (h : Solution M D q) (hM : Bounded M 0) (i : ℕ) :
    aeval q (iterated M i) = aeval q (sep M) ^ i * (D^[i]) (q 5) := by
  induction i with
  | zero => simp [iterated]
  | succ i hi =>
    simp only [iterated, map_sub, map_mul, map_natCast, solution_flow h hM, hi]
    rw [D.leibniz, D.leibniz_pow, solution_denominator h hM]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp
    | succ j => simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring

/-- Weight-zero polynomials are independent of the three auxiliary inputs. -/
theorem eval_base_congr {P : Poly F} (hP : Bounded P 0) {q q' : Fin 9 → T}
    (hq : ∀ i, weight i = 0 → q i = q' i) : aeval q P = aeval q' P := by
  classical
  apply eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  apply hq i
  by_contra hw
  have hd := degreeOf_le_weightedTotalDegree weight i (Nat.pos_of_ne_zero hw) P
  have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
  unfold Bounded at hP
  omega

/-- Ordinary jets with unused product slots zero. The scalar `z` is constant
for the chosen derivation. -/
def rawJets (D : Derivation F T T) (x f z : T) : Fin 9 → T :=
  fun i => match i.val with
  | 0 => x
  | 1 => f
  | 2 => D f
  | 3 => D (D f)
  | 4 => D (D (D f))
  | 5 => D (D (D (D f)))
  | 8 => z
  | _ => 0

/-- Explicit product coordinates; evaluation of the equation is not recursive. -/
def liftedJets (M : Poly F) (D : Derivation F T T) (x f z : T) : Fin 9 → T :=
  let q := rawJets D x f z
  fun i => if i = 6 then q 5 * aeval q (second M)
    else if i = 7 then q 5 * aeval q (third M) else q i

lemma eval_lifted {M P : Poly F} (hP : Bounded P 0)
    (D : Derivation F T T) (x f z : T) :
    aeval (liftedJets M D x f z) P = aeval (rawJets D x f z) P := by
  apply eval_base_congr hP
  intro i hi
  have h6 : i ≠ 6 := by rintro rfl; simp [weight] at hi
  have h7 : i ≠ 7 := by rintro rfl; simp [weight] at hi
  simp [liftedJets, h6, h7]

/-- Every solution of the original polynomial differential equation supplies
all graph and velocity hypotheses automatically. -/
theorem lifted_solution {M : Poly F} (hM : Bounded M 0)
    (D : Derivation F T T) (x f z : T) (hx : D x = 1) (hz : D z = 0)
    (heq : aeval (rawJets D x f z) M = 0) :
    Solution M D (liftedJets M D x f z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [eval_lifted hM]
  · simpa [liftedJets, rawJets] using hx
  · rfl
  · rfl
  · rfl
  · rfl
  · simpa [liftedJets, rawJets] using hz
  · rw [eval_lifted (M := M) (P := second M) (bound_partial (bound_partial hM 4) 4)]
    rfl
  · rw [eval_lifted (M := M) (P := third M)
      (bound_partial (bound_partial (bound_partial hM 4) 4) 4)]
    rfl

/-- The constructed numerator is both support-bounded and equal to the
cleared ordinary derivative, for every solution and every derivative depth. -/
theorem ordinary_derivative_certificate {M : Poly F} (hM : Bounded M 0)
    (D : Derivation F T T) (x f z : T) (hx : D x = 1) (hz : D z = 0)
    (heq : aeval (rawJets D x f z) M = 0) (i : ℕ) :
    Bounded (iterated M i) (i + 3) ∧
      aeval (liftedJets M D x f z) (iterated M i) =
        aeval (rawJets D x f z) (sep M) ^ i * (D^[i]) (D (D (D (D f)))) := by
  refine ⟨bound_iterated hM i, ?_⟩
  have h := eval_iterated (lifted_solution hM D x f z hx hz heq) hM i
  rw [eval_lifted (P := sep M) (bound_partial hM 4)] at h
  exact h

end Evaluation

/-- Ordinary polynomial differentiation, packaged as a derivation. -/
def polynomialD : Derivation F (Polynomial F) (Polynomial F) where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' := by
    intro a b
    simp [smul_eq_mul, mul_comm, add_comm]

/-- After the message degree is exhausted, the constructed terminal polynomial
vanishes on every lifted polynomial solution, in arbitrary characteristic. -/
theorem polynomial_terminal {M : Poly F} (hm : Bounded M 0)
    (f : Polynomial F) (z : F)
    (heq : aeval (rawJets polynomialD Polynomial.X f (Polynomial.C z)) M = 0)
    (i : ℕ) (hdegree : f.natDegree < i + 4) :
    aeval (liftedJets M polynomialD Polynomial.X f (Polynomial.C z)) (iterated M i) = 0 := by
  have h := (ordinary_derivative_certificate hm polynomialD Polynomial.X f (Polynomial.C z)
    Polynomial.derivative_X Polynomial.derivative_C heq i).2
  have hi : (polynomialD^[i]) (polynomialD (polynomialD (polynomialD (polynomialD f)))) =
      (Polynomial.derivative^[i + 4]) f := by
    change (Polynomial.derivative^[i]) ((Polynomial.derivative^[4]) f) = _
    exact (Function.iterate_add_apply _ i 4 f).symm
  rw [hi, Polynomial.iterate_derivative_eq_zero hdegree, mul_zero] at h
  exact h

/-- A single interface combining the actual polynomial terminal test with
all seven support inequalities. It does not claim that this test cuts every
ambient component properly. -/
theorem mixed_polynomial_certificate {M : Poly F} (hm : Bounded M 0)
    (caps : Fin 6 → ℕ) (hcaps : ∀ j, 4 * writtenU j ≤ caps j)
    (hgrades : ∀ j, Grade (writtenWeight j (caps j)) M (caps j))
    (f : Polynomial F) (z : F)
    (heq : aeval (rawJets polynomialD Polynomial.X f (Polynomial.C z)) M = 0)
    (i : ℕ) (hdegree : f.natDegree < i + 4) :
    aeval (liftedJets M polynomialD Polynomial.X f (Polynomial.C z)) (iterated M i) = 0 ∧
      ∀ a ∈ (iterated M i).support, a.weight weight ≤ i + 3 ∧ ∀ j,
        a.weight (writtenWeight j (caps j)) ≤ writtenU j + writtenShift j +
          i * (caps j + writtenShift j - writtenU j) :=
  ⟨polynomial_terminal hm f z heq i hdegree,
    fun _ ha => mixed_support hm caps hcaps hgrades i ha⟩

/-- A single equation witnessing the limits of a uniform weight-one lift. -/
def quarticWitness : Poly F := X 0 + X 4 ^ 4

lemma quartic_velocities :
    velocityR (quarticWitness (F := F)) = -X 5 * X 6 ∧
    velocityB (quarticWitness (F := F)) = -X 7 - X 6 * X 6 ∧
    velocityC (quarticWitness (F := F)) = -24 * X 5 - X 7 * X 6 := by
  have h2 (i : Fin 9) : pderiv i (2 : Poly F) = 0 := (pderiv i).map_natCast 2
  have h3 (i : Fin 9) : pderiv i (3 : Poly F) = 0 := (pderiv i).map_natCast 3
  have h4 (i : Fin 9) : pderiv i (4 : Poly F) = 0 := (pderiv i).map_natCast 4
  simp [velocityR, velocityB, velocityC, accel, cross, numerator, fourth, third,
    second, sep, baseD, quarticWitness, pderiv_X, h2, h3, h4]
  ring

/-- Three actual nonzero monomials force the weight of `r` to be at most
three for any nonnegative grading under which this vector field raises
weight by at most one. Thus `(3,1,2)` is sharp within this fixed lift. -/
theorem uniform_weight_optimal [Nontrivial F] (hchar : (24 : F) ≠ 0) (w : Fin 9 → ℕ)
    (hr : weightedTotalDegree w (velocityR (quarticWitness (F := F))) ≤ w 5 + 1)
    (hb : weightedTotalDegree w (velocityB (quarticWitness (F := F))) ≤ w 6 + 1)
    (hc : weightedTotalDegree w (velocityC (quarticWitness (F := F))) ≤ w 7 + 1) :
    w 6 ≤ 1 ∧ w 7 ≤ 2 ∧ w 5 ≤ 3 := by
  have hcoeffR : (velocityR (quarticWitness (F := F))).coeff
      (Finsupp.single 5 1 + Finsupp.single 6 1) ≠ 0 := by
    rw [quartic_velocities.1]
    simp [X]
  have hcoeffB : (velocityB (quarticWitness (F := F))).coeff (Finsupp.single 7 1) ≠ 0 := by
    rw [quartic_velocities.2.1]
    have hne : (Finsupp.single 6 1 + Finsupp.single 6 1 : Fin 9 →₀ ℕ) ≠
        Finsupp.single 7 1 := by
      intro he
      have hh := congrArg (fun a : Fin 9 →₀ ℕ => a 7) he
      norm_num at hh
    simp [X, monomial_mul_monomial, coeff_monomial, hne]
  have hcoeffC : (velocityC (quarticWitness (F := F))).coeff (Finsupp.single 5 1) ≠ 0 := by
    rw [quartic_velocities.2.2]
    have h24 : (24 : Poly F) = C (24 : F) := (map_ofNat C 24).symm
    have hc24 : (24 * X 5 : Poly F).coeff (Finsupp.single 5 1) = 24 := by
      rw [h24, coeff_C_mul, coeff_X_same, mul_one]
    rw [neg_mul]
    change -(24 * X 5 : Poly F).coeff (Finsupp.single 5 1) -
      (X 7 * X 6 : Poly F).coeff (Finsupp.single 5 1) ≠ 0
    rw [hc24]
    have hne : (Finsupp.single 7 1 + Finsupp.single 6 1 : Fin 9 →₀ ℕ) ≠
        Finsupp.single 5 1 := by
      intro he
      have hh := congrArg (fun a : Fin 9 →₀ ℕ => a 5) he
      norm_num at hh
    simpa [X, monomial_mul_monomial, coeff_monomial, hne] using hchar
  have hR := (le_weightedTotalDegree w (mem_support_iff.mpr hcoeffR)).trans hr
  have hB := (le_weightedTotalDegree w (mem_support_iff.mpr hcoeffB)).trans hb
  have hC := (le_weightedTotalDegree w (mem_support_iff.mpr hcoeffC)).trans hc
  simp only [map_add, Finsupp.weight_single, one_smul] at hR hB hC
  omega

end ProximityGap.DerivativeProductFlow

#print axioms ProximityGap.DerivativeProductFlow.bound_vector_term
#print axioms ProximityGap.DerivativeProductFlow.bound_velocities
#print axioms ProximityGap.DerivativeProductFlow.bound_flow
#print axioms ProximityGap.DerivativeProductFlow.bound_iterated

#print axioms ProximityGap.DerivativeProductFlow.last_partial_baseD
#print axioms ProximityGap.DerivativeProductFlow.flow_graph0
#print axioms ProximityGap.DerivativeProductFlow.flow_graph1
#print axioms ProximityGap.DerivativeProductFlow.flow_graph2

#print axioms ProximityGap.DerivativeProductFlow.eval_chain
#print axioms ProximityGap.DerivativeProductFlow.solution_velocityR

#print axioms ProximityGap.DerivativeProductFlow.solution_flow
#print axioms ProximityGap.DerivativeProductFlow.eval_iterated

#print axioms ProximityGap.DerivativeProductFlow.eval_base_congr
#print axioms ProximityGap.DerivativeProductFlow.lifted_solution
#print axioms ProximityGap.DerivativeProductFlow.ordinary_derivative_certificate

#print axioms ProximityGap.DerivativeProductFlow.grade_velocities
#print axioms ProximityGap.DerivativeProductFlow.grade_flow
#print axioms ProximityGap.DerivativeProductFlow.grade_iterated

#print axioms ProximityGap.DerivativeProductFlow.written_system
#print axioms ProximityGap.DerivativeProductFlow.mixed_support
#print axioms ProximityGap.DerivativeProductFlow.polynomial_terminal

#print axioms ProximityGap.DerivativeProductFlow.quartic_velocities
#print axioms ProximityGap.DerivativeProductFlow.uniform_weight_optimal

#print axioms ProximityGap.DerivativeProductFlow.flow_preserves_graph

#print axioms ProximityGap.DerivativeProductFlow.mixed_polynomial_certificate
