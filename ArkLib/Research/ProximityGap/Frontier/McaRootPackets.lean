/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaNestedDiscriminants
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-! # Root packets and the order of a split discriminant

The resultant of a monic polynomial and its derivative agrees with its
discriminant up to sign. Its valuation bounds a sum over ordered pairs
of distinct root indices. Grouping equal clipped valuations gives the
Newton packet formula, including pairs within a packet. -/

set_option autoImplicit false
namespace ProximityGap.McaRootPackets

open Finset Polynomial
noncomputable section
variable {ι κ E : Type*} [Field E] (s : Finset ι)

/-- The signed discriminant of the monic polynomial with indexed roots r. -/
def signedDisc (r : ι → E) : E :=
  let p := ∏ a ∈ s, (X - C (r a))
  resultant p (derivative p)

variable [DecidableEq ι]

/-- Use ordered pairs so no ordering of the splitting field is required. -/
theorem signedDisc_eq (r : ι → E) :
    signedDisc s r = ∏ a ∈ s, ∏ b ∈ s.erase a, (r a - r b) := by
  unfold signedDisc
  dsimp only
  rw [resultant_prod_left s (fun a => X - C (r a)) _ _ (by simp) le_rfl]
  refine prod_congr rfl fun a ha => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
  rw [← prod_erase_mul s (fun b => X - C (r b)) ha, derivative_mul]
  simp [eval_prod]

omit [DecidableEq ι] in
private theorem order_prod (ν : AddValuation E (WithTop ℚ)) (f : ι → E) (x : ι → ℚ)
    (hx : ∀ a ∈ s, (x a : WithTop ℚ) ≤ ν (f a)) :
    ((∑ a ∈ s, x a : ℚ) : WithTop ℚ) ≤ ν (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha, sum_insert ha, ν.map_mul, WithTop.coe_add]
    exact add_le_add (hx a (mem_insert_self _ _)) (ih fun b hb => hx b (mem_insert_of_mem hb))

/-- Twice the sum over unordered pairs. Values may coincide at distinct roots. -/
def pairOrder (x : ι → ℚ) : ℚ :=
  ∑ a ∈ s, ∑ b ∈ s.erase a, min (x a) (x b)

/-- Any finite lower bounds on the root orders suffice. In particular
one can use orders clipped at one, including one for a root at zero. -/
theorem pairOrder_le (ν : AddValuation E (WithTop ℚ)) (r : ι → E) (x : ι → ℚ)
    (hx : ∀ a ∈ s, (x a : WithTop ℚ) ≤ ν (r a)) :
    (pairOrder s x : WithTop ℚ) ≤ ν (signedDisc s r) := by
  rw [signedDisc_eq]
  unfold pairOrder
  refine order_prod s ν _ _ fun a ha => order_prod _ ν _ _ fun b hb => ?_
  rw [WithTop.coe_min]
  exact (min_le_min (hx a ha) (hx b (mem_of_mem_erase hb))).trans (ν.map_sub _ _)

/-- The excess over the baseline e(e−1) is a sum over all pairs,
including the diagonal. -/
theorem pairOrder_eq (x : ι → ℚ) :
    pairOrder s x = (∑ a ∈ s, x a) * ((∑ a ∈ s, x a) - 1) +
      ∑ a ∈ s, ∑ b ∈ s, (min (x a) (x b) - x a * x b) := by
  have h : pairOrder s x + ∑ a ∈ s, x a = ∑ a ∈ s, ∑ b ∈ s, min (x a) (x b) := by
    unfold pairOrder
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    simpa using sum_erase_add _ (fun b => min (x a) (x b)) ha
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul]
  linarith only [h]

/-- Newton packet score. For a slope u/(u+v) repeated u+v times,
the total clipped order is u and the complementary mass is v. -/
def packetOrder (t : Finset κ) (u v : κ → ℚ) : ℚ :=
  (∑ a ∈ t, u a) * ((∑ a ∈ t, u a) - 1) +
    ∑ a ∈ t, ∑ b ∈ t, min (u a * v b) (v a * u b)

private theorem scale_min (x y a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (b * (min x y - x * y)) =
      min ((a * x) * (b * (1 - y))) ((a * (1 - x)) * (b * y)) := by
  rw [← min_sub_sub_right, mul_min_of_nonneg _ _ hb, mul_min_of_nonneg _ _ ha]
  congr 1 <;> ring

variable [DecidableEq κ]

/-- The number of root indices in each packet. -/
def width (g : ι → κ) (k : κ) : ℚ := (s.filter fun a => g a = k).card

/-- Group equal clipped orders without requiring any coefficients
at interior lattice points of a Newton edge to survive. -/
theorem pairOrder_packets (t : Finset κ) (g : ι → κ) (hg : ∀ a ∈ s, g a ∈ t)
    (z : κ → ℚ) :
    pairOrder s (fun a => z (g a)) =
      packetOrder t (fun k => width s g k * z k) (fun k => width s g k * (1 - z k)) := by
  have fiber (f : κ → ℚ) : ∑ a ∈ s, f (g a) = ∑ k ∈ t, width s g k * f k := by
    simpa only [width, sum_const, nsmul_eq_mul] using (sum_fiberwise_of_maps_to' hg f).symm
  have hw (k : κ) : 0 ≤ width s g k := Nat.cast_nonneg _
  rw [pairOrder_eq, fiber z, packetOrder]
  congr 1
  rw [fiber (fun k => ∑ b ∈ s, (min (z k) (z (g b)) - z k * z (g b)))]
  refine sum_congr rfl fun a _ => ?_
  rw [fiber (fun k => min (z a) (z k) - z a * z k), mul_sum]
  exact sum_congr rfl fun b _ => scale_min _ _ _ _ (hw a) (hw b)

/-- A local list of indexed roots together with a grouping by packet.
Different packets may have the same clipped valuation. -/
structure PacketData (ι κ E : Type*) [Field E] where
  roots : Finset ι
  packets : Finset κ
  group : ι → κ
  mem : ∀ a ∈ roots, group a ∈ packets
  r : ι → E
  z : κ → ℚ
  ν : AddValuation E (WithTop ℚ)
  lower : ∀ a ∈ roots, (z (group a) : WithTop ℚ) ≤ ν (r a)

/-- The score obtained using both packet coordinates. -/
def PacketData.score (p : PacketData ι κ E) : ℚ :=
  packetOrder p.packets (fun k => width p.roots p.group k * p.z k)
    (fun k => width p.roots p.group k * (1 - p.z k))

omit [DecidableEq ι]

/-- Lower bound on the order of the actual derivative resultant. -/
theorem PacketData.bound (p : PacketData ι κ E) :
    (p.score : WithTop ℚ) ≤ p.ν (signedDisc p.roots p.r) := by
  classical
  rw [score, ← pairOrder_packets p.roots p.packets p.group p.mem p.z]
  exact pairOrder_le p.roots p.ν p.r _ p.lower

variable {F G : Type*} [Field F]

omit [DecidableEq κ] in
/-- A normalized valuation over the site recovers the global root
multiplicity, even if the local signed discriminant differs by a unit.
The hypotheses on the ring map specify the local parameter and units. -/
theorem PacketData.chart_order (p : PacketData ι κ E) (P : F[X]) (hP : P ≠ 0)
    (y : F) (φ : F[X] →+* E)
    (hparam : p.ν (φ (X - C y)) = ((1 : ℚ) : WithTop ℚ))
    (hunits : ∀ q : F[X], q.eval y ≠ 0 → p.ν (φ q) = 0)
    (u : E) (hu : p.ν u = 0) (heq : signedDisc p.roots p.r = u * φ P) :
    p.ν (signedDisc p.roots p.r) = ((P.rootMultiplicity y : ℚ) : WithTop ℚ) := by
  obtain ⟨q, hq, hn⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP y
  rw [dvd_iff_isRoot, IsRoot] at hn
  rw [heq, p.ν.map_mul, hu, zero_add]
  conv_lhs => rw [hq, map_mul, map_pow, p.ν.map_mul, p.ν.map_pow, hparam, hunits q hn, add_zero]
  rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]

/-- Compare the local derivative resultants with one nonzero global
discriminant polynomial, allowing a local change of coordinates by a unit. -/
theorem sum_scores (sites : Finset F) (p : F → PacketData ι κ E) (P : F[X])
    (hchart : ∀ y ∈ sites, (p y).ν (signedDisc (p y).roots (p y).r) ≤
      ((P.rootMultiplicity y : ℚ) : WithTop ℚ)) :
    ∑ y ∈ sites, (p y).score ≤ (P.natDegree : ℚ) := by
  calc
    _ ≤ ∑ y ∈ sites, (P.rootMultiplicity y : ℚ) := sum_le_sum fun y hy =>
      WithTop.coe_le_coe.mp ((p y).bound.trans (hchart y hy))
    _ ≤ _ := by exact_mod_cast (sum_rootMultiplicity_le_natDegree (W := P) sites)

open McaNestedDiscriminants

/-- Pass the packet formula to the nested credit bound. The outstanding
algebraic inputs are the chart comparison with the global discriminant
and the weighted degree bound on that polynomial. -/
theorem packet_credit (groups : Finset G) (m : G → ℕ) {h : ℕ} (sites : Finset F)
    (hm : ∀ a ∈ groups, m a ≤ h) (D : ℚ) (v : G → ℕ) (Δ : G → ℚ) (α : ℕ → ℚ)
    (p : ℕ → F → PacketData ι κ E) (P : ℕ → F[X])
    (hD : 2 * D ≤ (sites.card : ℚ)) (hΔ : ∀ a ∈ groups, (v a : ℚ) * D ≤ Δ a)
    (hα : ∀ i ∈ range h, 0 ≤ α i)
    (hcal : ∀ i ∈ range h, 2 * α i * ((layerDegree groups m v i : ℚ) - 1) ≤ sites.card)
    (hchart : ∀ i ∈ range h, ∀ y ∈ sites,
      (p i y).ν (signedDisc (p i y).roots (p i y).r) ≤
        (((P i).rootMultiplicity y : ℚ) : WithTop ℚ))
    (hdeg : ∀ i ∈ range h, ((P i).natDegree : ℚ) ≤
      ((layerDegree groups m v i : ℚ) - 1) *
        (2 * (∑ a ∈ layer groups m i, Δ a) - layerDegree groups m v i * D)) :
    (∑ y ∈ sites, ∑ i ∈ range h, credit D (layerDegree groups m v i) (α i) (p i y).score) ≤
      sites.card * ∑ a ∈ groups, (m a : ℚ) * Δ a := by
  refine nested_credit groups m sites hm D v Δ α (fun i y => (p i y).score) hD hΔ hα hcal ?_
  exact fun i hi => (sum_scores sites (p i) (P i) (hchart i hi)).trans (hdeg i hi)

#print axioms signedDisc_eq
#print axioms pairOrder_le
#print axioms pairOrder_packets
#print axioms PacketData.bound
#print axioms PacketData.chart_order
#print axioms sum_scores
#print axioms packet_credit

end
end ProximityGap.McaRootPackets
