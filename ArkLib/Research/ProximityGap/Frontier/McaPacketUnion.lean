/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Multiset.Pairwise
import ArkLib.Research.ProximityGap.Frontier.McaSitePackets

/-! # Disjoint union of centered roots for a separable layer -/

set_option autoImplicit false
namespace ProximityGap.McaPacketUnion
open Finset Polynomial McaNewtonCuts McaSite McaSiteCredit McaRootPackets McaSitePackets
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {G : Type*}

private def centered (z : F) (P : F[X][X]) : (Ω F)[X] :=
  (taylor (C z) P).map (coeffMap F (Ω F))

private theorem centered_eq (P : F[X][X]) (y z : F)
    (hs : (P.map (algebraMap F[X] (RatFunc F))).Separable) :
    (centered z P).roots = (chart P y z hs).roots.val ∧ centered z P ≠ 0 := by
  have hp : P ≠ 0 := fun h => hs.ne_zero (by rw [h, Polynomial.map_zero])
  let d := ofChart (chart P y z hs) hp
  have he : centered z P = C d.a * ∏ i ∈ d.s, (X - C i) := d.split
  rw [he, roots_C_mul _ d.ha, roots_prod_X_sub_C]
  exact ⟨rfl, mul_ne_zero (C_ne_zero.mpr d.ha)
    (prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)⟩

variable (s : Finset G) (f : G → F[X][X]) (y z : F)
    (sep : ∀ a, ((f a).map (algebraMap F[X] (RatFunc F))).Separable)
    (hs : ((∏ a ∈ s, f a).map (algebraMap F[X] (RatFunc F))).Separable)
include sep hs

/-- Multiset equality retains the no-repetition information. -/
theorem roots_val :
    (chart (∏ a ∈ s, f a) y z hs).roots.val =
      s.val.bind fun a => (chart (f a) y z (sep a)).roots.val := by
  have he : centered z (∏ a ∈ s, f a) = ∏ a ∈ s, centered z (f a) := by
    change ((taylorAlgHom (C z)) (∏ a ∈ s, f a)).map (coeffMap F (Ω F)) = _
    rw [_root_.map_prod, Polynomial.map_prod]
    rfl
  obtain ⟨hr, hn⟩ := centered_eq _ y z hs
  rw [← hr, he, roots_prod _ _ (he ▸ hn)]
  exact Multiset.bind_congr fun a _ => (centered_eq _ y z (sep a)).1

theorem roots_union :
    (chart (∏ a ∈ s, f a) y z hs).roots =
      s.biUnion fun a => (chart (f a) y z (sep a)).roots := by
  ext i
  rw [mem_biUnion, ← Finset.mem_val, roots_val s f y z sep hs, Multiset.mem_bind]
  rfl

theorem roots_disjoint :
    (s : Set G).PairwiseDisjoint fun a => (chart (f a) y z (sep a)).roots := by
  have hn := (chart (∏ a ∈ s, f a) y z hs).roots.nodup
  rw [roots_val s f y z sep hs] at hn
  have hd := (Multiset.nodup_bind.mp hn).2
  let r := fun a => (chart (f a) y z (sep a)).roots.val
  let _ : Std.Symm (fun a b => Disjoint (r a) (r b)) := ⟨fun _ _ h => h.symm⟩
  change s.val.Pairwise (fun a b => Disjoint (r a) (r b)) at hd
  intro a ha b hb hab
  exact Finset.disjoint_val.mp (Multiset.Pairwise.forall hd ha hb hab)

omit sep hs in
theorem score_eq (P : F[X][X]) (hp : (P.map (algebraMap F[X] (RatFunc F))).Separable) :
    (chart P y z hp).x = fun i => score (site y i) := rfl

theorem width_sum (t : ℚ) :
    let c := chart (∏ a ∈ s, f a) y z hs
    let g := fun a => chart (f a) y z (sep a)
    width c.roots c.x t = ∑ a ∈ s, width (g a).roots (g a).x t := by
  intro c g
  unfold width
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  unfold c
  rw [Finset.card_def, Finset.filter_val, roots_val s f y z sep hs,
    Multiset.filter_bind, Multiset.card_bind]
  rfl

theorem pairSum_prod :
    let g := fun a => chart (f a) y z (sep a)
    let w := fun t => ∑ a ∈ s, width (g a).roots (g a).x t
    pairSum (∏ a ∈ s, f a) y z =
      packetOrder (s.biUnion fun a => (g a).roots.image (g a).x)
        (fun t => w t * t) (fun t => w t * (1 - t)) := by
  intro g w
  rw [packet_score _ y z hs]
  have hw : width (chart (∏ a ∈ s, f a) y z hs).roots
      (chart (∏ a ∈ s, f a) y z hs).x = w := funext (width_sum s f y z sep hs)
  rw [hw, roots_union s f y z sep hs, biUnion_image]
  rfl

#print axioms roots_val
#print axioms roots_union
#print axioms roots_disjoint
#print axioms score_eq
#print axioms width_sum
#print axioms pairSum_prod
end
end ProximityGap.McaPacketUnion
