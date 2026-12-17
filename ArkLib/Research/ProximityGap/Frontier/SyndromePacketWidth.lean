/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SyndromeJetPackets
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Retaining multiple distinct labels with one fixed-width packet

The packet equality criterion bounds the number of packet centres on which
two distinct lifts coincide. Averaging the sum of squared multiplicities
gives an explicit lower bound on the number of labels retained at one centre.
This permits partial retention even when every packet has collisions.
-/

namespace ProximityGap.SyndromeDepth

open Finset

variable {L B c : ℕ}

private theorem packet_energy {Y : Type*} [DecidableEq Y] (f : Fin (L+1) → Y) :
    (L+1)^2 ≤ (univ.image f).card *
      ∑ i, (univ.filter fun j => f j = f i).card := by
  let S := univ.image f
  let count (y : Y) := (univ.filter fun j => f j = y).card
  have hm : ∀ i ∈ (univ : Finset (Fin (L+1))), f i ∈ S := fun i hi => mem_image_of_mem _ hi
  have hc : ∑ y ∈ S, count y = L + 1 := by
    simpa [count] using (card_eq_sum_card_fiberwise (f := f) hm).symm
  have hq : (∑ y ∈ S, count y ^ 2) = ∑ i, count (f i) := by
    rw [← sum_fiberwise_of_maps_to (g := f) hm (fun i => count (f i))]
    apply sum_congr rfl
    intro y hy
    calc
      count y ^ 2 = ∑ _i ∈ univ.filter (fun j => f j = y), count y := by
        rw [sum_const, smul_eq_mul, sq]
      _ = _ := sum_congr rfl fun i hi => congrArg count (mem_filter.mp hi).2.symm
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) count
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hc, hq] using cs

/-- If every pair of labels collides at at most c points, a single point keeps
more than B labels whenever the averaged ordered-pair energy permits it. -/
theorem packet_image_gt {X Y : Type*} [DecidableEq Y] (S : Finset X)
    (f : X → Fin (L+1) → Y)
    (hpair : ∀ i j, i ≠ j → (S.filter fun x => f x j = f x i).card ≤ c)
    (hroom : B * (S.card + L * c) < S.card * (L+1)) :
    ∃ x ∈ S, B < (univ.image (f x)).card := by
  classical
  have row (i : Fin (L+1)) :
      ∑ x ∈ S, (univ.filter fun j => f x j = f x i).card ≤ S.card + L * c := by
    simp only [card_filter]
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    apply Nat.add_le_add
    · simp
    · calc
        _ ≤ ∑ _ ∈ univ.erase i, c := sum_le_sum fun j hj => by
          simpa only [card_filter] using hpair i j (Ne.symm (mem_erase.mp hj).1)
        _ = _ := by simp
  by_contra! h
  have bad : S.card * (L+1)^2 ≤ B * ((L+1)*(S.card + L*c)) := by
    calc
      _ = ∑ _x ∈ S, (L+1)^2 := by simp
      _ ≤ ∑ x ∈ S, B * ∑ i, (univ.filter fun j => f x j = f x i).card :=
        sum_le_sum fun x hx => (packet_energy (f x)).trans (Nat.mul_le_mul_right _ (h x hx))
      _ ≤ _ := by
        rw [← mul_sum, sum_comm]
        apply Nat.mul_le_mul_left
        exact (sum_le_sum (s := univ) (fun i _ => row i)).trans_eq (by simp)
  apply (Nat.mul_lt_mul_of_pos_right hroom (show 0 < L + 1 by omega)).not_ge
  calc
    _ = S.card * (L+1)^2 := by ring
    _ ≤ _ := bad
    _ = _ := by ring

open Module

variable {K V A I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A] {m w : ℕ}

/-- A single packet of width w retains more than B of L+1 labels.
The centre may be chosen from any specified finite set of field elements. -/
theorem liftCount_packet [FiniteDimensional K V] [Finite I]
    (U : I → Submodule K V) (E : I → V →ₗ[K] A) (W : Submodule K V)
    (hc : L + 1 ≤ liftCount U E W)
    (S : Finset K) (hw : 0 < w) (hd : finrank K W ≤ m)
    (hroom : B * (S.card + L * ((m-1) / w)) < S.card * (L+1)) :
    ∃ a ∈ S, ∃ t : Fin (B+1) → I, (∀ i, W ≤ U (t i)) ∧
      Function.Injective (fun i (j : Fin w) => E (t i) (jetProbe (finBasis K W) a j.val).val) := by
  classical
  obtain ⟨t, ht, hne⟩ := (le_liftCount_iff U E W (L+1)).mp hc
  let b := finBasis K W
  let f := fun a i (j : Fin w) => E (t i) (jetProbe b a j.val).val
  have pair (i j : Fin (L+1)) (hij : i ≠ j) :
      (S.filter fun a => f a j = f a i).card ≤ (m-1) / w := by
    let T := S.filter fun a => f a j = f a i
    have hsmall : T.card * w < finrank K W := by
      by_contra! h
      have heq : (E (t i)).comp W.subtype = (E (t j)).comp W.subtype := by
        apply eq_of_jetProbe b T (fun _ => w) (by simpa using h)
        intro a ha k hk
        exact congrFun (mem_filter.mp ha).2.symm ⟨k,hk⟩
      obtain ⟨x,hx,hn⟩ := hne i j hij
      exact hn (DFunLike.congr_fun heq ⟨x,hx⟩)
    exact (Nat.le_div_iff_mul_le hw).mpr (show T.card * w ≤ m - 1 by omega)
  obtain ⟨a,ha,keep⟩ := packet_image_gt S f pair hroom
  let Y := univ.image (f a)
  have enough : Nonempty (Fin (B+1) ↪ Y) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_coe]
    exact keep
  obtain ⟨emb⟩ := enough
  have pre (i : Fin (B+1)) : ∃ j, f a j = (emb i).val := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (emb i).property
    exact ⟨j,hj⟩
  choose u hu using pre
  refine ⟨a,ha,fun i => t (u i),fun i => ht (u i),?_⟩
  intro i j he
  exact emb.injective (Subtype.ext ((hu i).symm.trans (he.trans (hu j))))

open Code ReedSolomon

/-- A quantitative list comparison between widths. The source threshold is L
and the target threshold is B. No lower bound on the field size is assumed. -/
theorem lambda_exceeds_packet {K I : Type} [Field K] [Finite K]
    [Fintype I] [DecidableEq I] {k e : ℕ} (α : I ↪ K) (hk : k ≤ Fintype.card I)
    (he : e < Fintype.card I - k) (S : Finset K) (hw : 0 < w)
    (hroom : B * (S.card + L * ((m-1) / w)) < S.card * (L+1))
    (h : (L : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin m) (code α k : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I)) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin w) (code α k : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I) := by
  classical
  rw [lambda_exceeds_iff_realized α hk he, realized_iff_rank] at h
  obtain ⟨W, hd, hc⟩ := h
  obtain ⟨a, _, t, ht, hin⟩ := liftCount_packet _ _ W hc S hw hd hroom
  rw [lambda_exceeds_iff_realized α hk he]
  refine ⟨fun j => (jetProbe (finBasis K W) a j.val).val, t, fun i j => ht i
    (jetProbe (finBasis K W) a j.val).property, ?_⟩
  intro i j hij
  by_contra! heq
  exact hij (hin (funext heq))

#print axioms packet_image_gt
#print axioms liftCount_packet
#print axioms lambda_exceeds_packet

end ProximityGap.SyndromeDepth
