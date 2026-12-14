/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SmoothPowerMcaDescent
import ArkLib.Research.ProximityGap.Frontier._MCAReindexThresholdEquiv
import ArkLib.Research.ProximityGap.Frontier.BoundaryFullMass

/-! # Uniform circuit obstructions on smooth evaluation domains

Round the dimension up on a power quotient and lift the boundary error back
through complete fibers. The number of minimal detecting supports on the
quotient suffices to force either a strict majority or every challenge.
-/
set_option autoImplicit false

namespace ProximityGap.WindowPaddedMca
open Code Finset ProximityPrize Polynomial
open scoped NNReal ENNReal

variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [DecidableEq F] [Fintype F]

private theorem more_than_half {q N M : ℕ} (hq : 0 < q) (hn : q ≤ N)
    (hm : N*q ≤ M*(q+N-1)) : q/2 < M := by
  by_contra! h
  have hh := Nat.mul_le_mul_right (q+N-1) (show 2*M ≤ q by omega)
  have ht := Nat.mul_lt_mul_of_pos_left (show q+N-1 < 2*N by omega) hq
  nlinarith

omit [DecidableEq F] in
/-- At least as many minimal detecting supports as field elements force a
strict majority of challenges to be bad for some received pair. -/
theorem half_of_count {n j : ℕ} [NeZero n] (x : Fin n ↪ F) (hj : 0 < j)
    (hc : Fintype.card F ≤ n.choose (j+1)) {δ : ℝ≥0}
    (hs : (1-δ)*(Fintype.card (Fin n) : ℝ≥0) = ((j+1 : ℕ) : ℝ≥0)) :
    1/2 < epsMCA (F := F) (ReedSolomon.code x j : Set (Fin n → F)) δ := by
  classical
  let _ : SampleableType F := SampleableType.ofFintype _
  rw [← BoundarySecurityBudget.rsCode_eq_code]
  obtain ⟨Q,hQ⟩ := Ownership.boundary_production_failure x hj
    (by rw [hs]; exact_mod_cast Nat.lt_succ_self j) hs.le
  let u := finMapTwoWords (fun i => Q.eval (x i)) (fun i => x i ^ j)
  have hu := mcaEvent_prob_le_epsMCA (F := F) (SpikeFloor.rsCode x j : Set (Fin n → F)) δ u
  rw [prob_uniform_eq_card_filter_div_card] at hu
  apply lt_of_not_ge
  intro h
  have hcount := (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos
    (by decide : 0 < 2)).mp (by simpa only [Nat.cast_ofNat, ENNReal.coe_natCast] using hu.trans h :
      _ / (Fintype.card F : ℝ≥0∞) ≤ 1 / ((2 : ℕ) : ℝ≥0∞))
  exact (not_le_of_gt (more_than_half Fintype.card_pos hc hQ)) hcount

/-- Lift a monotone boundary obstruction from any power-of-two quotient of a
smooth grid. The requested radius can include a partially used last fiber. -/
theorem transfer_quotient (D : I ↪ F) [ReedSolomon.Smooth D]
    {h m j k e : ℕ} (hp : ∃ b : ℕ, h = 2^b) (hm : 0 < m) (hn : Fintype.card I = m*h)
    (hj : 0 < j) (hju : j+1 ≤ h) (lower : (j-1)*m < k) (upper : k ≤ j*m)
    (agree : Fintype.card I ≤ e + (j*m+m))
    (width : ℕ) [NeZero width] (P : ℝ≥0∞ → Prop)
    (mono : ∀ {a b}, a ≤ b → P a → P b)
    (base : ∀ [NeZero h] (x : Fin h ↪ F) (δ : ℝ≥0),
      (1-δ)*(Fintype.card (Fin h) : ℝ≥0) = ((j+1 : ℕ) : ℝ≥0) →
      P (epsMCA (F := F) (ReedSolomon.code x j : Set (Fin h → F)) δ)) :
    P (epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) e)) := by
  classical
  let δ : ℝ≥0 := 1 - ((j+1 : ℕ) : ℝ≥0) / h
  have hh' : 0 < (h : ℝ≥0) := by exact_mod_cast (show 0 < h by omega)
  have hδ : (1-δ)*(Fintype.card (Fin h) : ℝ≥0) = ((j+1 : ℕ) : ℝ≥0) := by
    have hr := (div_le_one hh').mpr (show ((j+1 : ℕ) : ℝ≥0) ≤ h by
      exact_mod_cast (show j+1 ≤ h by omega))
    unfold δ
    rw [Fintype.card_fin, tsub_tsub_cancel_of_le hr, div_mul_cancel₀ _ hh'.ne']
  have hg : δ ≤ gridPt (ι := I) e := by
    apply tsub_le_iff_right.mpr
    have hn' : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos
    apply (mul_le_mul_iff_left₀ hn').mp
    rw [one_mul, add_mul, gridPt_mul_card]
    have heq : ((j+1 : ℕ) : ℝ≥0) / h * Fintype.card I = (((j+1)*m : ℕ) : ℝ≥0) := by
      rw [hn, Nat.mul_comm m, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hh'.ne', Nat.cast_mul]
    rw [heq]
    rw [Nat.succ_mul j m]
    exact_mod_cast agree
  obtain ⟨V,size,mem,fib,_,_⟩ := SmoothPowerMcaDescent.exists_smooth_base D hm hn hp
  have hV : Fintype.card V = h := (Fintype.card_coe _).trans size
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; omega)
  let _ : NeZero h := ⟨by omega⟩
  let E := Function.Embedding.subtype (· ∈ V)
  let π (x : I) : V := ⟨D x ^ m, mem x⟩
  have hf (v : V) : (univ.filter fun x => π x = v).card = m := by
    simpa [π,Subtype.ext_iff] using fib v v.property
  let e := (Fintype.equivFinOfCardEq hV).symm
  let x := e.toEmbedding.trans E
  rw [epsMCA_interleaved_eq]
  have lift := FullFiberMcaLift.epsMCA_le_band D E π (X^m) hm hj lower upper
    (by simp) (fun i => by simp [π,E]) hf δ
  rw [ArkLib.ProximityGap.Frontier.MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq
    e x E (fun _ => rfl)] at lift
  exact mono (lift.trans (epsMCA_mono _ hg)) (base x δ hδ)

private theorem transfer (D : I ↪ F) [ReedSolomon.Smooth D]
    {d k s : ℕ} (hd : 0 < d) (hs : 0 < s) (hl : d*(s+1) ≤ Fintype.card I)
    (lo : Fintype.card I ≤ d*k) (hi : Fintype.card I ≤ d*(Fintype.card I-k))
    (width : ℕ) [NeZero width] (P : ℝ≥0∞ → Prop)
    (mono : ∀ {a b}, a ≤ b → P a → P b)
    (base : ∀ {n j : ℕ} [NeZero n] (x : Fin n ↪ F), 0 < j → j+1 ≤ n →
      s ≤ min (j+1) (n-(j+1)) → ∀ δ : ℝ≥0,
      (1-δ)*(Fintype.card (Fin n) : ℝ≥0) = ((j+1 : ℕ) : ℝ≥0) →
      P (epsMCA (F := F) (ReedSolomon.code x j : Set (Fin n → F)) δ)) :
    P (epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (Fintype.card I - k - Fintype.card I / (d*(2*s+2))))) := by
  classical
  let T := d*(s+1)
  let b := Nat.clog 2 T
  let h := 2^b
  have ht : 1 < T := by
    have := Nat.mul_le_mul_right (s+1) (show 1 ≤ d by omega)
    rw [one_mul] at this
    unfold T
    omega
  have th : T ≤ h := Nat.le_pow_clog (by decide : 1 < 2) _
  have hh : h ≤ 2*T := by
    have hp : 0 < b := Nat.clog_pos (by decide : 1 < 2) ht
    have ht' : 2^(b-1) < T := Nat.pow_pred_clog_lt_self 2 ht
    calc
      h = 2*2^(b-1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
      _ ≤ _ := Nat.mul_le_mul_left _ ht'.le
  obtain ⟨a,ha⟩ := ReedSolomon.Smooth.h_card_pow2 D
  have ba : b ≤ a := Nat.clog_le_of_le_pow (hl.trans_eq ha)
  let m := 2^(a-b)
  have hm : 0 < m := pow_pos (by decide) _
  have hn : Fintype.card I = m*h := by
    rw [ha]
    unfold m h
    rw [← pow_add, Nat.sub_add_cancel ba]
  have meet : d*((s+1)*m) ≤ Fintype.card I := by
    rw [← mul_assoc, hn, mul_comm m]
    exact Nat.mul_le_mul_right _ th
  have kl : (s+1)*m ≤ k := Nat.le_of_mul_le_mul_left (meet.trans lo) hd
  have ku : (s+1)*m ≤ Fintype.card I - k := Nat.le_of_mul_le_mul_left (meet.trans hi) hd
  have ha' : 0 < (s+1)*m := Nat.mul_pos (by omega) hm
  let j := (k-1)/m + 1
  have hj : 0 < j := Nat.succ_pos _
  have lower : (j-1)*m < k := by
    unfold j
    rw [Nat.add_sub_cancel]
    have := Nat.div_mul_le_self (k-1) m
    omega
  have upper : k ≤ j*m := by
    have := Nat.lt_mul_div_succ (k-1) hm
    rw [Nat.mul_comm m] at this
    unfold j
    omega
  have hjl := Nat.le_of_mul_le_mul_right (kl.trans upper) hm
  have hju : j+s+1 ≤ h := by
    have hx : k ≤ (h-(s+1))*m := by
      rw [Nat.sub_mul, Nat.mul_comm h m, ← hn]
      omega
    have hy := Nat.lt_of_mul_lt_mul_right (lower.trans_le hx)
    omega
  have he : Fintype.card I / (d*(2*s+2)) ≤ m := by
    rw [show d*(2*s+2) = 2*T by unfold T; ring]
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*T)
    exact ((Nat.div_mul_le_self _ _).trans_eq hn).trans (Nat.mul_le_mul_left _ hh)
  refine transfer_quotient D ⟨b,rfl⟩ hm hn hj (by omega) lower upper
    (by omega) width P mono ?_
  intro _ x δ hδ
  exact base x hj (by omega) (by omega) δ hδ

/-- When the selected and omitted parts both have size at least s, one
can fix all but 2s sites and choose any s sites among the remaining 2s. -/
theorem central_le_choose {n k s : ℕ} (hkn : k ≤ n) (hs : s ≤ min k (n-k)) :
    (2*s).choose s ≤ n.choose k := by
  calc
    (2*s).choose s ≤ (k+s).choose s := Nat.choose_le_choose s (by omega)
    _ = (k+s).choose k := by
      rw [← Nat.choose_symm (show s ≤ k+s by omega), Nat.add_sub_cancel]
    _ ≤ n.choose k := Nat.choose_le_choose k (by omega)

/-- For every positive width, the error exceeds one half at the stated
distance below the interpolation boundary, uniformly over interior rates. -/
theorem half_all_rates_central (D : I ↪ F) [ReedSolomon.Smooth D]
    {d k s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hq : Fintype.card F ≤ (2*s).choose s)
    (hl : d*(s+1) ≤ Fintype.card I)
    (lo : Fintype.card I ≤ d*k) (hi : Fintype.card I ≤ d*(Fintype.card I-k))
    (width : ℕ) [NeZero width] :
    1/2 < epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (Fintype.card I - k - Fintype.card I / (d*(2*s+2)))) := by
  refine transfer D hd hs hl lo hi width (fun v => 1/2 < v)
    (fun h hp => hp.trans_le h) ?_
  intro n j _ x hj hjn hm δ hδ
  exact half_of_count x hj (hq.trans (central_le_choose hjn hm)) hδ

/-- Once the central count exceeds the square of the number of nonzero
field elements, the worst affine line has error one. -/
theorem full_all_rates_central (D : I ↪ F) [ReedSolomon.Smooth D]
    {d k s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hq : (Fintype.card F - 1)^2 < (2*s).choose s)
    (hl : d*(s+1) ≤ Fintype.card I)
    (lo : Fintype.card I ≤ d*k) (hi : Fintype.card I ≤ d*(Fintype.card I-k))
    (width : ℕ) [NeZero width] :
    epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (Fintype.card I - k - Fintype.card I / (d*(2*s+2)))) = 1 := by
  classical
  apply le_antisymm (epsMCA_le_one _ _)
  refine transfer D hd hs hl lo hi width (fun v => 1 ≤ v)
    (fun h hp => hp.trans h) ?_
  intro n j _ x hj hjn hm δ hδ
  let _ : SampleableType F := SampleableType.ofFintype _
  rw [epsMCA_eq_mcaError]
  exact (BoundaryFullMass.mcaError_eq_one x hj
    (by rw [hδ]; exact_mod_cast Nat.lt_succ_self j) hδ.le
    (hq.trans_le (central_le_choose hjn hm))).ge

/-- A sufficient bit bound for a strict majority of bad challenges. -/
theorem half_all_rates (D : I ↪ F) [ReedSolomon.Smooth D]
    {d k s : ℕ} (hd : 0 < d) (hq : Fintype.card F ≤ 2^s)
    (hl : d*(s+1) ≤ Fintype.card I)
    (lo : Fintype.card I ≤ d*k) (hi : Fintype.card I ≤ d*(Fintype.card I-k))
    (width : ℕ) [NeZero width] :
    1/2 < epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (Fintype.card I - k - Fintype.card I / (d*(2*s+2)))) := by
  have hs : 0 < s := by
    by_contra! h
    rw [show s = 0 by omega, pow_zero] at hq
    exact (not_le_of_gt Fintype.one_lt_card) hq
  exact half_all_rates_central D hd hs
    (hq.trans (ArkLib.ProximityGap.Round8CosetWall.two_pow_le_choose_count (2*s) s le_rfl))
    hl lo hi width

/-- With twice the bit margin, every challenge is bad on a single line. -/
theorem full_all_rates (D : I ↪ F) [ReedSolomon.Smooth D]
    {d k s : ℕ} (hd : 0 < d) (hq : Fintype.card F ≤ 2^s)
    (hl : d*(2*s+1) ≤ Fintype.card I)
    (lo : Fintype.card I ≤ d*k) (hi : Fintype.card I ≤ d*(Fintype.card I-k))
    (width : ℕ) [NeZero width] :
    epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (Fintype.card I - k - Fintype.card I / (d*(4*s+2)))) = 1 := by
  classical
  have hs : 0 < s := by
    by_contra! h
    rw [show s = 0 by omega, pow_zero] at hq
    exact (not_le_of_gt Fintype.one_lt_card) hq
  rw [show 4*s = 2*(2*s) by ring]
  refine full_all_rates_central D hd (show 0 < 2*s by omega) ?_ hl lo hi width
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  calc
    (Fintype.card F - 1)^2 < (2^s)^2 :=
      Nat.pow_lt_pow_left (by omega) (by decide)
    _ = 2^(2*s) := by rw [← pow_mul, Nat.mul_comm s 2]
    _ ≤ (2*(2*s)).choose (2*s) :=
      ArkLib.ProximityGap.Round8CosetWall.two_pow_le_choose_count _ _ le_rfl

#print axioms half_all_rates_central
#print axioms full_all_rates_central
#print axioms half_all_rates
#print axioms full_all_rates
end ProximityGap.WindowPaddedMca
