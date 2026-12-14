/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WindowPaddedMca
import ArkLib.Research.ProximityGap.Frontier.CircuitInterior
import ArkLib.Research.ProximityGap.Frontier.SmoothWidthBlocks
import ArkLib.Data.CodingTheory.ListDecodability.SymbolMap

/-!
# Padded lower bounds and simultaneous MCA and list failures

Take twice the bad-label budget before estimating collisions. This permits a
field-dependent quotient length and no absolute cutoff on field size.
The central-count bounds combine the full-fiber circuit argument with
independent choices of marked subsets in disjoint blocks.
-/
set_option autoImplicit false

namespace ProximityGap.WindowPaddedMca
open Code Finset ProximityPrize
open scoped NNReal ENNReal

/-- Retain twice the budget B when it is positive. The unused factor
of B in the collision bound pays for the B labels we can afford to lose. -/
theorem double_room {j h q B : ℕ} (hj : j < h) (hq : h < q) (hb : 2*h*B ≤ q) :
    j * (2*B-1+1).choose 2 < (q-h)*(2*B-1+1-B) := by
  by_cases hz : B = 0
  · subst B
    simp [hq]
  have hB : 1 ≤ 2*B := by omega
  rw [Nat.sub_add_cancel hB, Nat.choose_two_right, show 2*B-B = B by omega,
    show 2*B*(2*B-1) = (2*B-1)*B*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2),
    ← Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (by omega)
  have hmul : h*(2*B-1) ≤ q-h := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm h 2]
    omega
  exact (Nat.mul_lt_mul_of_pos_right hj (by omega : 0 < 2*B-1)).trans_le hmul

variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [DecidableEq F] [Fintype F]

/-- When the quotient has over four times as many marked subsets as field
elements, the folded line has strictly more than one bad challenge in every
`2*h` on average. The same bound holds for all positive widths. -/
theorem inverse_of_choose (D : I ↪ F) [ReedSolomon.Smooth D]
    {h j m k extra : ℕ} (hextra : extra ≤ 1) (hm : 0 < m)
    (hj : 4 ≤ j) (hhalf : 2*j ≤ h)
    (hn : Fintype.card I = m*h) (hp : ∃ b : ℕ, h = 2^b)
    (lo : j*m + extra ≤ k) (hi : k < (j+2)*m)
    (hc : 4*Fintype.card F < h.choose (j+2)) (width : ℕ) [NeZero width] :
    ((2*h : ℕ) : ℝ≥0∞)⁻¹ < epsMCA (F := F)
      ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) ((h-(j+3))*m+1-extra)) := by
  let q := Fintype.card F
  let B := q / (2*h)
  let A := 4*q / h
  have hh : 0 < h := by omega
  have hd : 0 < 2*h := by omega
  have hb : 2*h*B ≤ q := Nat.mul_div_le _ _
  have ha : h*A < h.choose (j+2) := (Nat.mul_div_le _ _).trans_lt hc
  have hs : h*(2*B-1) < (A+1)*(h-(j+2)) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left h (Nat.sub_le (2*B) 1))
    have hv : 4*q < h*(A+1) := Nat.lt_mul_div_succ _ hh
    have hu := Nat.mul_le_mul_left (A+1) (show h ≤ 4*(h-(j+2)) by omega)
    rw [Nat.mul_comm (A+1) h, mul_left_comm (A+1) 4] at hu
    rw [← Nat.mul_assoc, Nat.mul_comm h 2]
    omega
  refine lt_of_lt_of_le ?_ (bad_of_count D hextra hm (by omega) (by omega) hn hp lo hi ha hs
    (B := B) (fun hq => double_room (by omega) hq hb) width)
  have hq : (Fintype.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hz : ((2*h : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hq) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.div_eq_inv_mul, ENNReal.div_lt_iff (Or.inl hz) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast (show Fintype.card F < (B+1)*(2*h) by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ q hd)

/-- A simple sufficient bit-length condition, including dimensions at half rate. -/
theorem inverse_of_size (D : I ↪ F) [ReedSolomon.Smooth D]
    {h j m k extra : ℕ} (hextra : extra ≤ 1) (hm : 0 < m)
    (hj : 4 ≤ j) (hhalf : 2*j ≤ h)
    (hn : Fintype.card I = m*h) (hp : ∃ b : ℕ, h = 2^b)
    (lo : j*m + extra ≤ k) (hi : k < (j+2)*m)
    (hq : Fintype.card F < 2^(j-4)) (width : ℕ) [NeZero width] :
    ((2*h : ℕ) : ℝ≥0∞)⁻¹ < epsMCA (F := F)
      ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) ((h-(j+3))*m+1-extra)) := by
  apply inverse_of_choose D hextra hm hj hhalf hn hp lo hi _ width
  calc
    4*Fintype.card F < 4*2^(j-4) := Nat.mul_lt_mul_of_pos_left hq (by decide)
    _ = 2^(j-2) := by rw [show j-2 = 2+(j-4) by omega, pow_add]; rfl
    _ ≤ h.choose (j+2) := by
      by_cases hcase : 2*(j+2) ≤ h
      · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j-2 ≤ j+2)).trans
          (ArkLib.ProximityGap.Round8CosetWall.two_pow_le_choose_count h _ hcase)
      · rw [← Nat.choose_symm (by omega : j+2 ≤ h)]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j-2 ≤ h-(j+2))).trans
          (ArkLib.ProximityGap.Round8CosetWall.two_pow_le_choose_count h _ (by omega))

/-- Uniform in the dimension, including rates above one half. Take any
power-of-two quotient of length h, with fibers of size m. If both dimension
and codimension cover 2s+2 fibers for a field of at most s bits, then at
two fibers below capacity the error exceeds 1/(2h). -/
theorem inverse_interior (D : I ↪ F) [ReedSolomon.Smooth D]
    {h m k s : ℕ} (hm : 0 < m) (hn : Fintype.card I = m*h) (hp : ∃ b : ℕ, h = 2^b)
    (hq : Fintype.card F < 2^s) (lo : (2*s+2)*m ≤ k)
    (hi : k + (2*s+2)*m ≤ Fintype.card I) (width : ℕ) [NeZero width] :
    ((2*h : ℕ) : ℝ≥0∞)⁻¹ < epsMCA (F := F)
      ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (Fintype.card I - k - 2*m)) := by
  classical
  let q := Fintype.card F
  let j := k / m
  let B := q / (2*h)
  have jl : 2*s+2 ≤ j := (Nat.le_div_iff_mul_le hm).mpr lo
  have jk : j*m ≤ k := Nat.div_mul_le_self _ _
  have kj : k < (j+1)*m := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ k hm
  have jh : j+(2*s+2) ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [Nat.add_mul, Nat.mul_comm h, ← hn]
    omega
  have sp : 0 < s := by
    have := Fintype.card_pos (α := F)
    by_contra! hs
    rw [show s = 0 by omega, pow_zero] at hq
    omega
  have hj : j+2 < h := by omega
  have hd : 0 < 2*h := by omega
  have hb : 2*h*B ≤ q := Nat.mul_div_le _ _
  have hc : h*q < h.choose (j+2) := by
    have hnq : h ≤ q := by
      have hw := Fintype.card_le_of_injective D D.injective
      rw [hn] at hw
      exact (by simpa using Nat.mul_le_mul_right h hm : h ≤ m*h).trans hw
    calc
      h*q < 2^s*2^s := Nat.mul_lt_mul_of_lt_of_lt (hnq.trans_lt hq) hq
      _ = 2^(2*s) := by rw [two_mul, pow_add]
      _ ≤ h.choose (j+2) := by
        by_cases hc : 2*(j+2) ≤ h
        · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*s ≤ j+2)).trans
            (ArkLib.ProximityGap.Round8CosetWall.two_pow_le_choose_count h _ hc)
        · rw [← Nat.choose_symm (by omega : j+2 ≤ h)]
          exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*s ≤ h-(j+2))).trans
            (ArkLib.ProximityGap.Round8CosetWall.two_pow_le_choose_count h _ (by omega))
  have hs : h*(2*B-1) < (q+1)*(h-(j+2)) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left h (Nat.sub_le (2*B) 1))
    have hl := Nat.mul_le_mul_left (q+1) (show 1 ≤ h-(j+2) by omega)
    rw [Nat.mul_one] at hl
    rw [mul_assoc] at hb
    rw [mul_left_comm h]
    omega
  have hk : k < (j+2)*m := by rw [Nat.succ_mul (j+1)]; omega
  have hdif : (h-(j+3))*m + 1 ≤ Fintype.card I - k - 2*m := by
    have he : (h-(j+3))*m + (j+1)*m + 2*m = Fintype.card I := by
      rw [← Nat.add_mul, ← Nat.add_mul, hn, Nat.mul_comm m]
      congr 1
      omega
    omega
  apply lt_of_lt_of_le _ (epsMCA_mono _ (gridPt_mono hdif))
  refine lt_of_lt_of_le ?_ (bad_of_count D (extra := 0) (by decide) hm (by omega) hj hn hp
    jk hk hc hs (B := B) (fun hv => double_room (by omega) hv hb) width)
  have hz : ((2*h : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hq' : (Fintype.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hq') (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.div_eq_inv_mul, ENNReal.div_lt_iff (Or.inl hz) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast (show Fintype.card F < (B+1)*(2*h) by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ q hd)

omit [Nonempty I] in
/-- Repeat the central subset choice independently in 2m blocks. At the
common radius n−k−m the cost of fixing coefficients and a product is at
most q^m, so q^r below the central coefficient gives a list over q^((2r−1)m). -/
theorem list_central (D : I ↪ F) [ReedSolomon.Smooth D]
    {d k s r : ℕ} (hd : 0 < d) (hr : 0 < r) (hq : Fintype.card F ^ r < (2*s).choose s)
    (hl : d*(2*s+2) ≤ Fintype.card I)
    (lo : Fintype.card I ≤ d*k) (hi : Fintype.card I ≤ d*(Fintype.card I-k))
    (width : ℕ) [NeZero width] :
    let m := Fintype.card I / (d*(2*s+2))
    ((Fintype.card F ^ ((2*r-1)*m) : ℕ) : ℕ∞) <
      Lambda ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
        (((Fintype.card I - k - m : ℕ) : ℝ) / (Fintype.card I : ℝ)) := by
  classical
  intro m
  let q := Fintype.card F
  let n := Fintype.card I
  have hm : 0 < m := Nat.div_pos hl (Nat.mul_pos hd (by omega))
  have hnm : d*((2*s+2)*m) ≤ Fintype.card I := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have kl := Nat.le_of_mul_le_mul_left (hnm.trans lo) hd
  have ku := Nat.le_of_mul_le_mul_left (hnm.trans hi) hd
  have ident : (2*s+2)*m = s*(2*m)+2*m := by ring
  have hsub : s*(2*m) ≤ min (k+1+(m-1)) (n-(k+1+(m-1))) := by unfold n; omega
  have hc : n * q^(m-1) * q^((2*r-1)*m) < n.choose (k+1+(m-1)) := by
    have hsize : n ≤ q := Fintype.card_le_of_injective D D.injective
    calc
      _ ≤ q * q^(m-1) * q^((2*r-1)*m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize)
      _ = (q^r)^(2*m) := by
        rw [← pow_succ', Nat.sub_add_cancel hm, ← pow_add, ← pow_mul]
        congr 1
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc, mul_left_comm r]
        have := Nat.mul_le_mul_right m (show 1 ≤ r by omega)
        rw [Nat.one_mul] at this
        omega
      _ < ((2*s).choose s)^(2*m) := Nat.pow_lt_pow_left hq (by omega)
      _ ≤ (2*s*(2*m)).choose (s*(2*m)) := SmoothWidthBlocks.block_pow _ _ _
      _ ≤ _ := by
        rw [Nat.mul_assoc]
        exact central_le_choose (by unfold n; omega) hsub
  have hw := SmoothDeepMcaThreshold.smooth_list_lower D (a := m-1)
    (L := q^((2*r-1)*m)) (by omega : 0 < k) hc
  rw [show k+1+(m-1) = k+m by omega, ← Nat.sub_sub] at hw
  apply hw.trans_le
  apply Lambda_le_of_injective_comp (e := fun x : F => fun _ : Fin width => x)
  · exact fun _ _ he => congrFun he 0
  · exact fun _ hx _ => hx

/-- More than half the challenges fail, and the list is larger than q^m at
the same radius. The received words for the two claims can differ. -/
theorem simultaneous (D : I ↪ F) [ReedSolomon.Smooth D]
    {d k s : ℕ} (hd : 0 < d) (hs : 0 < s) (hq : Fintype.card F < (2*s).choose s)
    (hl : d*(2*s+2) ≤ Fintype.card I)
    (lo : Fintype.card I ≤ d*k) (hi : Fintype.card I ≤ d*(Fintype.card I-k))
    (width : ℕ) [NeZero width] :
    let m := Fintype.card I / (d*(2*s+2))
    let e := Fintype.card I - k - m
    let C := (ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width)
    1/2 < epsMCA (F := F) C (gridPt (ι := I) e) ∧
    ((Fintype.card F ^ m : ℕ) : ℕ∞) < Lambda C ((e : ℝ) / (Fintype.card I : ℝ)) := by
  refine ⟨half_all_rates_central D hd hs hq.le
    ((Nat.mul_le_mul_left d (by omega : s+1 ≤ 2*s+2)).trans hl) lo hi width, ?_⟩
  simpa only [show 2*1-1 = (1 : ℕ) by decide, one_mul] using
    list_central D (s := s) hd (by decide : 0 < 1) (by simpa only [pow_one] using hq) hl lo hi width

/-- A single line can fail on every challenge. At the same radius a list
larger than q^(3m) exists. Neither statement requires an analytic estimate. -/
theorem simultaneous_full (D : I ↪ F) [ReedSolomon.Smooth D]
    {d k s : ℕ} (hd : 0 < d) (hs : 0 < s) (hq : Fintype.card F ^ 2 < (2*s).choose s)
    (hl : d*(2*s+2) ≤ Fintype.card I)
    (lo : Fintype.card I ≤ d*k) (hi : Fintype.card I ≤ d*(Fintype.card I-k))
    (width : ℕ) [NeZero width] :
    let m := Fintype.card I / (d*(2*s+2))
    let e := Fintype.card I - k - m
    let C := (ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C (gridPt (ι := I) e) = 1 ∧
    ((Fintype.card F ^ (3*m) : ℕ) : ℕ∞) < Lambda C ((e : ℝ) / (Fintype.card I : ℝ)) := by
  refine ⟨full_all_rates_central D hd hs
    ((Nat.pow_le_pow_left (Nat.sub_le _ 1) 2).trans_lt hq)
    ((Nat.mul_le_mul_left d (by omega : s+1 ≤ 2*s+2)).trans hl) lo hi width, ?_⟩
  exact list_central D hd (by decide : 0 < 2) hq hl lo hi width


set_option maxRecDepth 8192 in
/-- Central counts for strict majorities and full error through 256-bit fields. -/
theorem margins_256 :
    2^256 < (2*131 : ℕ).choose 131 ∧ 2^512 < (2*259 : ℕ).choose 259 := by
  constructor
  · rw [Nat.choose_eq_factorial_div_factorial (by decide : 131 ≤ 2*131)]
    decide +kernel
  · rw [Nat.choose_eq_factorial_div_factorial (by decide : 259 ≤ 2*259)]
    decide +kernel

/-- Uniform 256-bit version at two radii, with a strict list obstruction at
each radius. No special prime or generator is required. -/
theorem both_256 (D : I ↪ F) [ReedSolomon.Smooth D]
    {d k : ℕ} (hd : 0 < d) (hq : Fintype.card F ≤ 2^256)
    (hl : d*520 ≤ Fintype.card I)
    (lo : Fintype.card I ≤ d*k) (hi : Fintype.card I ≤ d*(Fintype.card I-k))
    (width : ℕ) [NeZero width] :
    let a := Fintype.card I / (d*264)
    let b := Fintype.card I / (d*520)
    let e := fun m => Fintype.card I - k - m
    let C := (ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width)
    (1/2 < epsMCA (F := F) C (gridPt (ι := I) (e a)) ∧
      ((Fintype.card F ^ a : ℕ) : ℕ∞) < Lambda C (((e a : ℕ) : ℝ) / (Fintype.card I : ℝ))) ∧
    (epsMCA (F := F) C (gridPt (ι := I) (e b)) = 1 ∧
      ((Fintype.card F ^ (3*b) : ℕ) : ℕ∞) < Lambda C (((e b : ℕ) : ℝ) / (Fintype.card I : ℝ))) := by
  have hsq : Fintype.card F ^ 2 ≤ 2^512 := by
    rw [show 512 = 256*2 by decide, pow_mul]
    exact Nat.pow_le_pow_left hq _
  exact ⟨simultaneous D hd (by decide : 0 < 131) (hq.trans_lt margins_256.1)
    ((Nat.mul_le_mul_left d (by decide : 264 ≤ 520)).trans hl) lo hi width,
    simultaneous_full D hd (by decide : 0 < 259) (hsq.trans_lt margins_256.2) hl lo hi width⟩

private theorem few_misses {q N M r : ℕ} (hr : q^2 < N*(r+1))
    (hm : N*q ≤ M*(q+N-1)) : q-r ≤ M := by
  by_contra! h
  have hsmall : M + (r+1) ≤ q := by omega
  have ha := Nat.mul_le_mul_left N hsmall
  have hb := Nat.mul_le_mul_right q (show M ≤ q by omega)
  have hc := hm.trans (Nat.mul_le_mul_left M (Nat.sub_le (q+N) 1))
  nlinarith

/-- The second moment bounds the number of missing challenges, with no
rounding of the field size. A miss budget of zero gives full error. -/
theorem quotient_density (D : I ↪ F) [ReedSolomon.Smooth D]
    {h m j k e r : ℕ} (hp : ∃ b : ℕ, h = 2^b) (hm : 0 < m) (hn : Fintype.card I = m*h)
    (hj : 0 < j) (hju : j+1 ≤ h) (lower : (j-1)*m < k) (upper : k ≤ j*m)
    (agree : Fintype.card I ≤ e + (j*m+m))
    (hr : Fintype.card F ^ 2 < h.choose (j+1) * (r+1)) (width : ℕ) [NeZero width] :
    ((Fintype.card F - r : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
        (gridPt (ι := I) e) := by
  classical
  refine transfer_quotient D hp hm hn hj hju lower upper agree width
    (fun v => ((Fintype.card F - r : ℕ) : ℝ≥0∞) / Fintype.card F ≤ v)
    (fun h hp => hp.trans h) ?_
  intro _ x δ hs
  let _ : SampleableType F := SampleableType.ofFintype _
  rw [← BoundarySecurityBudget.rsCode_eq_code]
  obtain ⟨Q,hQ⟩ := Ownership.boundary_production_failure x hj
    (by rw [hs]; exact_mod_cast Nat.lt_succ_self j) hs.le
  let u := finMapTwoWords (fun i => Q.eval (x i)) (fun i => x i ^ j)
  have hu := mcaEvent_prob_le_epsMCA (F := F) (SpikeFloor.rsCode x j : Set (Fin h → F)) δ u
  rw [prob_uniform_eq_card_filter_div_card] at hu
  simp only [ENNReal.coe_natCast] at hu
  exact (ENNReal.div_le_div_right (Nat.cast_le.mpr (few_misses hr hQ)) _).trans hu

omit [Nonempty I] in
/-- The same quotient supplies a list at the exact multiple k = jm.
There are at least C^m supports when C is the number of quotient circuits.
Fixing their product and the other m-1 leading coefficients costs at most q^m. -/
theorem quotient_list (D : I ↪ F) [ReedSolomon.Smooth D]
    {h m j x y L : ℕ} (hm : 0 < m) (hn : Fintype.card I = m*h) (hj : 0 < j)
    (hq : Fintype.card F ≤ 2^x) (hc : 2^y < h.choose (j+1))
    (hexp : x*(m+L) ≤ y*m) (width : ℕ) [NeZero width] :
    ((Fintype.card F ^ L : ℕ) : ℕ∞) <
      Lambda ((ReedSolomon.code D (j*m) : Set (I → F)) ^⋈ (Fin width))
        (((Fintype.card I - j*m - m : ℕ) : ℝ) / (Fintype.card I : ℝ)) := by
  classical
  let q := Fintype.card F
  let n := Fintype.card I
  have hs : n * q^(m-1) * q^L < n.choose (j*m+1+(m-1)) := by
    have hsize : n ≤ q := Fintype.card_le_of_injective D D.injective
    calc
      _ ≤ q * q^(m-1) * q^L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize)
      _ = q^(m+L) := by rw [← pow_succ', Nat.sub_add_cancel hm, ← pow_add]
      _ ≤ (2^x)^(m+L) := Nat.pow_le_pow_left hq _
      _ = 2^(x*(m+L)) := (pow_mul _ _ _).symm
      _ ≤ 2^(y*m) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2^y)^m := pow_mul _ _ _
      _ < (h.choose (j+1))^m := Nat.pow_lt_pow_left hc hm.ne'
      _ ≤ (h*m).choose ((j+1)*m) := SmoothWidthBlocks.block_pow _ _ _
      _ = _ := by
        unfold n
        rw [hn, Nat.mul_comm h m, Nat.succ_mul, show j*m+1+(m-1) = j*m+m by omega]
  have hw := SmoothDeepMcaThreshold.smooth_list_lower D (a := m-1)
    (L := q^L) (Nat.mul_pos hj hm) hs
  rw [show j*m+1+(m-1) = j*m+m by omega, ← Nat.sub_sub] at hw
  apply hw.trans_le
  apply Lambda_le_of_injective_comp (e := fun x : F => fun _ : Fin width => x)
  · exact fun _ _ he => congrFun he 0
  · exact fun _ hx _ => hx

#print axioms quotient_list
#print axioms quotient_density

set_option maxRecDepth 8192 in
private theorem half_margins :
    2^507 < (512 : ℕ).choose 257 ∧ 2^512 < (512 : ℕ).choose 257 * 29 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 257 ≤ 512)]
  decide +kernel

set_option maxRecDepth 8192 in
/-- At half rate a line misses at most 28 challenges at 255/512 errors,
and a (possibly different) center has a list exceeding q^2056192.
The domain may be any smooth grid, including a shifted one. -/
theorem half_256 (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2^30) (hq : Fintype.card F ≤ 2^256)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code D (2^29) : Set (I → F)) ^⋈ (Fin width)
    ((Fintype.card F - 28 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) C (gridPt (ι := I) 534773760) ∧
    ((Fintype.card F ^ 2056192 : ℕ) : ℕ∞) <
      Lambda C ((534773760 : ℝ) / (Fintype.card I : ℝ)) := by
  have hsize : Fintype.card I = 2097152 * 512 := hn.trans (by decide)
  have hsq : Fintype.card F ^ 2 ≤ 2^512 := by
    rw [show 512 = 256*2 by decide, pow_mul]
    exact Nat.pow_le_pow_left hq _
  constructor
  · exact quotient_density D (h := 512) (j := 256) (m := 2097152) (r := 28)
      (k := 2^29) (e := 534773760) ⟨9,by decide⟩ (by decide) hsize (by decide) (by decide) (by decide) (by decide)
      (by rw [hn]; decide) (by
        rw [show 256+1 = (257 : ℕ) by decide, show 28+1 = (29 : ℕ) by decide]
        exact hsq.trans_lt half_margins.2) width
  · have ht := quotient_list D (j := 256) (L := 2056192) (m := 2097152)
      (by decide) hsize (by decide) hq half_margins.1 (by decide) width
    rw [show Fintype.card I - 256*2097152 - 2097152 = 534773760 by rw [hn]; decide,
      Nat.cast_ofNat] at ht
    exact ht

#print axioms half_256

#print axioms both_256
#print axioms list_central
#print axioms simultaneous
#print axioms simultaneous_full
#print axioms inverse_interior
#print axioms double_room
#print axioms inverse_of_choose
#print axioms inverse_of_size
end ProximityGap.WindowPaddedMca
