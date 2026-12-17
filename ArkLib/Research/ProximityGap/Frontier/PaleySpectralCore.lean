/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Spectral concentration inside a biased rectangle

Maximize a signed bilinear form with an even-power budget on each side.
The first two variations give exact marginals and a relative spectral gap.
-/

noncomputable section
namespace ProximityGap.PaleySpectralCore
open Filter Finset
open scoped Topology

private def Expansion (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, Continuous r ∧ ∀ t, f t = a + b*t + c*t^2 + r t*t^3

private theorem Expansion.add {f g : ℝ → ℝ} {a b c d e h : ℝ}
    (hf : Expansion f a b c) (hg : Expansion g d e h) :
    Expansion (fun t => f t + g t) (a+d) (b+e) (c+h) := by
  obtain ⟨r,hr,rf⟩ := hf
  obtain ⟨s,hs,sg⟩ := hg
  exact ⟨fun t => r t + s t, hr.add hs, fun t => by simp only [rf,sg]; ring⟩

private theorem Expansion.mul {f g : ℝ → ℝ} {a b c d e h : ℝ}
    (hf : Expansion f a b c) (hg : Expansion g d e h) :
    Expansion (fun t => f t * g t) (a*d) (b*d+a*e) (c*d+b*e+a*h) := by
  obtain ⟨r,hr,rf⟩ := hf
  obtain ⟨s,hs,sg⟩ := hg
  refine ⟨fun t => r t*(d+e*t+h*t^2+s t*t^3) + s t*(a+b*t+c*t^2) +
    b*h + c*e + c*h*t, by fun_prop, fun t => ?_⟩
  simp only [rf,sg]
  ring

private theorem Expansion.scale {f : ℝ → ℝ} {a b c : ℝ} (m : ℝ)
    (hf : Expansion f a b c) : Expansion (fun t => m * f t) (m*a) (m*b) (m*c) := by
  obtain ⟨r,hr,rf⟩ := hf
  exact ⟨fun t => m * r t, continuous_const.mul hr, fun t => by simp only [rf]; ring⟩

private theorem expand_const (m : ℝ) : Expansion (fun _ => m) m 0 0 :=
  ⟨fun _ => 0, continuous_const, fun _ => by ring⟩

private theorem expand_sum {I : Type*} [Fintype I] (f : I → ℝ → ℝ) (a b c : I → ℝ)
    (hf : ∀ i, Expansion (f i) (a i) (b i) (c i)) :
    Expansion (fun t => ∑ i, f i t) (∑ i, a i) (∑ i, b i) (∑ i, c i) := by
  choose r hr he using hf
  refine ⟨fun t => ∑ i, r i t, by fun_prop, fun t => ?_⟩
  simp only [he, sum_add_distrib, ← sum_mul]

private def bin (n : ℕ) : ℝ := (n : ℝ)*((n : ℝ)-1)/2

private theorem expand_pow (w : ℝ) (n : ℕ) :
    Expansion (fun t => (1+t*w)^n) 1 (n*w) (bin n*w^2) := by
  induction n with
  | zero => simpa [bin] using expand_const 1
  | succ n ih =>
    have h : Expansion (fun t => 1+t*w) 1 w 0 :=
      ⟨fun _ => 0, continuous_const, fun _ => by ring⟩
    simp only [pow_succ]
    convert ih.mul h using 1 <;> simp [bin] <;> ring

private theorem variation {f g : ℝ → ℝ} {a b c d e h : ℝ}
    (hf : Expansion f a b c) (hg : Expansion g d e h) (ha : a = d)
    (hle : ∀ t, f t ≤ g t) : b = e ∧ c ≤ h := by
  obtain ⟨r,hr,rf⟩ := hf
  obtain ⟨s,hs,sg⟩ := hg
  let l (t : ℝ) := e-b + (h-c)*t + (s t-r t)*t^2
  have hl : Continuous l := by unfold l; fun_prop
  have hm (t : ℝ) : 0 ≤ t * l t := by
    have hh := hle t
    rw [rf, sg, ha] at hh
    unfold l
    linarith
  have h₁ : 0 ≤ l 0 := by
    apply ge_of_tendsto (hl.continuousWithinAt (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact nonneg_of_mul_nonneg_right (hm t) (show 0 < t from ht)
  have h₂ : l 0 ≤ 0 := by
    apply le_of_tendsto (hl.continuousWithinAt (s := Set.Iio 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact nonpos_of_mul_nonneg_right (hm t) (show t < 0 from ht)
  have he : b = e := by simpa [l, sub_eq_zero, eq_comm] using le_antisymm h₂ h₁
  refine ⟨he, ?_⟩
  let q (t : ℝ) := h-c + (s t-r t)*t
  have hq : Continuous q := by unfold q; fun_prop
  have hq0 : 0 ≤ q 0 := by
    apply ge_of_tendsto (hq.continuousWithinAt (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    apply nonneg_of_mul_nonneg_right _ ht'
    have hh := nonneg_of_mul_nonneg_right (hm t) ht'
    unfold q
    unfold l at hh
    rw [he] at hh
    linarith
  simpa [q] using hq0

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Weighted mean. -/
def avg (μ u : I → ℝ) : ℝ := ∑ i, μ i * u i

/-- Bilinear average for a signed joint measure. -/
def joint (P : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) : ℝ :=
  ∑ i, ∑ j, P i j * (u i * v j)

private theorem expand_avg (μ u : I → ℝ) (N : ℕ) :
    Expansion (fun t => avg μ (fun i => (1+t*u i)^N)) (avg μ 1)
      (N * avg μ u) (bin N * avg μ (u^2)) := by
  have h := expand_sum _ _ _ _ fun i => (expand_pow (u i) N).scale (μ i)
  convert h using 1
  · rfl
  · rfl
  · unfold avg
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · unfold avg
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp only [Pi.pow_apply]; ring

private theorem expand_joint (P : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) (N : ℕ) :
    Expansion (fun t => joint P (fun i => (1+t*u i)^N) (fun j => (1+t*v j)^N))
      (joint P 1 1) (N * (joint P u 1 + joint P 1 v))
      (bin N * (joint P (u^2) 1 + joint P 1 (v^2)) + (N:ℝ)^2 * joint P u v) := by
  have h := expand_sum _ _ _ _ fun i => expand_sum _ _ _ _ fun j =>
    ((expand_pow (u i) N).mul (expand_pow (v j) N)).scale (P i j)
  convert h using 1 <;> unfold joint <;>
    simp only [mul_sum, ← sum_add_distrib, Pi.one_apply, Pi.pow_apply] <;>
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The comparison obtained by varying two vectors at a common maximizing pair. -/
def Stable (N : ℕ) (P : I → J → ℝ) (μ : I → ℝ) (ν : J → ℝ) : Prop :=
  ∀ (a : I → ℝ) (b : J → ℝ),
    ((N : ℝ)+1) * joint P (a^N) (b^N) ≤
      joint P 1 1 * (1 + N * (avg μ (a^(N+1)) * avg ν (b^(N+1))))

private theorem inequalities {N : ℕ} {P : I → J → ℝ} {μ : I → ℝ} {ν : J → ℝ}
    (hs : Stable N P μ ν) (hm : avg μ 1 = 1) (hn : avg ν 1 = 1)
    (u : I → ℝ) (v : J → ℝ) :
    let D := joint P 1 1
    (((N:ℝ)+1) * (N * (joint P u 1 + joint P 1 v)) =
      D * (N * (((N:ℝ)+1)*avg μ u + ((N:ℝ)+1)*avg ν v))) ∧
    (((N:ℝ)+1) * (bin N * (joint P (u^2) 1 + joint P 1 (v^2)) + (N:ℝ)^2 * joint P u v) ≤
      D * (N * (bin (N+1) * avg μ (u^2) + (((N:ℝ)+1)*avg μ u)*(((N:ℝ)+1)*avg ν v) +
        bin (N+1) * avg ν (v^2)))) := by
  have ha := (expand_joint P u v N).scale ((N:ℝ)+1)
  have hb := ((expand_const 1).add (((expand_avg μ u (N+1)).mul
    (expand_avg ν v (N+1))).scale (N:ℝ))).scale (joint P 1 1)
  have hh := variation ha hb (by rw [hm,hn]; ring)
    (fun t => hs (fun i => 1+t*u i) (fun j => 1+t*v j))
  simpa only [hm, hn, Nat.cast_add, Nat.cast_one, one_mul, mul_one, zero_add] using hh

/-- A stable pair has exact signed marginals on each side. -/
theorem marginals {N : ℕ} {P : I → J → ℝ} {μ : I → ℝ} {ν : J → ℝ}
    (hN : 0 < N) (hs : Stable N P μ ν) (hm : avg μ 1 = 1) (hn : avg ν 1 = 1)
    (u : I → ℝ) (v : J → ℝ) :
    joint P u 1 = joint P 1 1 * avg μ u ∧ joint P 1 v = joint P 1 1 * avg ν v := by
  have hz : 0 < ((N:ℝ)+1)*N := by positivity
  have a := (inequalities hs hm hn u 0).1
  have b := (inequalities hs hm hn 0 v).1
  rw [show joint P 1 0 = 0 by simp [joint], show avg ν 0 = 0 by simp [avg]] at a
  rw [show joint P 0 1 = 0 by simp [joint], show avg μ 0 = 0 by simp [avg]] at b
  constructor
  · apply mul_left_cancel₀ hz.ne'
    linarith only [a]
  · apply mul_left_cancel₀ hz.ne'
    linarith only [b]

/-- Relative contraction by 1/N on centered vectors in weighted Euclidean norm. -/
theorem spectral_gap {N : ℕ} {P : I → J → ℝ} {μ : I → ℝ} {ν : J → ℝ}
    (hN : 0 < N) (hs : Stable N P μ ν) (hm : avg μ 1 = 1) (hn : avg ν 1 = 1)
    (u : I → ℝ) (v : J → ℝ) (hu : avg μ u = 0) (hv : avg ν v = 0) :
    2 * N * |joint P u v| ≤ joint P 1 1 * (avg μ (u^2) + avg ν (v^2)) := by
  have bound (w : J → ℝ) (hw : avg ν w = 0) :
      2 * N * joint P u w ≤ joint P 1 1 * (avg μ (u^2) + avg ν (w^2)) := by
    have h := (inequalities hs hm hn u w).2
    obtain ⟨a,b⟩ := marginals hN hs hm hn (u^2) (w^2)
    rw [hu,hw,a,b] at h
    simp only [bin,Nat.cast_add,Nat.cast_one] at h
    apply le_of_mul_le_mul_left _ (show 0 < ((N:ℝ)+1)*N by positivity)
    linarith only [h]
  rcases le_total 0 (joint P u v) with h|h
  · rw [abs_of_nonneg h]; exact bound v hv
  · rw [abs_of_nonpos h]
    have he : joint P u (-v) = -joint P u v := by simp [joint, mul_neg, sum_neg_distrib]
    have hb := bound (-v) (by simp [avg,mul_neg,sum_neg_distrib] at hv ⊢; exact hv)
    rwa [he,neg_sq] at hb

/-- Power budget for one side of the rectangle. -/
def mass (N : ℕ) (x : I → ℝ) := ∑ i, x i ^ (N+1)

/-- The signed joint measure at a pair of weights. -/
def block (K : I → J → ℝ) (N : ℕ) (x : I → ℝ) (y : J → ℝ) (i : I) (j : J) : ℝ :=
  K i j * (x i ^ N * y j ^ N)

private theorem young (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ((N : ℝ)+1)*t^N ≤ 1 + N*t^(N+1) := by
  by_cases hz : t = 0
  · subst t; cases N <;> simp
  have hb := one_add_mul_le_pow (show -2 ≤ t⁻¹ - 1 by have := inv_nonneg.mpr ht; linarith) N
  rw [show (1:ℝ)+(t⁻¹-1)=t⁻¹ by ring, inv_pow] at hb
  have h := mul_le_mul_of_nonneg_right hb (pow_nonneg ht N)
  rw [inv_mul_cancel₀ (pow_ne_zero N hz)] at h
  have hh : 2 - t ≤ t⁻¹ := by
    rw [← one_div, le_div_iff₀ (lt_of_le_of_ne ht (Ne.symm hz))]
    nlinarith [sq_nonneg (t-1)]
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ (N:ℝ)*t^N by positivity)
  rw [pow_succ]
  linarith

private theorem mass_nonneg {N : ℕ} (he : Even (N+1)) (x : I → ℝ) :
    0 ≤ mass N x := sum_nonneg fun _ _ => he.pow_nonneg _

private theorem compact_ball {N : ℕ} (he : Even (N+1)) :
    IsCompact {x : I → ℝ | mass N x ≤ 1} := by
  have hc : Continuous (mass N : (I → ℝ) → ℝ) := by unfold mass; fun_prop
  refine (isCompact_Icc (a := fun _ : I => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_le hc continuous_const) ?_
  intro x hx
  have h (i : I) : |x i| ≤ 1 := by
    have hb : |x i|^(N+1) ≤ 1 := by
      rw [he.pow_abs]
      exact le_trans (single_le_sum (f := fun j => x j ^ (N+1)) (fun _ _ => he.pow_nonneg _)
        (mem_univ i)) hx
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero N) zero_le_one (by simpa using hb)
  exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

private theorem normalize {N : ℕ} (he : Even (N+1)) (x : I → ℝ) :
    ∃ (a : ℝ) (z : I → ℝ), 0 ≤ a ∧ a^(N+1) = mass N x ∧ mass N z ≤ 1 ∧
      ∀ i, x i = a*z i := by
  let a := (mass N x)^((↑(N+1) : ℝ)⁻¹)
  have ha : 0 ≤ a := Real.rpow_nonneg (mass_nonneg he x) _
  have heq : a^(N+1) = mass N x := Real.rpow_inv_natCast_pow (mass_nonneg he x)
    (Nat.succ_ne_zero _)
  by_cases hz : a = 0
  · refine ⟨a, 0, ha, heq, by simp [mass], fun i => ?_⟩
    have hb : x i ^ (N+1) ≤ mass N x :=
      single_le_sum (f := fun j => x j ^ (N+1)) (fun _ _ => he.pow_nonneg _) (mem_univ i)
    rw [← heq, hz, zero_pow (Nat.succ_ne_zero _)] at hb
    have hzero := le_antisymm hb (he.pow_nonneg _)
    simpa using (eq_zero_of_pow_eq_zero hzero)
  refine ⟨a, fun i => x i / a, ha, heq, ?_, fun i => (mul_div_cancel₀ _ hz).symm⟩
  unfold mass
  simp only [div_eq_mul_inv, mul_pow, inv_pow, ← sum_mul]
  rw [show ∑ i, x i ^ (N+1) = a^(N+1) from heq.symm, mul_inv_cancel₀ (pow_ne_zero _ hz)]

private theorem maximize (K : I → J → ℝ) {N : ℕ} (he : Even (N+1)) :
    ∃ (x : I → ℝ) (y : J → ℝ), mass N x ≤ 1 ∧ mass N y ≤ 1 ∧
      ∀ (z : I → ℝ) (w : J → ℝ), mass N z ≤ 1 → mass N w ≤ 1 →
        joint K (z^N) (w^N) ≤ joint K (x^N) (y^N) := by
  let f (p : (I → ℝ) × (J → ℝ)) := joint K (p.1^N) (p.2^N)
  have hc : Continuous f := by unfold f joint; simp only [Pi.pow_apply]; fun_prop
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := ((compact_ball (I := I) he).prod
    (compact_ball (I := J) he)).exists_isMaxOn
      ⟨(0,0), by simp [mass]⟩ hc.continuousOn
  exact ⟨x,y,hxy.1,hxy.2,fun z w hz hw => hmax (a := (z,w)) ⟨hz,hw⟩⟩

private theorem weighted_bound {K : I → J → ℝ} {N : ℕ} (he : Even (N+1))
    {D : ℝ} (hd : 0 ≤ D)
    (hmax : ∀ (z : I → ℝ) (w : J → ℝ), mass N z ≤ 1 → mass N w ≤ 1 →
      joint K (z^N) (w^N) ≤ D) (x : I → ℝ) (y : J → ℝ) :
    ((N:ℝ)+1) * joint K (x^N) (y^N) ≤ D*(1 + N*(mass N x * mass N y)) := by
  obtain ⟨a,z,ha,ea,hz,ez⟩ := normalize he x
  obtain ⟨b,w,hb,eb,hw,ew⟩ := normalize he y
  have e : joint K (x^N) (y^N) = (a*b)^N * joint K (z^N) (w^N) := by
    simp only [joint, mul_sum, Pi.pow_apply, ez, ew, mul_pow]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e, ← ea, ← eb, ← mul_pow]
  calc
    _ ≤ ((N:ℝ)+1) * ((a*b)^N * D) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (hmax z w hz hw) (by positivity)
    _ = D * (((N:ℝ)+1) * (a*b)^N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (young N _ (mul_nonneg ha hb)) hd


private theorem sum_power {N : ℕ} (he : Even (N+1)) {x : I → ℝ} (hx : mass N x = 1) :
    (∑ i, |x i|^N)^(N+1) ≤ (Fintype.card I : ℝ) := by
  let L := ∑ i, |x i|^N
  have hL : 0 ≤ L := sum_nonneg fun _ _ => by positivity
  have hh := sum_le_sum (s := univ) fun i _ => young N (L*|x i|) (by positivity)
  simp only [mul_pow, he.pow_abs, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, ← mul_sum] at hh
  change ((N : ℝ)+1)*(L^N*L) ≤ _ + N * (L^(N+1) * mass N x) at hh
  rw [hx, ← pow_succ] at hh
  change L^(N+1) ≤ _
  linarith

private theorem concentrated_entry {N : ℕ} (he : Even (N+1)) {y : J → ℝ}
    (hy : mass N y = 1) {D a : ℝ} (hd : 0 ≤ D) (K : J → ℝ) (hk : ∀ j, |K j| ≤ 1)
    (h : ∑ j, K j * (a^N * y j^N) = D * a^(N+1)) :
    D^(N+1) * a^(N+1) ≤ (Fintype.card J : ℝ) := by
  by_cases hz : a = 0
  · rw [hz, zero_pow (Nat.succ_ne_zero _), mul_zero]; positivity
  have ha : D * |a| ≤ ∑ j, |y j|^N := by
    apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr hz) N)
    calc
      _ = D * a^(N+1) := by rw [← he.pow_abs, pow_succ]; ring
      _ ≤ |∑ j, K j * (a^N * y j^N)| := by rw [h]; exact le_abs_self _
      _ ≤ ∑ j, |K j * (a^N * y j^N)| := abs_sum_le_sum_abs ..
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul,abs_mul,abs_pow,abs_pow]
        exact mul_le_of_le_one_left (by positivity) (hk j)
  rw [← he.pow_abs a, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) ha _).trans (sum_power he hy)

private theorem lower {K : I → J → ℝ} {N : ℕ} (he : Even (N+1))
    {D : ℝ} (_hd : 0 ≤ D)
    (hmax : ∀ (z : I → ℝ) (w : J → ℝ), mass N z ≤ 1 → mass N w ≤ 1 →
      joint K (z^N) (w^N) ≤ D) (hs : 0 < joint K 1 1) :
    joint K 1 1 ^ (N+1) ≤ ((Fintype.card I : ℝ)*Fintype.card J)^N * D^(N+1) := by
  obtain ⟨a,z,ha,ea,hz,ez⟩ := normalize he (1 : I → ℝ)
  obtain ⟨b,w,hb,eb,hw,ew⟩ := normalize he (1 : J → ℝ)
  have e : joint K 1 1 = (a*b)^N * joint K (z^N) (w^N) := by
    rw [← one_pow N (M := I → ℝ), ← one_pow N (M := J → ℝ)]
    simp only [joint, mul_sum, Pi.pow_apply, ez, ew, mul_pow]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h1 : joint K 1 1 ≤ (a*b)^N * D := by
    rw [e]
    exact mul_le_mul_of_nonneg_left (hmax z w hz hw) (by positivity)
  have h2 := pow_le_pow_left₀ hs.le h1 (N+1)
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, mul_pow a b, ea, eb] at h2
  simpa [mass] using h2

private theorem stable_of_max {K : I → J → ℝ} {N : ℕ} (he : Even (N+1))
    {x : I → ℝ} {y : J → ℝ} (hd : 0 ≤ joint K (x^N) (y^N))
    (hmax : ∀ (z : I → ℝ) (w : J → ℝ), mass N z ≤ 1 → mass N w ≤ 1 →
      joint K (z^N) (w^N) ≤ joint K (x^N) (y^N)) :
    Stable N (block K N x y) (x^(N+1)) (y^(N+1)) := by
  intro a b
  have h := weighted_bound he hd hmax (x*a) (y*b)
  have e (u : I → ℝ) (v : J → ℝ) :
      joint (block K N x y) (u^N) (v^N) = joint K ((x*u)^N) ((y*v)^N) := by
    simp only [joint, block, Pi.mul_apply, Pi.pow_apply, mul_pow]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e1 := e 1 1
  simp only [one_pow, mul_one] at e1
  rw [e, e1]
  simpa only [mass, avg, Pi.pow_apply, Pi.mul_apply, mul_pow] using h

/-- A positive rectangle has a stable weighted restriction. The normalized
row and column probabilities have respective upper bounds n/D^(N+1) and
m/D^(N+1), while the last inequality controls D by the original cut. -/
theorem inverse (K : I → J → ℝ) (hK : ∀ i j, |K i j| ≤ 1) (hs : 0 < joint K 1 1)
    (N : ℕ) (hN : 0 < N) (he : Even (N+1)) :
    ∃ (x : I → ℝ) (y : J → ℝ),
      let P := block K N x y
      let D := joint P 1 1
      let μ := x^(N+1)
      let ν := y^(N+1)
      0 < D ∧ avg μ 1 = 1 ∧ avg ν 1 = 1 ∧ Stable N P μ ν ∧
      (∀ i, D^(N+1) * μ i ≤ (Fintype.card J : ℝ)) ∧
      (∀ j, D^(N+1) * ν j ≤ (Fintype.card I : ℝ)) ∧
      joint K 1 1 ^ (N+1) ≤ ((Fintype.card I : ℝ)*Fintype.card J)^N * D^(N+1) := by
  classical
  obtain ⟨x,y,hx,hy,hm⟩ := maximize K he
  let D := joint K (x^N) (y^N)
  have h0 : 0 ≤ D := by
    simpa [joint,hN.ne',D] using hm 0 0 (by simp [mass]) (by simp [mass])
  have hl := lower he h0 hm hs
  have hd : 0 < D := by
    by_contra! hz
    have h := le_antisymm hz h0
    rw [h,zero_pow (Nat.succ_ne_zero _),mul_zero] at hl
    exact (pow_pos hs _).not_ge hl
  have hx0 := mass_nonneg he x
  have hy0 := mass_nonneg he y
  have hb := weighted_bound he h0 hm x y
  have hprod : 1 ≤ mass N x * mass N y := by
    apply le_of_mul_le_mul_left _ (show 0 < N * D by positivity)
    change ((N : ℝ)+1)*D ≤ D*(1+N*(mass N x * mass N y)) at hb
    linarith only [hb]
  have hx1 := le_antisymm hx (hprod.trans (mul_le_of_le_one_right hx0 hy))
  have hy1 := le_antisymm hy (hprod.trans (mul_le_of_le_one_left hy0 hx))
  let P := block K N x y
  have eD : joint P 1 1 = D := by simp [P,block,joint,D]
  have hu : avg (x^(N+1)) 1 = 1 := by simpa [avg,mass] using hx1
  have hv : avg (y^(N+1)) 1 = 1 := by simpa [avg,mass] using hy1
  have hst := stable_of_max he h0 hm
  refine ⟨x,y,?_⟩
  change 0 < joint P 1 1 ∧ _
  rw [eD]
  refine ⟨hd,hu,hv,hst,?_,?_,hl⟩
  · intro i
    have hi := (marginals hN hst hu hv (fun a => if a = i then 1 else 0) 0).1
    change joint P _ _ = joint P 1 1 * _ at hi
    rw [eD] at hi
    apply concentrated_entry he hy1 hd.le (K i) (hK i)
    simpa [joint,avg,P,block] using hi
  · intro j
    have hj := (marginals hN hst hu hv 0 (fun b => if b = j then 1 else 0)).2
    change joint P _ _ = joint P 1 1 * _ at hj
    rw [eD] at hj
    apply concentrated_entry he hx1 hd.le (fun i => K i j) (fun i => hK i j)
    simpa [joint,avg,P,block,mul_comm] using hj

#print axioms marginals
#print axioms spectral_gap
#print axioms inverse

end ProximityGap.PaleySpectralCore
