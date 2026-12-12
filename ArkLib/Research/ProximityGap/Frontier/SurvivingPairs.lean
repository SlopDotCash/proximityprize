/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Std

/-!
# Averaging pair counts selected after a puncture

The objects in the sample list may repeat. A different candidate can maximize
the surviving pair count at each sample. A falling-factorial bound on each
fixed candidate still suffices for a bound on the mean of the maximum.
The proof uses natural numbers throughout, including the tangent-line step.
-/

namespace ProximityGap.SurvivingPairs

set_option autoImplicit false

/-- Number of ordered selections of distinct objects. -/
def falling (x : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => falling x j * (x - j)

theorem power_le_falling (x j : Nat) : (x - j) ^ (j+1) ≤ falling x (j+1) := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [Nat.pow_succ, falling]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.pow_le_pow_left (by omega : x - (j+1) ≤ x-j) _) ih)

private theorem two_terms (x a j : Nat) : a*x^j + x*a^j ≤ x^(j+1) + a^(j+1) := by
  rw [Nat.pow_succ, Nat.pow_succ]
  by_cases h : x ≤ a
  · have h' := Nat.pow_le_pow_left h j
    have := Nat.mul_le_mul_right (a-x) h'
    rw [Nat.mul_sub, Nat.mul_sub] at this
    have h₁ := Nat.mul_le_mul_left (x^j) h
    have h₂ := Nat.mul_le_mul_left (a^j) h
    rw [Nat.mul_comm a (x^j), Nat.mul_comm x (a^j)]
    omega
  · have h' := Nat.pow_le_pow_left (by omega : a ≤ x) j
    have := Nat.mul_le_mul_right (x-a) h'
    rw [Nat.mul_sub, Nat.mul_sub] at this
    have h₁ := Nat.mul_le_mul_left (x^j) (by omega : a ≤ x)
    have h₂ := Nat.mul_le_mul_left (a^j) (by omega : a ≤ x)
    rw [Nat.mul_comm a (x^j), Nat.mul_comm x (a^j)]
    omega

/-- A supporting line to the integral power function, with no subtraction. -/
theorem tangent (x a j : Nat) : (j+1)*a^j*x ≤ x^(j+1) + j*a^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_left a ih
    have k := two_terms x a (j+1)
    rw [Nat.mul_add] at h
    rw [show (j+1+1)*a^(j+1)*x = a*((j+1)*a^j*x) + x*a^(j+1) by
          rw [Nat.pow_succ]; grind,
        show (j+1)*a^(j+1+1) = a*(j*a^(j+1)) + a^(j+1+1) by
          rw [Nat.pow_succ a (j+1)]; grind]
    omega

variable {Ω α : Type}

/-- Sum over observations, with multiplicity. -/
def total (s : List Ω) (f : Ω → Nat) := (s.map f).sum

private theorem linear_bound (s : List Ω) (Y : Ω → Nat) (D A j : Nat) :
    (j+1)*A^j*(D*total s Y) ≤
    D^(j+1)*total s (fun w => falling (Y w) (j+1)) +
    s.length * (j*A^(j+1) + (j+1)*A^j*(D*j)) := by
  induction s with
  | nil => simp [total]
  | cons w s ih =>
    have h := Nat.le_trans (tangent (D*(Y w-j)) A j)
      (Nat.add_le_add_right (by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_left (D^(j+1)) (power_le_falling (Y w) j)) (j*A^(j+1)))
    have h' := Nat.mul_le_mul_left ((j+1)*A^j)
      (Nat.mul_le_mul_left D (by omega : Y w ≤ (Y w-j) + j))
    rw [Nat.mul_add, Nat.mul_add] at h'
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.mul_add D, Nat.mul_add, Nat.mul_add (D^_), Nat.succ_mul s.length]
    omega

/-- A bound on a single moment implies a bound on the sample mean. -/
theorem mean_of_moment (s : List Ω) (Y : Ω → Nat) {D A j : Nat} (ha : A > 0)
    (hm : D^(j+1)*total s (fun w => falling (Y w) (j+1)) ≤ s.length*A^(j+1)) :
    D*total s Y ≤ s.length*(D*j+A) := by
  apply Nat.le_of_mul_le_mul_left (c := (j+1)*A^j) _ (Nat.mul_pos (by omega) (Nat.pow_pos ha))
  apply Nat.le_trans (linear_bound s Y D A j)
  apply Nat.le_trans (Nat.add_le_add_right hm _)
  rw [Nat.pow_succ]
  apply Nat.le_of_eq
  grind

private theorem sum_bound (s : List Ω) (f g : Ω → Nat)
    (h : ∀ w ∈ s, f w ≤ g w) : total s f ≤ total s g := by
  induction s with
  | nil => simp [total]
  | cons w s ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h w (by simp)) (ih fun u hu => h u (by simp [hu]))

private theorem interchange (s : List Ω) (t : List α) (f : Ω → α → Nat) :
    total s (fun w => total t (f w)) = total t (fun a => total s (fun w => f w a)) := by
  have add (g h : Ω → Nat) : total s (fun w => g w + h w) = total s g + total s h := by
    induction s with
    | nil => simp [total]
    | cons w s ih =>
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      omega
  induction t with
  | nil =>
    clear add
    suffices total s (fun _ => 0) = 0 by simpa [total] using this
    induction s with
    | nil => rfl
    | cons w s ih => simpa [total] using ih
  | cons a t ih =>
    change total s (fun w => f w a + total t (f w)) =
      total s (fun w => f w a) + total t (fun b => total s (fun w => f w b))
    rw [add, ih]

/-- The maximum may depend on the observation. The hypotheses bound only
individual candidate moments, with a separate payment for their number. -/
theorem adaptive_mean (s : List Ω) (t : List α) (X : Ω → α → Nat) (Y : Ω → Nat)
    {D A j M : Nat} (ha : A > 0)
    (selected : ∀ w ∈ s, falling (Y w) (j+1) ≤ total t (fun b => falling (X w b) (j+1)))
    (moment : ∀ b ∈ t, D^(j+1)*total s (fun w => falling (X w b) (j+1)) ≤ M)
    (cost : t.length*M ≤ s.length*A^(j+1)) :
    D*total s Y ≤ s.length*(D*j+A) := by
  apply mean_of_moment s Y ha
  apply Nat.le_trans (Nat.mul_le_mul_left _ (sum_bound s _ _ selected))
  rw [interchange s t (fun w b => falling (X w b) (j+1))]
  apply Nat.le_trans _ cost
  clear cost selected
  induction t with
  | nil => simp [total]
  | cons b t ih =>
    have hb := moment b (by simp)
    have ht := ih fun c hc => moment c (by simp [hc])
    rw [List.length_cons, Nat.succ_mul]
    simp only [total, List.map_cons, List.sum_cons] at hb ht ⊢
    rw [Nat.mul_add]
    omega

private theorem summand {f : α → Nat} {b : α} {t : List α} (hb : b ∈ t) :
    f b ≤ total t f := by
  induction t with
  | nil => simp at hb
  | cons c t ih =>
    change f b ≤ f c + total t f
    rcases List.mem_cons.mp hb with h|h
    · subst c; omega
    · have := ih h
      omega

/-- Counting the ordered tuples on the other side of the incidence relation.
Each column is one tuple of distinct edges in a fixed matching, so its
endpoints are distinct. Only their joint inclusion count is needed. -/
theorem fixed_moment {β : Type} (s : List Ω) (t : List β) (X : Ω → Nat)
    (survives : Ω → β → Nat) {D M j : Nat}
    (hits : ∀ w ∈ s, falling (X w) j = total t (survives w))
    (column : ∀ b ∈ t, D * total s (fun w => survives w b) ≤ M) :
    D * total s (fun w => falling (X w) j) ≤ t.length * M := by
  apply Nat.le_trans (Nat.mul_le_mul_left D (sum_bound s _ _ (fun w hw => Nat.le_of_eq (hits w hw))))
  rw [interchange s t survives]
  clear hits
  induction t with
  | nil => simp [total]
  | cons b t ih =>
    have hb := column b (by simp)
    have ht := ih fun c hc => column c (by simp [hc])
    rw [List.length_cons, Nat.succ_mul]
    simp only [total, List.map_cons, List.sum_cons] at hb ht ⊢
    rw [Nat.mul_add]
    omega

/-- Sampling without replacement only reduces the probability that a prescribed
ordered collection of distinct endpoints survives. -/
theorem fraction_bound (n k r : Nat) (hk : k ≤ n) :
    n^r * falling k r ≤ k^r * falling n r := by
  induction r with
  | zero => simp [falling]
  | succ r ih =>
    have step : n*(k-r) ≤ k*(n-r) := by
      by_cases hr : r ≤ k
      · have h₁ := Nat.mul_le_mul_right r hk
        rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm n k]
        omega
      · simp [Nat.sub_eq_zero_of_le (by omega : k ≤ r)]
    rw [Nat.pow_succ, Nat.pow_succ, falling, falling, Nat.mul_mul_mul_comm (n^r),
      Nat.mul_mul_mul_comm (k^r)]
    exact Nat.mul_le_mul ih step

/-- The mean bound used for k+3 retained coordinates. The caller supplies an
enumeration of ordered tuples in each matching, and the exact sampling law
for their distinct endpoints. The selected map may vary at each sample. -/
theorem matching_mean {β : Type} (s : List Ω) (t : List α) (X : Ω → α → Nat)
    (Y : Ω → Nat) (tuples : α → List β) (hit : α → Ω → β → Nat)
    {n k T j : Nat} (hk : k ≤ n) (hpos : 0 < 6*T*k^2) (hj : 0 < j)
    (hr : 0 < falling n (2*(j+1)))
    (sel : ∀ w ∈ s, Y w ≤ 1 ∨ ∃ b ∈ t, Y w = X w b)
    (count : ∀ b ∈ t, (tuples b).length ≤ T^(j+1))
    (row : ∀ b ∈ t, ∀ w ∈ s, falling (X w b) (j+1) = total (tuples b) (hit b w))
    (law : ∀ b ∈ t, ∀ p ∈ tuples b,
      falling n (2*(j+1))*total s (fun w => hit b w p) ≤ s.length*falling k (2*(j+1)))
    (maps : t.length*5^(j+1) ≤ 6^(j+1)) :
    5*n^2*total s Y ≤ s.length*(5*n^2*j+6*T*k^2) := by
  apply adaptive_mean s t X Y (M := 5^(j+1)*T^(j+1)*(s.length*(k^2)^(j+1))) hpos
  · intro w hw
    rcases sel w hw with h|⟨b,hb,h⟩
    · rw [falling, Nat.sub_eq_zero_of_le (by omega : Y w ≤ j), Nat.mul_zero]
      exact Nat.zero_le _
    · rw [h]
      exact summand (f := fun a => falling (X w a) (j+1)) hb
  · intro b hb
    have hm := fixed_moment s (tuples b) (fun w => X w b) (hit b) (row b hb) (law b hb)
    have h := Nat.mul_le_mul_left (n^(2*(j+1))) (Nat.le_trans hm
      (Nat.mul_le_mul_right _ (count b hb)))
    have h' := Nat.mul_le_mul_left (T^(j+1)*s.length) (fraction_bound n k (2*(j+1)) hk)
    rw [Nat.mul_pow, Nat.mul_assoc, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.le_trans _ (Nat.le_trans h (Nat.le_trans _ (Nat.le_trans h' _)))
    all_goals apply Nat.le_of_eq; ac_rfl
  · rw [Nat.mul_pow, Nat.mul_pow]
    apply Nat.le_trans _ (Nat.le_trans
      (Nat.mul_le_mul_right (T^(j+1)*(s.length*(k^2)^(j+1))) maps) _)
    all_goals apply Nat.le_of_eq; ac_rfl

#print axioms matching_mean

/-- With at most n⁴ candidates at n = 2³⁰ the 512th moment pays a factor 6/5. -/
theorem production_cost : (2^30 : Nat)^4*5^512 ≤ 6^512 := by decide +kernel

#print axioms adaptive_mean
#print axioms production_cost

end ProximityGap.SurvivingPairs
