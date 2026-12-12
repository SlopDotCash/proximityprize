/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Extracting low-degree equations at high-multiplicity jet points

The vanishing order is measured in *all* the jet variables. Once the order
of a power of the equation exceeds the largest total degree of a monomial
in the p-box, all its Frobenius pieces vanish at the point separately.
-/

open MvPolynomial
open scoped Pointwise

namespace ProximityGap.FrobeniusJetCompression
noncomputable section
variable {σ K : Type*} [Field K] {p : ℕ}

def shift (x : σ → K) := bind₁ fun i => X i + C (x i)

def Outside (p : ℕ) (f : MvPolynomial σ K) : Prop :=
  ∀ m ∈ f.support, ∃ i, p ≤ m i

lemma Outside.mul_left {f : MvPolynomial σ K} (hf : Outside p f) (g : MvPolynomial σ K) :
    Outside p (g * f) := by
  classical
  intro m hm
  obtain ⟨a, _, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul g f hm)
  obtain ⟨i, hi⟩ := hf b hb
  exact ⟨i, hi.trans (by simp)⟩

lemma Outside.sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h : ∀ i ∈ s, Outside p (f i)) : Outside p (∑ i ∈ s, f i) := by
  classical
  intro m hm
  obtain ⟨i, hi, hmi⟩ := Finset.mem_biUnion.mp (support_sum hm)
  exact h i hi m hmi

lemma Outside.sub {f g : MvPolynomial σ K} (hf : Outside p f) (hg : Outside p g) :
    Outside p (f - g) := by
  intro m hm
  by_contra h
  have h1 := notMem_support_iff.mp (fun h' => h (hf m h'))
  have h2 := notMem_support_iff.mp (fun h' => h (hg m h'))
  exact mem_support_iff.mp hm (by simp [h1, h2])

lemma Outside.eq_zero {f : MvPolynomial σ K} (hf : Outside p f)
    (small : ∀ i, f.degreeOf i < p) : f = 0 := by
  ext m
  change f.coeff m = 0
  rw [← notMem_support_iff]
  intro hm
  obtain ⟨i, hi⟩ := hf m hm
  exact (small i).not_ge (hi.trans (monomial_le_degreeOf i hm))

lemma shift_inj_zero (x : σ → K) (f : MvPolynomial σ K) (h : shift x f = 0) : f = 0 := by
  have e := congrArg (shift (-x)) h
  simpa [shift, bind₁_bind₁] using e

lemma constant_shift (x : σ → K) (f : MvPolynomial σ K) :
    (shift x f).constantCoeff = eval x f := by
  rw [← eval_zero, ← aeval_eq_eval, shift, aeval_bind₁]
  simp [aeval_eq_eval]

lemma shift_deg (x : σ → K) (m : σ →₀ ℕ) (a : K) (i : σ) :
    (shift x (monomial m a)).degreeOf i ≤ m i := by
  classical
  rw [shift, bind₁_monomial]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le ..).trans ?_
  calc
    _ ≤ ∑ j ∈ m.support, (if i = j then m j else 0) := by
      apply Finset.sum_le_sum
      intro j _
      refine (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _
        (degreeOf_add_le ..)).trans ?_)
      by_cases hij : i = j <;> simp [degreeOf_X, hij]
    _ ≤ m i := by simp [Finset.sum_ite_eq]; split <;> omega

variable [ExpChar K p]

lemma Outside.pow {g : MvPolynomial σ K} (hg : g.constantCoeff = 0) :
    Outside p (g ^ p) := by
  classical
  rw [← map_frobenius_expand p]
  intro m hm
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp
    (support_expand_subset g (support_map_subset _ _ hm))
  have ha' : a ≠ 0 := by
    rintro rfl
    exact mem_support_iff.mp ha hg
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ha'
  simp only [Finsupp.zero_apply] at hi
  exact ⟨i, by simpa using Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hi)⟩

def pieces (p : ℕ) (s : Finset (σ →₀ ℕ)) (H : (σ →₀ ℕ) → MvPolynomial σ K) :=
  ∑ r ∈ s, monomial r 1 * (H r) ^ p

/-- Frobenius coefficient extraction from the p-box at any translated point. -/
theorem eval_pieces (x : σ → K) (s : Finset (σ →₀ ℕ))
    (H : (σ →₀ ℕ) → MvPolynomial σ K) (hs : ∀ r ∈ s, ∀ i, r i < p)
    (ho : Outside p (shift x (pieces p s H))) :
    ∀ r ∈ s, eval x (H r) = 0 := by
  classical
  let b := fun r => (eval x (H r)) ^ p
  let g := ∑ r ∈ s, (monomial r (b r) : MvPolynomial σ K)
  have diff : Outside p (shift x (pieces p s H) - shift x g) := by
    simp only [g, pieces, map_sum, ← Finset.sum_sub_distrib]
    apply Outside.sum
    intro r _
    have hr : monomial r (b r) = monomial r 1 * (C (eval x (H r)) : MvPolynomial σ K) ^ p := by
      rw [← map_pow, mul_comm, C_mul_monomial, mul_one]
    rw [hr, map_mul, map_mul, map_pow, map_pow, ← mul_sub, ← sub_pow_expChar]
    exact Outside.mul_left (Outside.pow (by simp [shift, ← constant_shift])) _
  have hg : Outside p (shift x g) := by
    simpa using ho.sub diff
  have hg0 : g = 0 := by
    apply shift_inj_zero x
    apply hg.eq_zero
    intro i
    simp only [g, map_sum]
    refine (degreeOf_sum_le ..).trans_lt ?_
    rw [Finset.sup_lt_iff (expChar_pos K p)]
    exact fun r hr => (shift_deg x r (b r) i).trans_lt (hs r hr i)
  intro r hr
  have z := congrArg (fun q : MvPolynomial σ K => q.coeff r) hg0
  simpa [g, coeff_monomial, hr, b, (expChar_pos K p).ne'] using z

/-- Multiplicity measured in translated coordinates. -/
def AtLeast [Fintype σ] (m : ℕ) (f : MvPolynomial σ K) : Prop :=
  ∀ e ∈ f.support, m ≤ ∑ i, e i

variable [Fintype σ]

lemma AtLeast.pow {m : ℕ} {f : MvPolynomial σ K} (hf : AtLeast m f) (a : ℕ) :
    AtLeast (a * m) (f ^ a) := by
  classical
  induction a with
  | zero => intro e _; simp
  | succ a ih =>
    rw [pow_succ]
    intro e he
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Nat.succ_mul]
    exact Nat.add_le_add (ih b hb) (hf c hc)

theorem extract (x : σ → K) (s : Finset (σ →₀ ℕ))
    (H : (σ →₀ ℕ) → MvPolynomial σ K) (hs : ∀ r ∈ s, ∀ i, r i < p)
    (Q : MvPolynomial σ K) (a m : ℕ) (he : Q ^ a = pieces p s H)
    (hq : AtLeast m (shift x Q)) (ha : Fintype.card σ * (p - 1) < a * m) :
    ∀ r ∈ s, eval x (H r) = 0 := by
  apply eval_pieces x s H hs
  rw [← he, map_pow]
  intro e he'
  by_contra! h
  have hsum : (∑ i, e i) ≤ Fintype.card σ * (p - 1) := by
    calc
      _ ≤ ∑ _i : σ, (p - 1) := Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (h i)
      _ = _ := by simp
  exact ha.not_ge ((hq.pow a e he').trans hsum)

/-- A single common equation on the entire multiplicity locus. The support
bound holds simultaneously for every nonnegative choice of jet weights. -/
theorem compress (roots : ∀ b : K, ∃ c : K, c ^ p = b)
    (Q : MvPolynomial σ K) (hQ : Q ≠ 0) (a m : ℕ)
    (ha : Fintype.card σ * (p - 1) < a * m) :
    ∃ H : MvPolynomial σ K, H ≠ 0 ∧
      (∀ e ∈ H.support, ∃ b ∈ (Q ^ a).support, ∀ i, p * e i ≤ b i) ∧
      ∀ x : σ → K, AtLeast m (shift x Q) → eval x H = 0 := by
  classical
  choose root hroot using roots
  let R : (σ →₀ ℕ) → σ →₀ ℕ := Finsupp.mapRange (· % p) (Nat.zero_mod p)
  let D : (σ →₀ ℕ) → σ →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div p)
  let S := (Q ^ a).support
  let T := S.image R
  let H := fun r => ∑ e ∈ S.filter (fun b => R b = r),
      monomial (D e) (root ((Q ^ a).coeff e))
  have hs : ∀ r ∈ T, ∀ i, r i < p := by
    intro r hr i
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hr
    exact Nat.mod_lt _ (expChar_pos K p)
  have he : Q ^ a = pieces p T H := by
    have hmap : ∀ b ∈ S, R b ∈ T := fun b hb => Finset.mem_image_of_mem R hb
    calc
      _ = ∑ b ∈ S, monomial b ((Q ^ a).coeff b) := (Q ^ a).as_sum
      _ = ∑ r ∈ T, ∑ b ∈ S.filter (fun b => R b = r),
          monomial b ((Q ^ a).coeff b) := (Finset.sum_fiberwise_of_maps_to hmap _).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [H, sum_pow_char, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        have hid : r + p • D b = b := by
          rw [← (Finset.mem_filter.mp hb).2]
          ext i
          simpa [R, D] using Nat.mod_add_div (b i) p
        rw [monomial_pow, monomial_mul_monomial, one_mul, hroot, hid]
  have hn : ∃ r ∈ T, H r ≠ 0 := by
    by_contra! h
    apply pow_ne_zero a hQ
    rw [he, pieces]
    apply Finset.sum_eq_zero
    exact fun r hr => by rw [h r hr, zero_pow (expChar_pos K p).ne', mul_zero]
  obtain ⟨r, hr, hne⟩ := hn
  refine ⟨H r, hne, ?_, fun x hx => extract x T H hs Q a m he hx ha r hr⟩
  intro e hee
  obtain ⟨b, hb, hbe⟩ := Finset.mem_biUnion.mp (support_sum hee)
  have h : e = D b := Finset.mem_singleton.mp (support_monomial_subset hbe)
  exact ⟨b, (Finset.mem_filter.mp hb).1, fun i => by
    rw [h, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _⟩

omit [ExpChar K p] in
/-- Coefficient descent permits the base field to be the imperfect field F(X). -/
theorem compress_over (E : Type*) [Field E] [Algebra K E] [ExpChar E p] [IsAlgClosed E]
    (Q : MvPolynomial σ K) (hQ : Q ≠ 0) (a m : ℕ)
    (ha : Fintype.card σ * (p - 1) < a * m) :
    ∃ H : MvPolynomial σ K, H ≠ 0 ∧
      (∀ e ∈ H.support, ∃ b ∈ (Q ^ a).support, ∀ i, p * e i ≤ b i) ∧
      ∀ x : σ → K, AtLeast m (shift x Q) → eval x H = 0 := by
  classical
  let j := algebraMap K E
  have hn : MvPolynomial.map j Q ≠ 0 := by
    intro hz
    exact hQ (MvPolynomial.map_injective j j.injective (hz.trans (map_zero _).symm))
  obtain ⟨F, hf, hb, hx⟩ := compress (fun c : E => IsAlgClosed.exists_pow_nat_eq c
    (expChar_pos E p)) _ hn a m ha
  obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hf)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K (mem_support_iff.mp hr)
  let H := ∑ e ∈ F.support, (monomial e (l (F.coeff e)) : MvPolynomial σ K)
  have hcoef : ∀ e, H.coeff e = if e ∈ F.support then l (F.coeff e) else 0 := by
    intro e
    simp [H, coeff_monomial]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro h
    have hc := hcoef r
    simp [h, hr] at hc
    exact hl hc.symm
  · intro e he
    have hem : e ∈ F.support := by
      by_contra h
      exact mem_support_iff.mp he (by simp [hcoef, h])
    obtain ⟨b, hbe, hle⟩ := hb e hem
    rw [← map_pow] at hbe
    exact ⟨b, support_map_subset _ _ hbe, hle⟩
  · intro x h
    have hz : eval (fun i => j (x i)) F = 0 := by
      apply hx
      have eh : shift (fun i => j (x i)) (MvPolynomial.map j Q) =
          MvPolynomial.map j (shift x Q) := by simp [shift, map_bind₁]
      rw [eh]
      exact fun e he => h e (support_map_subset _ _ he)
    have eq : eval x H = l (eval (fun i => j (x i)) F) := by
      conv_rhs => rw [F.as_sum]
      simp only [H, map_sum, eval_monomial]
      apply Finset.sum_congr rfl
      intro e _
      let c := e.prod fun i n => x i ^ n
      have he : (e.prod fun i n => j (x i) ^ n) = j c := by
        simp only [c, Finsupp.prod, map_prod, map_pow]
      rw [he, mul_comm (F.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [eq, hz, map_zero]

omit [ExpChar K p] in
/-- All nonnegative linear support inequalities can be used at once. -/
theorem support_bound (w : σ → ℕ) (Q H : MvPolynomial σ K) (a D : ℕ)
    (h : ∀ e ∈ H.support, ∃ b ∈ (Q ^ a).support, ∀ i, p * e i ≤ b i)
    (hQ : ∀ b ∈ Q.support, ∑ i, w i * b i ≤ D) :
    ∀ e ∈ H.support, p * (∑ i, w i * e i) ≤ a * D := by
  classical
  have hpow : ∀ n : ℕ, ∀ b ∈ (Q ^ n).support, ∑ i, w i * b i ≤ n * D := by
    intro n
    induction n with
    | zero =>
      intro b hb
      simp only [pow_zero, support_one, Finset.mem_singleton] at hb
      simp [hb]
    | succ n ih =>
      rw [pow_succ]
      intro b hb
      obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hb)
      simp only [Finsupp.add_apply, Nat.mul_add, Finset.sum_add_distrib, Nat.succ_mul]
      exact Nat.add_le_add (ih c hc) (hQ d hd)
  intro e he
  obtain ⟨b, hb, hle⟩ := h e he
  refine le_trans ?_ (hpow a b hb)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (hle i)

#print axioms support_bound
#print axioms compress_over
#print axioms compress
#print axioms eval_pieces
#print axioms extract
end
end ProximityGap.FrobeniusJetCompression
