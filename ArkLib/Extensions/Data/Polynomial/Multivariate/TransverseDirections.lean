/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from ECUsam's KoalaBear lower submission in proximity-prize/proximity-prize
at eaccad16921ea207491a723c30b3ab80a1d5a120, ProximityPrize/SubmissionLower/
Directions.lean and Transverse.lean.
This version handles any number of variables and gives a finite-field bound.
The symbolic orders section adapts ECUsam's HigherDetect.lean and Singular.lean at
6436eca2343b0ef947e2c96f313ab9cfc086a8d7. Both files are identical to their versions at
eaccad16921ea207491a723c30b3ab80a1d5a120.
-/

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Ring

/-!
# Simultaneous transverse directions over the base field

For each of finitely many prime ideals suppose a pair of gradients has a nonzero
minor modulo that ideal. One pair of base-field directions then works for them all
provided that the candidate set has more than `n² - 1` elements per ideal.

The directions are powers of a single parameter. Each determinant is a polynomial
in that parameter with distinct exponents `j + n*k` and degree at most `n² - 1`.
We count forbidden values in each quotient domain and take a union bound.

For a prime ideal whose elements of bounded degree have a common factor, a single
direction transverse to that factor suffices to raise symbolic order below the
characteristic. At the characteristic itself, the divisibility criterion still holds.
-/

set_option autoImplicit false

namespace ArkLib.TransverseDirections

variable {n : ℕ}

section Encoding

open Polynomial

private theorem index_injective {j k r s : Fin n}
    (h : j.val + n * k.val = r.val + n * s.val) : j = r ∧ k = s := by
  have he : j = r := Fin.ext (by
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt r.isLt]
      using congrArg (fun x => x % n) h)
  subst r
  exact ⟨rfl, Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (Nat.add_left_cancel h))⟩

variable {F : Type*} [CommRing F]

private noncomputable def encode (c : Fin n → Fin n → F) : F[X] :=
  ∑ j : Fin n, ∑ k : Fin n, monomial (j.val + n * k.val) (c j k)

private theorem encode_coeff (c : Fin n → Fin n → F)
    (j k : Fin n) : (encode c).coeff (j.val + n * k.val) = c j k := by
  unfold encode
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [finsetSum_coeff, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · exact coeff_monomial_same _ _
    · intro l _ hl
      exact coeff_monomial_of_ne _ (fun e => hl (index_injective e).2.symm)
  · intro l _ hl
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun m _ => ?_
    exact coeff_monomial_of_ne _ (fun e => hl (index_injective e).1.symm)

private theorem encode_degree (c : Fin n → Fin n → F) :
    (encode c).natDegree ≤ n * n - 1 := by
  unfold encode
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply (natDegree_monomial_le _).trans
  have h := Nat.mul_le_mul_left n k.isLt
  rw [Nat.mul_succ] at h
  omega

/-- Expansion of the determinant of the two directional derivatives. -/
private theorem det_eq_sum {F : Type*} [CommRing F] (a b : Fin n → F) (x : F) :
    (∑ j : Fin n, x ^ j.val * a j) * (∑ k : Fin n, x ^ (n * k.val) * b k) -
      (∑ j : Fin n, x ^ j.val * b j) * (∑ k : Fin n, x ^ (n * k.val) * a k) =
    ∑ j : Fin n, ∑ k : Fin n,
      (a j * b k - a k * b j) * x ^ (j.val + n * k.val) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add]
  ring

/-- A common parameter in a prescribed finite set for a family of independent
pairs of forms. Their coordinates may lie in different integral domains. -/
theorem exists_directions_mem {K : Type*} [Field K] {ι : Type*}
    (L : ι → Type*) [∀ i, CommRing (L i)] [∀ i, IsDomain (L i)]
    [∀ i, Algebra K (L i)] (t : Finset ι) (s : Finset K)
    (size : t.card * (n * n - 1) < s.card) (a b : ∀ i, Fin n → L i)
    (h : ∀ i ∈ t, ∃ j k, a i j * b i k - a i k * b i j ≠ 0) :
    ∃ x ∈ s, ∀ i ∈ t,
      ∑ j : Fin n, ∑ k : Fin n, (a i j * b i k - a i k * b i j) *
        (algebraMap K (L i) x) ^ (j.val + n * k.val) ≠ 0 := by
  classical
  let c (i : ι) (j k : Fin n) := a i j * b i k - a i k * b i j
  let bad (i : ι) := s.filter fun x => IsRoot (encode (c i)) (algebraMap K (L i) x)
  have hb (i : ι) (hi : i ∈ t) : (bad i).card ≤ n * n - 1 := by
    obtain ⟨j, k, hneq⟩ := h i hi
    have hp : encode (c i) ≠ 0 := by
      intro he
      have hc := encode_coeff (c i) j k
      rw [he, coeff_zero] at hc
      exact hneq hc.symm
    calc
      _ ≤ (encode (c i)).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (algebraMap K (L i)) ?_
          (algebraMap K (L i)).injective.injOn
        intro x hx
        exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (Finset.mem_filter.mp hx).2)
      _ ≤ _ := (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (encode_degree _))
  have hlt : (t.biUnion bad).card < s.card := by
    refine lt_of_le_of_lt (Finset.card_biUnion_le.trans (Finset.sum_le_sum hb)) ?_
    simpa only [Finset.sum_const, smul_eq_mul] using size
  obtain ⟨x, hx, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, hx, fun i hi he => hgood (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)⟩
  apply Finset.mem_filter.mpr
  refine ⟨hx, ?_⟩
  change (encode (c i)).eval (algebraMap K (L i) x) = 0
  simpa only [encode, eval_finsetSum, eval_monomial, c] using he

end Encoding

open MvPolynomial

variable {K : Type*} [Field K]

/-- The two elimination pivots give a triangular Jacobian minor. -/
theorem minor_of_sep_pair (P : Ideal (MvPolynomial (Fin (n+1)) K)) [P.IsPrime]
    (i : Fin (n+1)) (f : MvPolynomial (Fin (n+1)) K) (j : Fin n) (g : MvPolynomial (Fin n) K)
    (hf : f ∈ P) (hdf : pderiv i f ∉ P) (hg : rename i.succAbove g ∈ P)
    (hdg : rename i.succAbove (pderiv j g) ∉ P) :
    ∃ F G : MvPolynomial (Fin (n+1)) K, F ∈ P ∧ G ∈ P ∧ ∃ a b : Fin (n+1),
      pderiv a F * pderiv b G - pderiv b F * pderiv a G ∉ P := by
  refine ⟨f, rename i.succAbove g, hf, hg, i, i.succAbove j, ?_⟩
  have hz : pderiv i (rename i.succAbove g) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (vars_rename i.succAbove g h)
    exact Fin.succAbove_ne i l hl
  have hi : Function.Injective i.succAbove := by apply Fin.succAbove_right_injective
  rw [hz, mul_zero, sub_zero, pderiv_rename hi]
  exact fun h => hdg (((inferInstance : P.IsPrime).mem_or_mem h).resolve_left hdf)

local notation "S" => MvPolynomial (Fin n) K

/-- A common parameter for transverse directions at all selected prime ideals.
The candidate set may be any sufficiently large finite subset of the base field. -/
theorem exists_transverse_mem {ι : Type*} (t : Finset ι) (s : Finset K)
    (size : t.card * (n * n - 1) < s.card)
    (P : ι → Ideal S) (hP : ∀ i ∈ t, (P i).IsPrime)
    (h : ∀ i ∈ t, ∃ F G : S, F ∈ P i ∧ G ∈ P i ∧ ∃ j l : Fin n,
      pderiv j F * pderiv l G - pderiv l F * pderiv j G ∉ P i) :
    ∃ x ∈ s, ∀ i ∈ t, ∃ f g : S, f ∈ P i ∧ g ∈ P i ∧
      (∑ j, x ^ j.val • pderiv j f) * (∑ j, x ^ (n * j.val) • pderiv j g) -
      (∑ j, x ^ j.val • pderiv j g) * (∑ j, x ^ (n * j.val) • pderiv j f) ∉ P i := by
  classical
  let Q : t → Ideal S := fun i => P i.val
  have hp (i : t) : (Q i).IsPrime := hP i i.property
  let L (i : t) := S ⧸ Q i
  let ev (i : t) : S →+* L i := Ideal.Quotient.mk (Q i)
  have hev (i : t) (c : K) (f : S) : ev i (c • f) = algebraMap K (L i) c * ev i f := by
    rw [Algebra.smul_def, map_mul]
    rfl
  choose f g hfg using fun i : t => h i i.property
  let u (i : t) (j : Fin n) := ev i (pderiv j (f i))
  let v (i : t) (j : Fin n) := ev i (pderiv j (g i))
  have minors (i : t) (_ : i ∈ Finset.univ) :
      ∃ j l, u i j * v i l - u i l * v i j ≠ 0 := by
    obtain ⟨j, l, hne⟩ := (hfg i).2.2
    refine ⟨j, l, ?_⟩
    unfold u v
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun he => hne (Ideal.Quotient.eq_zero_iff_mem.mp he)
  obtain ⟨x, hx, hgood⟩ := exists_directions_mem L Finset.univ s
    (by simpa only [Finset.card_univ, Fintype.card_coe] using size) u v minors
  refine ⟨x, hx, ?_⟩
  intro j hj
  let i : t := ⟨j, hj⟩
  refine ⟨f i, g i, (hfg i).1, (hfg i).2.1, fun hbad => hgood i (Finset.mem_univ i) ?_⟩
  rw [← det_eq_sum]
  have he := (Ideal.Quotient.eq_zero_iff_mem (I := Q i)).mpr hbad
  change ev i _ = 0 at he
  simp only [map_sub, map_mul, map_sum, hev, map_pow] at he
  exact he

/-- Over an infinite field, no numerical hypothesis is needed. -/
theorem exists_transverse [Infinite K] {ι : Type*} (t : Finset ι)
    (P : ι → Ideal S) (hP : ∀ i ∈ t, (P i).IsPrime)
    (h : ∀ i ∈ t, ∃ F G : S, F ∈ P i ∧ G ∈ P i ∧ ∃ j l : Fin n,
      pderiv j F * pderiv l G - pderiv l F * pderiv j G ∉ P i) :
    ∃ a b : Fin n → K, ∀ i ∈ t, ∃ f g : S, f ∈ P i ∧ g ∈ P i ∧
      (∑ j, a j • pderiv j f) * (∑ j, b j • pderiv j g) -
      (∑ j, a j • pderiv j g) * (∑ j, b j • pderiv j f) ∉ P i := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (t.card * (n * n - 1) + 1)
  obtain ⟨x, _, hx⟩ := exists_transverse_mem t s (by rw [hs]; exact Nat.lt_succ_self _) P hP h
  exact ⟨fun j => x ^ j.val, fun j => x ^ (n * j.val), hx⟩

noncomputable section SymbolicOrder

/-- Membership in a symbolic power, tested in the local ring at the prime. -/
def MemSymbolicPower (P : Ideal S) [P.IsPrime] (r : ℕ) (f : S) : Prop :=
  algebraMap S (Localization.AtPrime P) f ∈
    IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ r

/-- The derivative in a fixed direction over the coefficient field. -/
def directionalDerivative (a : Fin n → K) (f : S) : S :=
  ∑ i : Fin n, a i • pderiv i f

variable {P : Ideal (MvPolynomial (Fin n) K)} [P.IsPrime] {f : MvPolynomial (Fin n) K} {r : ℕ}

theorem memSymbolicPower_one : MemSymbolicPower P 1 f ↔ f ∈ P := by
  unfold MemSymbolicPower
  rw [pow_one]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P f

theorem memSymbolicPower_iff : MemSymbolicPower P r f ↔ ∃ s ∈ P.primeCompl, s * f ∈ P ^ r := by
  unfold MemSymbolicPower
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P),
      ← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl]

omit [P.IsPrime] in
private theorem pderiv_pow_mem (i : Fin n) (h : f ∈ P ^ (r + 1)) :
    pderiv i f ∈ P ^ r := by
  induction r generalizing f with
  | zero => simp [Ideal.one_eq_top]
  | succ r ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro x hx y hy
      rw [pderiv_mul]
      apply Ideal.add_mem
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih hx) hy
      · exact Ideal.mul_mem_right _ _ hx
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

/-- Differentiate after clearing a denominator. The new denominator is its square. -/
theorem pderiv_memSymbolicPower (i : Fin n) (h : MemSymbolicPower P (r + 1) f) :
    MemSymbolicPower P r (pderiv i f) := by
  obtain ⟨s, hs, hsf⟩ := memSymbolicPower_iff.mp h
  refine memSymbolicPower_iff.mpr ⟨s*s, P.primeCompl.mul_mem hs hs, ?_⟩
  have h1 := (P ^ r).mul_mem_left s (pderiv_pow_mem i hsf)
  have h2 := (P ^ r).mul_mem_left (pderiv i s)
    (Ideal.pow_le_pow_right (Nat.le_succ r) hsf)
  convert (P ^ r).sub_mem h1 h2 using 1
  rw [pderiv_mul]
  ring

variable {a : Fin n → K} {F g x : MvPolynomial (Fin n) K} {p : ℕ}

/-- Taking a directional derivative reduces symbolic order by at most one. -/
theorem directionalDerivative_mem (a : Fin n → K) (hx : MemSymbolicPower P (r+1) x) :
    MemSymbolicPower P r (directionalDerivative a x) := by
  unfold MemSymbolicPower directionalDerivative
  simp only [MvPolynomial.smul_eq_C_mul, map_sum, map_mul]
  refine Ideal.sum_mem _ fun i _ => ?_
  exact Ideal.mul_mem_left _ _ (pderiv_memSymbolicPower i hx)

private theorem singular_dir_pow_mul (a : Fin n → K) (F g : S) (r : ℕ) :
    directionalDerivative a (F ^ (r+1) * g) =
      F ^ r * (((r+1 : ℕ) : S) * directionalDerivative a F * g +
        F * directionalDerivative a g) := by
  simp only [directionalDerivative, MvPolynomial.smul_eq_C_mul, pderiv_mul, pderiv_pow,
    Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

variable [CharP K p]

private theorem singular_remove_dir
    (hF : F ∈ P) (hd : directionalDerivative a F ∉ P) (hp : r+1 < p)
    (h : ((r+1 : ℕ) : S) * directionalDerivative a F * g +
      F * directionalDerivative a g ∈ P) : g ∈ P := by
  have hne : ((r+1 : ℕ) : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun hdiv => (not_le_of_gt hp) (Nat.le_of_dvd (Nat.succ_pos _) hdiv)
  have hu : IsUnit ((r+1 : ℕ) : S) := by
    rw [← map_natCast (C : K →+* S)]
    exact (isUnit_iff_ne_zero.mpr hne).map C
  have hnot : ((r+1 : ℕ) : S) ∉ P :=
    fun hh => (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P hh hu)
  have hmul := P.sub_mem h (P.mul_mem_right (directionalDerivative a g) hF)
  rw [add_sub_cancel_right] at hmul
  exact ((inferInstance : P.IsPrime).mem_or_mem hmul).resolve_left
    fun hbad => hd (((inferInstance : P.IsPrime).mem_or_mem hbad).resolve_left hnot)

/-- A factor with nonvanishing transverse derivative accounts for exactly one
unit of symbolic order per copy, for exponents strictly below the characteristic. -/
theorem mem_of_pow_mul_memSymbolicPower
    (hF : F ∈ P) (hd : directionalDerivative a F ∉ P) (hp : r < p)
    (hx : MemSymbolicPower P (r+1) (F ^ r * g)) : g ∈ P := by
  induction r generalizing g with
  | zero =>
    rw [pow_zero, one_mul] at hx
    exact memSymbolicPower_one.mp hx
  | succ r ih =>
    have h := directionalDerivative_mem a hx
    rw [singular_dir_pow_mul] at h
    exact singular_remove_dir hF hd hp (ih (by omega) h)

/-- In the degree range where every polynomial in the prime has a common
factor, we obtain divisibility through order equal to the characteristic.
Cancellation at the final step uses only the preceding order. -/
theorem pow_dvd_of_memSymbolicPower {D : ℕ}
    (hF : F ∈ P) (hd : directionalDerivative a F ∉ P)
    (hall : ∀ y : S, y ∈ P → y.totalDegree ≤ D → F ∣ y)
    (hp : r ≤ p) (hdeg : x.totalDegree ≤ D) (hx : MemSymbolicPower P r x) : F ^ r ∣ x := by
  by_cases h0 : x = 0
  · rw [h0]; exact dvd_zero _
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev : MemSymbolicPower P r x := Ideal.pow_le_pow_right (Nat.le_succ r) hx
    obtain ⟨g, hg⟩ := ih (by omega) hprev
    have hdg : g.totalDegree ≤ D := by
      have hdvd : g ∣ x := ⟨F ^ r, hg.trans (mul_comm _ _)⟩
      exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd h0).trans hdeg
    rw [hg] at hx ⊢
    have hmem := mem_of_pow_mul_memSymbolicPower hF hd (p := p) (by omega : r < p) hx
    rw [pow_succ]
    exact mul_dvd_mul_left _ (hall g hmem hdg)

/-- In a bounded degree range with common factor `F`, divisibility by `F ^ r`
characterizes membership in the symbolic power through the characteristic. -/
theorem memSymbolicPower_iff_pow_dvd {D : ℕ}
    (hF : F ∈ P) (hd : directionalDerivative a F ∉ P)
    (hall : ∀ y : S, y ∈ P → y.totalDegree ≤ D → F ∣ y)
    (hp : r ≤ p) (hdeg : x.totalDegree ≤ D) : MemSymbolicPower P r x ↔ F ^ r ∣ x := by
  refine ⟨pow_dvd_of_memSymbolicPower hF hd hall hp hdeg, ?_⟩
  rintro ⟨g, rfl⟩
  refine memSymbolicPower_iff.mpr ⟨1, P.primeCompl.one_mem, ?_⟩
  rw [one_mul]
  exact (P ^ r).mul_mem_right g (Ideal.pow_mem_pow hF r)

/-- A single transverse direction suffices under the bounded-degree common
factor hypothesis. This proof uses no smoothness or residue-field lifting. -/
theorem memSymbolicPower_succ_of_dir {D j : ℕ}
    (hF : F ∈ P) (hd : directionalDerivative a F ∉ P)
    (hall : ∀ y : S, y ∈ P → y.totalDegree ≤ D → F ∣ y)
    (hp : j+1 < p) (hdeg : x.totalDegree ≤ D)
    (hx : MemSymbolicPower P (j+1) x)
    (hdir : MemSymbolicPower P (j+1) (directionalDerivative a x)) :
    MemSymbolicPower P (j+2) x := by
  obtain ⟨g, hg⟩ := pow_dvd_of_memSymbolicPower hF hd hall hp.le hdeg hx
  rw [hg, singular_dir_pow_mul] at hdir
  have hgmem : g ∈ P :=
    singular_remove_dir hF hd hp
      (mem_of_pow_mul_memSymbolicPower hF hd (p := p) (by omega : j < p) hdir)
  rw [hg]
  refine memSymbolicPower_iff.mpr ⟨1, P.primeCompl.one_mem, ?_⟩
  rw [one_mul, show j + 2 = j + 1 + 1 from rfl, pow_succ P]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hF (j+1)) hgmem

end SymbolicOrder

end ArkLib.TransverseDirections
