/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev

/-!
# Lane 10 (swarm 2026-12-16): the function-field analogue of the Gauss-period wall,
  and two bookkeeping no-gos for family/moment routes

This file is a **function-field / bookkeeping** result. It is *not* the production statement
(square-root cancellation for `μ_n ⊂ 𝔽_p^×`, `n = 2^30`), and it does not move it. It records
three exact facts used in the lane-10 report
(`docs/kb/swarm-2026-12-16/reports/lane-10.md`):

1. **Trace reduction (`sum_trace_eq_sum_base`).** For a finite extension `L/K` and a set `G ⊆ K`,
   the `L`-Gauss period of `G` with the trace character `ψ ∘ Tr_{L/K}` equals the `K`-Gauss
   period of `G` at the frequency `Tr_{L/K}(b)`. So in `𝔽_q[t]/(P) ≅ 𝔽_{q^d}` the Gauss period of
   a subgroup `μ_N` lives in the smallest field `𝔽_{q^e} ⊇ μ_N` (`e = ord_N q`), not in `𝔽_{q^d}`.

2. **Subfield unit groups have zero cancellation (`exists_subfield_period_eq_card`).** If
   `[L:K] ≥ 2` there is `b ≠ 0` in `L` with `∑_{x ∈ K^×} ψ(Tr(b x)) = |K| − 1 = |K^×|`.
   So, over a non-prime finite field (the function-field analogue `(𝔽_q[t]/P)^×`), *no* bound
   `max_{b≠0} |η_b(G)| ≤ C √|G|` can hold uniformly over multiplicative subgroups `G`: the
   statement must exclude subgroups that are unit groups of subfields (the finite-field shadow
   of the Kingsbury-Neuschotz ring obstruction, arXiv:2504.00363). Over the prime field `𝔽_p`
   there are no proper subfields, so this is an obstruction for the *analogue*, not for the
   production statement.

3. **Fixed-`q` function fields are far from prize shape (`two_pow_le_of_dvd_pow_sub_one`).**
   If `q` is odd and `2^k ∣ q^e − 1` (i.e. `μ_{2^k} ⊆ 𝔽_{q^e}`), then `2^k ≤ (q² − 1)·e`. Hence
   the smallest field containing `μ_N`, `N = 2^k`, has `Q = q^e ≥ q^{N/(q²−1)}`, so the density
   exponent `β = log Q / log N ≥ N log q / ((q²−1) log N) → ∞` for fixed `q`. The homological
   stability regime of arXiv:2606.26440 (fixed `q`, degree → ∞) therefore never meets the prize
   regime `β ∈ [5.3, 8.5]` at `N = 2^30`; prize-shaped function-field instances need
   `q² ≳ N / log N`, i.e. the large-`q` (Deligne) regime, where the conductor obstruction of the
   lane report applies.

4. **Fixed-depth moments certify nothing at prize shape (`fixedDepth_moment_compatible_trivial`).**
   For any depth `r` and family size `F ≥ n^r`, the diagonal-size moment input
   `∑_b x_b^{2r} ≤ F · n^r` is satisfied by a family with `max_b x_b = n` (no cancellation at all).
   At prize shape the frequency family has `F = p − 1 ≥ n^5`, so every *fixed*-depth `r ≤ 5`
   moment estimate (e.g. the `r = 2,3,4` moments of arXiv:2612.16798, Claim E(ii)) is compatible
   with the trivial bound; a moment route must reach depth `r ≳ log p` with Wick constants,
   which is the repo's DC-energy wall.

All statements are unconditional and axiom-clean.
-/

set_option autoImplicit false

open Finset

namespace ArkLib.ProximityGap.S16L10

section TraceReduction

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Trace reduction.** The `L`-period of a subset `G ⊆ K` with the trace character equals the
`K`-period at the traced frequency. -/
theorem sum_trace_eq_sum_base (ψ : AddChar K ℂ) (G : Finset K) (b : L) :
    (∑ x ∈ G, ψ (Algebra.trace K L (b * algebraMap K L x)))
      = ∑ x ∈ G, ψ (x * Algebra.trace K L b) := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1
  have h : b * algebraMap K L x = x • b := by rw [Algebra.smul_def, mul_comm]
  rw [h, LinearMap.map_smul, smul_eq_mul]

/-- There is a nonzero element of trace zero once `[L:K] ≥ 2`. -/
theorem exists_ne_zero_trace_eq_zero [FiniteDimensional K L] (h : 2 ≤ Module.finrank K L) :
    ∃ b : L, b ≠ 0 ∧ Algebra.trace K L b = 0 := by
  have hlt : Module.finrank K K < Module.finrank K L := by
    rw [Module.finrank_self]; omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Algebra.trace K L) hlt
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨b, hb0, hb⟩

/-- **Subfield unit groups have zero cancellation.** If `[L:K] ≥ 2`, some nonzero frequency
`b ∈ L` makes the Gauss period of the multiplicative subgroup `K^× ⊆ L^×` equal to its
cardinality `|K| − 1`. -/
theorem exists_subfield_period_eq_card [FiniteDimensional K L] [Fintype K] [DecidableEq K]
    (ψ : AddChar K ℂ) (h : 2 ≤ Module.finrank K L) :
    ∃ b : L, b ≠ 0 ∧
      (∑ x ∈ (univ.filter (fun x : K => x ≠ 0)),
          ψ (Algebra.trace K L (b * algebraMap K L x)))
        = ((Fintype.card K - 1 : ℕ) : ℂ) := by
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_trace_eq_zero h
  refine ⟨b, hb0, ?_⟩
  rw [sum_trace_eq_sum_base, hb]
  simp only [mul_zero, AddChar.map_zero_eq_one, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have : (univ.filter (fun x : K => x ≠ 0)) = univ.erase 0 := by
    ext x; simp
  rw [this, card_erase_of_mem (mem_univ _), card_univ]

/-- Consequently no uniform Salem constant exists for subgroups of a non-prime finite field:
if `‖η_b‖ ≤ C √|G|` held for `G = K^×` at every nonzero `b`, then `C ≥ √|K^×|`. -/
theorem salem_constant_ge_of_subfield [FiniteDimensional K L] [Fintype K] [DecidableEq K]
    (ψ : AddChar K ℂ) (h : 2 ≤ Module.finrank K L) (C : ℝ)
    (hC : ∀ b : L, b ≠ 0 →
      ‖∑ x ∈ (univ.filter (fun x : K => x ≠ 0)), ψ (Algebra.trace K L (b * algebraMap K L x))‖
        ≤ C * Real.sqrt ((Fintype.card K - 1 : ℕ) : ℝ)) :
    Real.sqrt ((Fintype.card K - 1 : ℕ) : ℝ) ≤ C := by
  obtain ⟨b, hb0, hsum⟩ := exists_subfield_period_eq_card (L := L) ψ h
  have h1 := hC b hb0
  rw [hsum, Complex.norm_natCast] at h1
  set m : ℝ := ((Fintype.card K - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm
  rcases (Real.sqrt_nonneg m).eq_or_lt with h0 | hpos
  · rw [← h0]
    have : (0 : ℝ) ≤ C * Real.sqrt m := le_trans (Nat.cast_nonneg _) h1
    rw [← h0, mul_zero] at this
    -- `m = 0`: the statement `0 ≤ C` still needs an argument; use `h1` with `m = 0`.
    have hm0 : m = 0 := by nlinarith
    -- `Fintype.card K ≥ 2`, so `m ≥ 1`, contradiction.
    have hK : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have : (1 : ℝ) ≤ m := by
      simp only [m]; exact_mod_cast (by omega : 1 ≤ Fintype.card K - 1)
    linarith
  · have : Real.sqrt m * Real.sqrt m ≤ C * Real.sqrt m := by rw [hs]; exact h1
    exact le_of_mul_le_mul_right this hpos

end TraceReduction

section TwoAdicOrder

/-- **Fixed-`q` function fields are thin.** If `q` is odd and `2^k ∣ q^e − 1` then
`2^k ≤ (q² − 1) · e`. (Lifting-the-exponent at `p = 2`.) -/
theorem two_pow_le_of_dvd_pow_sub_one {q e k : ℕ} (hq : ¬ 2 ∣ q) (hq1 : 1 < q) (he : 0 < e)
    (hdvd : 2 ^ k ∣ q ^ e - 1) : 2 ^ k ≤ (q ^ 2 - 1) * e := by
  -- pass to the even exponent `2e`
  have hdvd2 : 2 ^ k ∣ q ^ (2 * e) - 1 := by
    have : q ^ e - 1 ∣ q ^ (2 * e) - 1 := by
      have h2 : q ^ (2 * e) - 1 = (q ^ e + 1) * (q ^ e - 1) := by
        rw [show q ^ (2 * e) = (q ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
        rw [← Nat.sq_sub_sq, one_pow]
      rw [h2]; exact Dvd.intro_left _ rfl
    exact dvd_trans hdvd this
  have hxy : 2 ∣ q - 1 := by
    rcases Nat.even_or_odd q with h | h
    · exact absurd (even_iff_two_dvd.mp h) hq
    · exact (Nat.Odd.sub_odd h odd_one).two_dvd
  have hLTE := Nat.two_pow_sub_pow (x := q) (y := 1) hxy hq (n := 2 * e) (even_two_mul e)
  simp only [one_pow] at hLTE
  have hk : (k : ℕ∞) ≤ emultiplicity 2 (q ^ (2 * e) - 1) :=
    (pow_dvd_iff_le_emultiplicity).mp hdvd2
  have hprime : Prime (2 : ℕ) := Nat.prime_two.prime
  have hprod : emultiplicity 2 ((q + 1) * (q - 1) * (2 * e))
      = emultiplicity 2 (q + 1) + emultiplicity 2 (q - 1) + emultiplicity 2 (2 * e) := by
    rw [emultiplicity_mul hprime, emultiplicity_mul hprime]
  have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ emultiplicity 2 ((q + 1) * (q - 1) * (2 * e)) := by
    rw [hprod, ← hLTE]
    push_cast
    exact add_le_add hk le_rfl
  have hdvd3 : 2 ^ (k + 1) ∣ (q + 1) * (q - 1) * (2 * e) :=
    (pow_dvd_iff_le_emultiplicity).mpr hk1
  have hfac : (q + 1) * (q - 1) * (2 * e) = 2 * ((q ^ 2 - 1) * e) := by
    have : (q + 1) * (q - 1) = q ^ 2 - 1 := by
      rw [← Nat.sq_sub_sq, one_pow]
    rw [this]; ring
  rw [hfac, pow_succ, mul_comm (2 ^ k) 2] at hdvd3
  have hdvd4 : 2 ^ k ∣ (q ^ 2 - 1) * e := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd3
  have hpos : 0 < (q ^ 2 - 1) * e := by
    apply Nat.mul_pos _ he
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  exact Nat.le_of_dvd hpos hdvd4

end TwoAdicOrder

section FixedDepth

/-- **Fixed-depth moment inputs are compatible with zero cancellation.** For any depth `r ≥ 1`
and family size `F` with `n^r ≤ F`, the family `x = (n, 0, …, 0)` satisfies the diagonal-size
moment bound `∑_b x_b^{2r} ≤ F · n^r` and has maximum `n`. -/
theorem fixedDepth_moment_compatible_trivial (n : ℝ) (hn : 0 ≤ n) (r F : ℕ) (hr : 0 < r)
    (hF0 : 0 < F) (hF : n ^ r ≤ (F : ℝ)) :
    ∃ x : Fin F → ℝ, (∀ b, 0 ≤ x b) ∧ (∑ b, x b ^ (2 * r)) ≤ (F : ℝ) * n ^ r ∧
      ∃ b0, x b0 = n := by
  classical
  let b0 : Fin F := ⟨0, hF0⟩
  refine ⟨fun b => if b = b0 then n else 0, ?_, ?_, b0, by simp⟩
  · intro b; by_cases h : b = b0 <;> simp [h, hn]
  · have hsum : (∑ b : Fin F, (if b = b0 then n else 0) ^ (2 * r)) = n ^ (2 * r) := by
      rw [Finset.sum_eq_single b0]
      · simp
      · intro b _ hb
        simp only [hb, ite_false]
        exact zero_pow (by omega)
      · simp
    rw [hsum, two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right hF (pow_nonneg hn r)

end FixedDepth

#print axioms sum_trace_eq_sum_base
#print axioms exists_subfield_period_eq_card
#print axioms salem_constant_ge_of_subfield
#print axioms two_pow_le_of_dvd_pow_sub_one
#print axioms fixedDepth_moment_compatible_trivial

end ArkLib.ProximityGap.S16L10
