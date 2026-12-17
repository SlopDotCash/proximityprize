/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# S16 lane 13: the pullback law for minimal syzygy degrees, and field-uniform middle-band occupants

Swarm 2026-12-16, lane 13 (curves / Gröbner specialization / multiplicity).

For a triple `(f, g, h)` of polynomials over a field, a *syzygy of product degree at most `D`*
is a nonzero `(u, v, w)` with `u f + v g + w h = 0` in which every nonzero cofactor satisfies
`deg cofactor + deg generator ≤ D` (the PRODUCT-degree convention of SYZ44/45/47/59).

**What is proved (unconditional, every field, every characteristic).**

* `hasSyz_expand_iff`: for `m > 0`, the pulled-back triple
  `(f(X^m), g(X^m), h(X^m))` has a syzygy of product degree `≤ D` iff `(f, g, h)` has one of
  product degree `≤ D / m`.  The proof splits a cofactor into its `m` residue-class sections
  `u = ∑_{r<m} X^r · u_r(X^m)` and uses that `1, X, …, X^{m-1}` is a basis of `K[X]` over
  `K[X^m]`.
* `minSyz_expand`: hence the least syzygy degree `δ₁` scales exactly, `δ₁(pullback) = m · δ₁`.
  With the degree-sum law `δ₁ + δ₂ = a + b + c` (SYZ65) the generator gap scales too:
  `gap(pullback) = m · gap`.
* `expand_dvd_X_pow_sub_one`, `isCoprime_expand`: pulling back keeps "pairwise coprime divisors
  of `X^N - 1`", turning divisors of `X^N - 1` into divisors of `X^{mN} - 1` (roots in `μ_{mN}`).
* `hasSyz_of_dimension_count`: three polynomials of degree `d` always have a syzygy of product
  degree `D` once `D + 1 < 3 (D - d + 1)`.
* `middle_band_occupied_of_independent_cubics`: if three cubics have no constant syzygy (are
  linearly independent), then their pullbacks under `X ↦ X^4` have degrees `(12, 12, 12)` and
  least syzygy degree exactly `16`.  Since `12 < 16 ≤ (12+12+12)/2 - 2`, this is an occupant of
  `SYZ59.middleBand 12 12 12 16`, with generator gap `20 - 16 = 4` and imbalance `ι = 2`.

* `middle_band_occupant_193`: unconditionally, over `𝔽₁₉₃ ⊇ μ₆₄`, the pullbacks of the cubics
  with root sets `{1, 64, 43}`, `{50, 112, 27}`, `{184, 3, 192}` (consecutive powers of the
  element `64` of order `16`) divide `X^64 - 1`, have degree `12`, and have least syzygy degree
  exactly `16`.

**Consequence for the F1 face.**  The parity-corrected near-balance target (`gap ≤ 2` for even
total degree, `gap ∈ {1, 3}` for odd) fails at the region level in every characteristic, not only
through the floor-attained coset family (`_SW1_F1_UniformSylvesterRefuted.lean`) and the
small-field `𝔽₄₁` occupant (SYZ71/72): any triple with gap `1` on `μ_{N}` pulls back to a triple
with gap `m` on `μ_{mN}`.  In the language of arXiv 2611.39419 (Kudo–Yokoyama), the specialization
of the generic triple to roots of `X^n - 1` does not preserve the Hilbert function, so their
criterion is not met; the probe `scripts/probes/s16_l13_syz_census.c` records the exact
exceptional counts.

**What is NOT proved.**  Nothing here says that such a triple is the witness-support triple of an
over-budget MCA stack ("realizable" in the SYZ sense), and nothing here bears on any production
threshold.  The hypothesis of `middle_band_occupied_of_independent_cubics` (three linearly
independent cubics) is discharged here for one explicit triple over the single field `𝔽₁₉₃`
(`middle_band_occupant_193`); for other fields it is an elementary finite check, recorded
numerically at primes up to `2^31` by `scripts/probes/s16_l13_pullback_check.py`.

All results are axiom-clean (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

open Polynomial

namespace ProximityGap.S16L13PullbackSyzygy

variable {K : Type*} [Field K]

/-- A nonzero syzygy of `(f, g, h)` of product degree at most `D`. -/
def HasSyz (f g h : K[X]) (D : ℕ) : Prop :=
  ∃ u v w : K[X], (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u * f + v * g + w * h = 0 ∧
    (u ≠ 0 → u.natDegree + f.natDegree ≤ D) ∧
    (v ≠ 0 → v.natDegree + g.natDegree ≤ D) ∧
    (w ≠ 0 → w.natDegree + h.natDegree ≤ D)

/-- The `r`-th residue-class section of `u` modulo `m`: its `i`-th coefficient is the
`(i m + r)`-th coefficient of `u`. -/
noncomputable def sec (m r : ℕ) (u : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (u.natDegree + 1), monomial i (u.coeff (i * m + r))

theorem coeff_sec {m : ℕ} (hm : 0 < m) (r : ℕ) (u : K[X]) (i : ℕ) :
    (sec m r u).coeff i = u.coeff (i * m + r) := by
  have h : (sec m r u).coeff i = ∑ j ∈ Finset.range (u.natDegree + 1),
      if j = i then u.coeff (j * m + r) else 0 := by
    simp only [sec, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [h, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Finset.mem_range] at hi
    symm
    apply coeff_eq_zero_of_natDegree_lt
    have : i ≤ i * m := Nat.le_mul_of_pos_right i hm
    omega

/-- Coefficient extraction: `1, X, …, X^{m-1}` is a basis of `K[X]` over `K[X^m]`. -/
theorem coeff_sum_shift {m : ℕ} (hm : 0 < m) (a : ℕ → K[X]) (i r : ℕ) (hr : r < m) :
    (∑ s ∈ Finset.range m, X ^ s * expand K m (a s)).coeff (i * m + r) = (a r).coeff i := by
  rw [finsetSum_coeff, Finset.sum_eq_single r]
  · rw [coeff_X_pow_mul', if_pos (Nat.le_add_left r (i * m)), Nat.add_sub_cancel,
      coeff_expand hm, if_pos (Dvd.intro_left i rfl), Nat.mul_div_cancel i hm]
  · intro s hs hsr
    rw [Finset.mem_range] at hs
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_expand hm, if_neg]
      rintro ⟨c, hc⟩
      apply hsr
      have h1 : i * m + r = s + m * c := by omega
      have h2 : (i * m + r) % m = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      have h3 : (s + m * c) % m = s := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
      rw [h1, h3] at h2
      exact h2
    · rfl
  · intro hr'
    exact absurd (Finset.mem_range.mpr hr) hr'

/-- Every polynomial is the sum of its shifted, expanded residue-class sections. -/
theorem sum_sec {m : ℕ} (hm : 0 < m) (u : K[X]) :
    ∑ r ∈ Finset.range m, X ^ r * expand K m (sec m r u) = u := by
  ext N
  have hN : N = (N / m) * m + N % m := (Nat.div_add_mod' N m).symm
  rw [hN, coeff_sum_shift hm (fun r => sec m r u) (N / m) (N % m) (Nat.mod_lt N hm), coeff_sec hm]

/-- If all sections vanish then so does the polynomial. -/
theorem eq_zero_of_sec_eq_zero {m : ℕ} (hm : 0 < m) (u : K[X])
    (h : ∀ r, r < m → sec m r u = 0) : u = 0 := by
  rw [← sum_sec hm u]
  apply Finset.sum_eq_zero
  intro r hr
  rw [h r (Finset.mem_range.mp hr), map_zero, mul_zero]

/-- Degree of a nonzero section. -/
theorem natDegree_sec_mul_le {m : ℕ} (hm : 0 < m) (r : ℕ) (u : K[X]) (h : sec m r u ≠ 0) :
    (sec m r u).natDegree * m ≤ u.natDegree := by
  have hlc : (sec m r u).coeff (sec m r u).natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h
  rw [coeff_sec hm] at hlc
  have := le_natDegree_of_ne_zero hlc
  omega

/-- The sections of a pulled-back syzygy are syzygies. -/
theorem sec_syzygy {m : ℕ} (hm : 0 < m) (f g h u v w : K[X])
    (hs : u * expand K m f + v * expand K m g + w * expand K m h = 0) (r : ℕ) (hr : r < m) :
    sec m r u * f + sec m r v * g + sec m r w * h = 0 := by
  have key : ∑ s ∈ Finset.range m,
      X ^ s * expand K m (sec m s u * f + sec m s v * g + sec m s w * h) = 0 := by
    have hu := sum_sec hm u
    have hv := sum_sec hm v
    have hw := sum_sec hm w
    calc ∑ s ∈ Finset.range m,
          X ^ s * expand K m (sec m s u * f + sec m s v * g + sec m s w * h)
        = (∑ s ∈ Finset.range m, X ^ s * expand K m (sec m s u)) * expand K m f
          + (∑ s ∈ Finset.range m, X ^ s * expand K m (sec m s v)) * expand K m g
          + (∑ s ∈ Finset.range m, X ^ s * expand K m (sec m s w)) * expand K m h := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro s _
            simp only [map_add, map_mul]
            ring
      _ = 0 := by rw [hu, hv, hw, hs]
  ext i
  have := coeff_sum_shift hm
    (fun s => sec m s u * f + sec m s v * g + sec m s w * h) i r hr
  rw [key] at this
  simpa using this.symm

/-- **Pullback law.**  For `m > 0`, the triple `(f(X^m), g(X^m), h(X^m))` has a syzygy of
product degree `≤ D` iff `(f, g, h)` has one of product degree `≤ D / m`. -/
theorem hasSyz_expand_iff {m : ℕ} (hm : 0 < m) (f g h : K[X]) (D : ℕ) :
    HasSyz (expand K m f) (expand K m g) (expand K m h) D ↔ HasSyz f g h (D / m) := by
  constructor
  · rintro ⟨u, v, w, hne, hs, hu, hv, hw⟩
    -- some residue class carries a nonzero section triple
    have hex : ∃ r, r < m ∧ (sec m r u ≠ 0 ∨ sec m r v ≠ 0 ∨ sec m r w ≠ 0) := by
      by_contra hcon
      simp only [not_exists, not_and, not_or, not_not] at hcon
      have h0u : u = 0 := eq_zero_of_sec_eq_zero hm u (fun r hr => (hcon r hr).1)
      have h0v : v = 0 := eq_zero_of_sec_eq_zero hm v (fun r hr => (hcon r hr).2.1)
      have h0w : w = 0 := eq_zero_of_sec_eq_zero hm w (fun r hr => (hcon r hr).2.2)
      rcases hne with h1 | h1 | h1
      · exact h1 h0u
      · exact h1 h0v
      · exact h1 h0w
    obtain ⟨r, hr, hne'⟩ := hex
    have bound : ∀ (c p : K[X]), (c ≠ 0 → c.natDegree + (expand K m p).natDegree ≤ D) →
        sec m r c ≠ 0 → (sec m r c).natDegree + p.natDegree ≤ D / m := by
      intro c p hc hsec
      have hc0 : c ≠ 0 := by
        rintro rfl
        apply hsec
        ext i
        rw [coeff_sec hm]; simp
      have h1 := hc hc0
      rw [natDegree_expand] at h1
      have h2 := natDegree_sec_mul_le hm r c hsec
      rw [Nat.le_div_iff_mul_le hm, Nat.add_mul]
      omega
    exact ⟨sec m r u, sec m r v, sec m r w, hne', sec_syzygy hm f g h u v w hs r hr,
      bound u f hu, bound v g hv, bound w h hw⟩
  · rintro ⟨u, v, w, hne, hs, hu, hv, hw⟩
    have hz : ∀ c : K[X], expand K m c ≠ 0 ↔ c ≠ 0 := fun c => by
      rw [Ne, expand_eq_zero hm]
    have bound : ∀ (c p : K[X]), (c ≠ 0 → c.natDegree + p.natDegree ≤ D / m) →
        expand K m c ≠ 0 → (expand K m c).natDegree + (expand K m p).natDegree ≤ D := by
      intro c p hc hne0
      have h1 := hc ((hz c).mp hne0)
      rw [natDegree_expand, natDegree_expand, ← Nat.add_mul]
      exact (Nat.le_div_iff_mul_le hm).mp h1
    refine ⟨expand K m u, expand K m v, expand K m w, ?_, ?_, bound u f hu, bound v g hv,
      bound w h hw⟩
    · rcases hne with h1 | h1 | h1
      · exact Or.inl ((hz u).mpr h1)
      · exact Or.inr (Or.inl ((hz v).mpr h1))
      · exact Or.inr (Or.inr ((hz w).mpr h1))
    · have := congrArg (expand K m) hs
      simpa only [map_add, map_mul, map_zero] using this

/-- **The least syzygy degree scales by `m` under pullback.** -/
theorem minSyz_expand {m : ℕ} (hm : 0 < m) (f g h : K[X]) (δ : ℕ)
    (hδ : HasSyz f g h δ) (hmin : ∀ D, D < δ → ¬ HasSyz f g h D) :
    HasSyz (expand K m f) (expand K m g) (expand K m h) (m * δ) ∧
      ∀ D, D < m * δ → ¬ HasSyz (expand K m f) (expand K m g) (expand K m h) D := by
  refine ⟨?_, ?_⟩
  · rw [hasSyz_expand_iff hm, Nat.mul_div_cancel_left δ hm]
    exact hδ
  · intro D hD
    rw [hasSyz_expand_iff hm]
    apply hmin
    rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm]
    exact hD

/-- Pullback sends divisors of `X^N - 1` to divisors of `X^{mN} - 1`. -/
theorem expand_dvd_X_pow_sub_one (m N : ℕ) (f : K[X]) (hf : f ∣ X ^ N - 1) :
    expand K m f ∣ X ^ (m * N) - 1 := by
  have := map_dvd (expand K m) hf
  simpa [map_sub, map_pow, expand_X, ← pow_mul] using this

/-- Pullback preserves coprimality. -/
theorem isCoprime_expand (m : ℕ) (f g : K[X]) (hfg : IsCoprime f g) :
    IsCoprime (expand K m f) (expand K m g) :=
  hfg.map (expand K m : K[X] →+* K[X])

/-- Monotonicity in the degree bound. -/
theorem HasSyz.mono {f g h : K[X]} {D D' : ℕ} (hs : HasSyz f g h D) (hD : D ≤ D') :
    HasSyz f g h D' := by
  obtain ⟨u, v, w, hne, hz, hu, hv, hw⟩ := hs
  exact ⟨u, v, w, hne, hz, fun h0 => (hu h0).trans hD, fun h0 => (hv h0).trans hD,
    fun h0 => (hw h0).trans hD⟩

private theorem mul_mem_degreeLT {e d D : ℕ} (hed : d + e ≤ D + 1) (u p : K[X])
    (hu : u ∈ degreeLT K e) (hp : p.natDegree = d) : u * p ∈ degreeLT K (D + 1) := by
  rw [mem_degreeLT] at hu ⊢
  by_cases hu0 : u = 0
  · rw [hu0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
  · have h1 : u.natDegree < e := (natDegree_lt_iff_degree_lt hu0).mpr hu
    have h2 : (u * p).natDegree ≤ u.natDegree + p.natDegree := natDegree_mul_le
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : (u * p).natDegree < D + 1)

/-- **Dimension count.**  Three polynomials of degree `d` have a nonzero syzygy of product degree
at most `D` as soon as the `3 (D - d + 1)` cofactor coefficients outnumber the `D + 1` equations. -/
theorem hasSyz_of_dimension_count (f g h : K[X]) (d D : ℕ)
    (hf : f.natDegree = d) (hg : g.natDegree = d) (hh : h.natDegree = d) (hdD : d ≤ D)
    (hcount : D + 1 < 3 * (D - d + 1)) : HasSyz f g h D := by
  classical
  set e := D - d + 1 with he
  have hed : d + e ≤ D + 1 := by omega
  have : FiniteDimensional K (degreeLT K e) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv K e).symm
  have : FiniteDimensional K (degreeLT K (D + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv K (D + 1)).symm
  have hfr : ∀ n : ℕ, Module.finrank K (degreeLT K n) = n := fun n => by
    rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_fin_fun]
  let ψ : (Fin 3 → degreeLT K e) →ₗ[K] K[X] :=
    (LinearMap.mulRight K f).comp ((degreeLT K e).subtype.comp (LinearMap.proj 0))
    + (LinearMap.mulRight K g).comp ((degreeLT K e).subtype.comp (LinearMap.proj 1))
    + (LinearMap.mulRight K h).comp ((degreeLT K e).subtype.comp (LinearMap.proj 2))
  have hψ : ∀ c, ψ c = (c 0 : K[X]) * f + (c 1 : K[X]) * g + (c 2 : K[X]) * h := fun c => rfl
  have hmem : ∀ c, ψ c ∈ degreeLT K (D + 1) := fun c => by
    rw [hψ]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (mul_mem_degreeLT hed _ f (c 0).2 hf) (mul_mem_degreeLT hed _ g (c 1).2 hg))
      (mul_mem_degreeLT hed _ h (c 2).2 hh)
  let φ : (Fin 3 → degreeLT K e) →ₗ[K] degreeLT K (D + 1) :=
    LinearMap.codRestrict (degreeLT K (D + 1)) ψ hmem
  have hker : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [hfr, Module.finrank_pi_fintype]
    simp only [hfr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hcount
  obtain ⟨c, hcker, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hzero : (c 0 : K[X]) * f + (c 1 : K[X]) * g + (c 2 : K[X]) * h = 0 := by
    have := congrArg Subtype.val (LinearMap.mem_ker.mp hcker)
    simpa [φ, hψ] using this
  have hne : (c 0 : K[X]) ≠ 0 ∨ (c 1 : K[X]) ≠ 0 ∨ (c 2 : K[X]) ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    apply hc0
    funext j
    fin_cases j
    · exact Subtype.ext hcon.1
    · exact Subtype.ext hcon.2.1
    · exact Subtype.ext hcon.2.2
  have bound : ∀ (j : Fin 3) (p : K[X]), p.natDegree = d → (c j : K[X]) ≠ 0 →
      (c j : K[X]).natDegree + p.natDegree ≤ D := by
    intro j p hp hj
    have h1 : (c j : K[X]).natDegree < e :=
      (natDegree_lt_iff_degree_lt hj).mpr (mem_degreeLT.mp (c j).2)
    omega
  exact ⟨c 0, c 1, c 2, hne, hzero, bound 0 f hf, bound 1 g hg, bound 2 h hh⟩

/-- **A field-uniform middle-band occupant.**  If three cubics have no constant syzygy (they are
linearly independent), then their pullbacks under `X ↦ X^4` have degrees `(12, 12, 12)` and least
syzygy product degree exactly `16`, so `δ₁ = 16`, `δ₂ = 20`, generator gap `4`, imbalance `2`.
The last conjunct is `SYZ59.middleBand 12 12 12 16` unfolded. -/
theorem middle_band_occupied_of_independent_cubics (f g h : K[X])
    (hf : f.natDegree = 3) (hg : g.natDegree = 3) (hh : h.natDegree = 3)
    (hind : ¬ HasSyz f g h 3) :
    (expand K 4 f).natDegree = 12 ∧ (expand K 4 g).natDegree = 12 ∧
      (expand K 4 h).natDegree = 12 ∧
      HasSyz (expand K 4 f) (expand K 4 g) (expand K 4 h) 16 ∧
      (∀ D, D < 16 → ¬ HasSyz (expand K 4 f) (expand K 4 g) (expand K 4 h) D) ∧
      (max 12 (max 12 12) < 16 ∧ 16 ≤ (12 + 12 + 12) / 2 - 2) := by
  have h4 : HasSyz f g h 4 :=
    hasSyz_of_dimension_count f g h 3 4 hf hg hh (by norm_num) (by norm_num)
  have hmin : ∀ D, D < 4 → ¬ HasSyz f g h D := fun D hD hs => hind (hs.mono (by omega))
  have key := minSyz_expand (m := 4) (by norm_num) f g h 4 h4 hmin
  refine ⟨by rw [natDegree_expand, hf], by rw [natDegree_expand, hg],
    by rw [natDegree_expand, hh], key.1, key.2, by norm_num, by norm_num⟩

/-- **General form.**  A triple of degree-`d` polynomials whose least syzygy degree is `δ` pulls
back under `X ↦ X^m` to a triple of degree-`m d` polynomials whose least syzygy degree is `m δ`;
with the degree-sum law the generator gap `3 d - 2 δ` is multiplied by `m`. -/
theorem pullback_gap_scaling {m : ℕ} (hm : 0 < m) (f g h : K[X]) (d δ : ℕ)
    (hf : f.natDegree = d) (hg : g.natDegree = d) (hh : h.natDegree = d)
    (hδ : HasSyz f g h δ) (hmin : ∀ D, D < δ → ¬ HasSyz f g h D) :
    (expand K m f).natDegree = m * d ∧ (expand K m g).natDegree = m * d ∧
      (expand K m h).natDegree = m * d ∧
      HasSyz (expand K m f) (expand K m g) (expand K m h) (m * δ) ∧
      (∀ D, D < m * δ → ¬ HasSyz (expand K m f) (expand K m g) (expand K m h) D) ∧
      3 * (m * d) - 2 * (m * δ) = m * (3 * d - 2 * δ) := by
  have key := minSyz_expand hm f g h δ hδ hmin
  refine ⟨by rw [natDegree_expand, hf, Nat.mul_comm], by rw [natDegree_expand, hg, Nat.mul_comm],
    by rw [natDegree_expand, hh, Nat.mul_comm], key.1, key.2, ?_⟩
  rw [Nat.mul_sub, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 3 m, Nat.mul_comm 2 m,
    Nat.mul_assoc, Nat.mul_assoc]

/-! ## An explicit occupant over `𝔽₁₉₃` (which contains `μ₆₄`) -/

/-- The monic cubic with roots `r₁, r₂, r₃`. -/
noncomputable def cubic (r₁ r₂ r₃ : K) : K[X] := (X - C r₁) * (X - C r₂) * (X - C r₃)

theorem natDegree_cubic (r₁ r₂ r₃ : K) : (cubic r₁ r₂ r₃).natDegree = 3 := by
  unfold cubic
  rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
    natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C,
    natDegree_X_sub_C]

theorem eval_cubic (t r₁ r₂ r₃ : K) :
    eval t (cubic r₁ r₂ r₃) = (t - r₁) * (t - r₂) * (t - r₃) := by
  simp [cubic]

/-- A cubic with three distinct roots in `μ_N` divides `X^N - 1`. -/
theorem cubic_dvd_X_pow_sub_one (N : ℕ) (r₁ r₂ r₃ : K) (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃)
    (h₂₃ : r₂ ≠ r₃) (e₁ : r₁ ^ N = 1) (e₂ : r₂ ^ N = 1) (e₃ : r₃ ^ N = 1) :
    cubic r₁ r₂ r₃ ∣ X ^ N - 1 := by
  have d : ∀ r : K, r ^ N = 1 → X - C r ∣ (X ^ N - 1 : K[X]) := fun r hr =>
    dvd_iff_isRoot.mpr (by simp [hr])
  have c₁₂ : IsCoprime (X - C r₁) (X - C r₂) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h₁₂).isUnit
  have c₁₃ : IsCoprime (X - C r₁) (X - C r₃) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h₁₃).isUnit
  have c₂₃ : IsCoprime (X - C r₂) (X - C r₃) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h₂₃).isUnit
  exact (IsCoprime.mul_left c₁₃ c₂₃).mul_dvd (c₁₂.mul_dvd (d r₁ e₁) (d r₂ e₂)) (d r₃ e₃)

/-- **Evaluation criterion for linear independence of three cubics.**  If `f, g, h` vanish at
`t₁, t₂, t₃` respectively and the cyclic determinant below is nonzero, there is no constant
syzygy. -/
theorem not_hasSyz_three_of_eval (f g h : K[X])
    (hf : f.natDegree = 3) (hg : g.natDegree = 3) (hh : h.natDegree = 3) (t₁ t₂ t₃ : K)
    (hf1 : eval t₁ f = 0) (hg2 : eval t₂ g = 0) (hh3 : eval t₃ h = 0)
    (hΔ : eval t₃ f * eval t₁ g * eval t₂ h + eval t₂ f * eval t₁ h * eval t₃ g ≠ 0)
    (hG3 : eval t₃ g ≠ 0) (hH2 : eval t₂ h ≠ 0) : ¬ HasSyz f g h 3 := by
  rintro ⟨u, v, w, hne, hs, hu, hv, hw⟩
  have const : ∀ (c p : K[X]), p.natDegree = 3 → (c ≠ 0 → c.natDegree + p.natDegree ≤ 3) →
      ∀ t, eval t c = c.coeff 0 := by
    intro c p hp hc t
    by_cases hc0 : c = 0
    · rw [hc0]; simp
    · have h0 : c.natDegree = 0 := by have := hc hc0; omega
      conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
      simp
  have eu := const u f hf hu
  have ev := const v g hg hv
  have ew := const w h hh hw
  have E : ∀ t, u.coeff 0 * eval t f + v.coeff 0 * eval t g + w.coeff 0 * eval t h = 0 := by
    intro t
    have := congrArg (eval t) hs
    simpa only [eval_add, eval_mul, eval_zero, eu t, ev t, ew t] using this
  have E1 := E t₁
  have E2 := E t₂
  have E3 := E t₃
  rw [hf1, mul_zero, zero_add] at E1
  rw [hg2, mul_zero, add_zero] at E2
  rw [hh3, mul_zero, add_zero] at E3
  have ha : u.coeff 0 = 0 := by
    have : u.coeff 0 *
        (eval t₃ f * eval t₁ g * eval t₂ h + eval t₂ f * eval t₁ h * eval t₃ g) = 0 := by
      linear_combination (eval t₁ g * eval t₂ h) * E3 + (eval t₁ h * eval t₃ g) * E2
        - (eval t₃ g * eval t₂ h) * E1
    exact (mul_eq_zero.mp this).resolve_right hΔ
  have hb : v.coeff 0 = 0 := by
    rw [ha, zero_mul, zero_add] at E3
    exact (mul_eq_zero.mp E3).resolve_right hG3
  have hc : w.coeff 0 = 0 := by
    rw [ha, zero_mul, zero_add] at E2
    exact (mul_eq_zero.mp E2).resolve_right hH2
  have zero_of : ∀ (c p : K[X]), p.natDegree = 3 → (c ≠ 0 → c.natDegree + p.natDegree ≤ 3) →
      c.coeff 0 = 0 → c = 0 := by
    intro c p hp hc' h0
    by_contra hc0
    have hd : c.natDegree = 0 := by have := hc' hc0; omega
    apply hc0
    rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]
  rcases hne with h1 | h1 | h1
  · exact h1 (zero_of u f hf hu ha)
  · exact h1 (zero_of v g hg hv hb)
  · exact h1 (zero_of w h hh hw hc)

private instance fact193 : Fact (Nat.Prime 193) := ⟨by norm_num⟩

/-- Three cubics over `𝔽₁₉₃` whose roots are the powers `64^0, …, 64^8` of the element `64` of
order `16`: `{1, 64, 43}`, `{50, 112, 27}`, `{184, 3, 192}`. -/
noncomputable def f193 : (ZMod 193)[X] := cubic (K := ZMod 193) 1 64 43
/-- See `f193`. -/
noncomputable def g193 : (ZMod 193)[X] := cubic (K := ZMod 193) 50 112 27
/-- See `f193`. -/
noncomputable def h193 : (ZMod 193)[X] := cubic (K := ZMod 193) 184 3 192

theorem not_hasSyz_three_193 : ¬ HasSyz f193 g193 h193 3 := by
  refine not_hasSyz_three_of_eval f193 g193 h193 (natDegree_cubic _ _ _) (natDegree_cubic _ _ _)
    (natDegree_cubic _ _ _) 1 50 184 ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [f193, g193, h193, eval_cubic]
  all_goals decide

/-- **Unconditional middle-band occupant over `𝔽₁₉₃`.**  The pullbacks under `X ↦ X^4` of
`f193, g193, h193` divide `X^64 - 1` (all `36` roots are distinct elements of `μ₆₄ ⊂ 𝔽₁₉₃`),
have degree `12` each, and their least syzygy product degree is exactly `16`: an occupant of
`SYZ59.middleBand 12 12 12 16` with generator gap `4`.  This is a statement about one triple of
subsets of `μ₆₄` over one small field; it is not an MCA stack and not a production statement. -/
theorem middle_band_occupant_193 :
    expand (ZMod 193) 4 f193 ∣ X ^ 64 - 1 ∧ expand (ZMod 193) 4 g193 ∣ X ^ 64 - 1 ∧
      expand (ZMod 193) 4 h193 ∣ X ^ 64 - 1 ∧
      (expand (ZMod 193) 4 f193).natDegree = 12 ∧ (expand (ZMod 193) 4 g193).natDegree = 12 ∧
      (expand (ZMod 193) 4 h193).natDegree = 12 ∧
      HasSyz (expand (ZMod 193) 4 f193) (expand (ZMod 193) 4 g193) (expand (ZMod 193) 4 h193) 16 ∧
      (∀ D, D < 16 → ¬ HasSyz (expand (ZMod 193) 4 f193) (expand (ZMod 193) 4 g193)
        (expand (ZMod 193) 4 h193) D) := by
  have key := middle_band_occupied_of_independent_cubics f193 g193 h193 (natDegree_cubic _ _ _)
    (natDegree_cubic _ _ _) (natDegree_cubic _ _ _) not_hasSyz_three_193
  have dv : ∀ r₁ r₂ r₃ : ZMod 193, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ → r₁ ^ 16 = 1 → r₂ ^ 16 = 1 →
      r₃ ^ 16 = 1 → expand (ZMod 193) 4 (cubic r₁ r₂ r₃) ∣ X ^ 64 - 1 := by
    intro r₁ r₂ r₃ h₁₂ h₁₃ h₂₃ e₁ e₂ e₃
    exact expand_dvd_X_pow_sub_one 4 16 _ (cubic_dvd_X_pow_sub_one 16 r₁ r₂ r₃ h₁₂ h₁₃ h₂₃ e₁ e₂ e₃)
  refine ⟨dv 1 64 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    dv 50 112 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    dv 184 3 192 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    key.1, key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2.1⟩

end ProximityGap.S16L13PullbackSyzygy

#print axioms ProximityGap.S16L13PullbackSyzygy.hasSyz_expand_iff
#print axioms ProximityGap.S16L13PullbackSyzygy.minSyz_expand
#print axioms ProximityGap.S16L13PullbackSyzygy.hasSyz_of_dimension_count
#print axioms ProximityGap.S16L13PullbackSyzygy.middle_band_occupied_of_independent_cubics
#print axioms ProximityGap.S16L13PullbackSyzygy.pullback_gap_scaling
#print axioms ProximityGap.S16L13PullbackSyzygy.expand_dvd_X_pow_sub_one
#print axioms ProximityGap.S16L13PullbackSyzygy.not_hasSyz_three_193
#print axioms ProximityGap.S16L13PullbackSyzygy.middle_band_occupant_193
