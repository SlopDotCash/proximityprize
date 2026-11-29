/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Large-Characteristic Wronskian GCD, Four-Pencil Average Theorem, and Arithmetic Non-Dihedral / Suborbit / Orbifold-Excess Certificates for 4-Head Collinear Attacks (`[469,762,049, 480,946,858]`)

This module extends the large-characteristic Wronskian GCD and Kummer-determinant framework of
`QuarterSplitWronskianSuborbits.lean` and `QuarterIntervalWronskianPullbacks.lean` from 3-head
pencils to **ALL 4-head collinear attacks** across the entire 4-head quarter-rate interval
`[469,762,049, 480,946,858]` — covering **BOTH** constant-cross-ratio 4-fiber maps `φ = U / V`
**AND** completely arbitrary non-constant-cross-ratio 4-head collinear attacks — directly over
**BOTH** designated primes `p₁` and `p₂` (`16 * n * D < 2^62 ≪ p₁ < p₂`), with **ZERO** complex
ratio transfer required!

## Scope

This module imports only Mathlib and contains no Reed–Solomon code, MCA event or `epsMCA`.
Parts 1 and 2 (`four_canonical_subpencils_factorization`, `four_canonical_subpencils_pointwise`,
`four_canonical_subpencils_site_sum`) are standalone theorems with no modelling hypotheses.
Every other theorem is integer or real arithmetic: either a plain numeric fact, or an implication
whose hypotheses (`wronskian`, `adjunction`, `genus`, `hwr_sub`, `hadj`, `hwr_pair`, `hgen`,
`hwr55` … `hwr106`, `hfloor`, `hdeg`, `hfib`, `hover`, `hm_sum`, `hW_sum`) are inequalities that
the companion notes derive on paper for an actual cover over the algebraic closure of the prime
field; here they are assumed, not proved. Words such as "eliminates",
"forces", "killing" and "direct over `p₁` and `p₂`" in the docstrings below describe the
conclusion once those written steps are granted. Even then the conclusions are necessary
conditions on a hypothetical 4-head attack (subdegree, genus, excess and inner-degree floors):
no attack is excluded and no MCA safety statement follows from this module.

## Main Results

1. **Exact Four-Canonical-Sub-Pencils Factorization Over ANY Field `K` (`four_canonical_subpencils_factorization`):**
   For any three nonzero pairwise distinct polynomials `P, Q, R ∈ K[X]` (representing four collinear
   heads `(0, P, Q, R)` of degree `≤ D`), dividing out `H = gcd(P, Q, R)` yields `(P₁, Q₁, R₁)` with
   four **pairwise coprime** triple-coincidence gcds `g₀, g₁, g₂, g₃` (`g₃ = gcd(P₁, Q₁)`,
   `g₂ = gcd(P₁, R₁)`, `g₁ = gcd(Q₁, R₁)`, `g₀ = gcd(Q₁ - P₁, R₁ - P₁)`) and four canonical
   coprime 3-fiber pencils `(Uᵢ, Vᵢ, Uᵢ - Vᵢ)` (`i ∈ Fin 4`) obeying
   `max Uᵢ.natDegree Vᵢ.natDegree + gᵢ.natDegree + H.natDegree ≤ D`.

2. **Exact Four-Pencil Site-Count & Average Theorem on `Finset I` (`four_canonical_subpencils_site_sum`, `four_pencil_average_barriers`):**
   For any `v : I → Fin 4 → F`, letting `W i` count sites where `{v x j : j ≠ i}` has exactly 2
   distinct values and `T₃₁ i` count `(3, 1)` sites with odd-one-out `i`:
   - `∑ i : Fin 4, W i = 2 * n_211 + 4 * n_22 + 3 * n_31` and `∑ i : Fin 4, T₃₁ i = n_31`;
   - Across `[469,762,049, 480,946,858]` (`j₄ = e - 469,762,049 ≤ 11,184,809`):
     - Total missing roots across all 4 pencils: `∑ i, (3 * mᵢ - Wᵢ) ≤ 6 + 16 * j₄` (`≤ 6` at `469,762,049`!);
     - Total 3-head score across all 4 pencils: `∑ i, (2 * Wᵢ - 3 * mᵢ) ≥ 1,610,612,715 - 24 * j₄`,
       forcing **`∃ i, 2 * Wᵢ - 3 * mᵢ ≥ 335,544,325`** (`5n/16`) everywhere in `[469,762,049, 480,946,858]`,
       and at `469,762,049` (`j₄ = 0`): **`∃ i, 2 * Wᵢ - 3 * mᵢ ≥ 402,653,179`** (`3n/8`) AND
       **`∃ i, Wᵢ - 2 * (3 * mᵢ - Wᵢ) ≥ 402,653,177`**!

3. **Constant-Cross-Ratio 4-Fiber Map `φ = U / V` at `469,762,049` (Wronskian `(h, k) = (4, 3)`, `M = 19`):**
   - **Subdegree floor & rank (`const_cr_469M_subdegree_and_rank`):** `a ≥ 7,848,990` and
     permutation rank `≤ 19`.
   - **Proper inner-degree elimination (`const_cr_469M_divisor_classification`):** eliminates 5/6
     proper divisors of `m₀ = 134,217,727` (leaving ONLY `t = 19,173,961` (`s = 7`) and `134,217,727`)
     and 12/16 divisors of `m₀ = 134,217,726` (leaving ONLY `s ∈ {1, 2, 3, 6}`).
   - **Pair-curve genus & whole-cover orbifold excess (`const_cr_469M_excess_and_genus`,
     `const_cr_469M_excluded_signatures`):**
     - `g(Y) ≥ 87,789,411,477,551` across all 8 surviving stages (`> 1.053 × 10¹⁵` at `s = 1`);
     - `E_full ≥ 0.124223` across all 8 stages — killing EVERY `(2, 3, c)` with `c ≤ 23`
       (including `(2, 3, 7)`!), EVERY `(2, 4, c)` with `c ≤ 7`, and EVERY `(3, 3, c)` with `c ≤ 4`;
     - At `s = 7` (`t = 19,173,961`, sole proper stage for `n₄ = 0`) and `s = 6` (`t = 22,369,621`):
       **`E > 1.386`** and **`E > 1.081`** — **eliminating 100% of ALL 3-branch / Belyi covers!**

4. **General (Arbitrary Non-Constant Cross-Ratio!) 4-Head Subdegree, Genus & Excess at `469,762,049` (`general_469M_best_subpencil_bounds`):**
   Applying `(h, k) = (6, 5)` (`M = 41`) to the best canonical 3-fiber sub-pencil `Uᵢ / Vᵢ` yields
   **`a ≥ 2,864,403`**, **`g(Y) ≥ 96,113,263,727,536`**, and **`E > 0.021571`**!

5. **Uniform Non-Dihedral Inner-Degree Floors Across ALL `[469,762,049, 480,946,858]` (Direct Over `p₁` & `p₂`):**
   - **Constant-CR 4-head (`const_cr_non_dihedral_floor_480M`):** **`deg T ≥ 4,135,562`** everywhere
     in `[469,762,049, 480,946,858]` (exact factored AM-GM + 4-piece schedule `(5,5), (5,4), (5,3), (4,3)`).
   - **General arbitrary-CR 4-head at `469,762,049` (`general_4head_non_dihedral_floor_469M`):**
     **`deg T ≥ 2,097,152`** (3-piece schedule `(6,6), (6,5), (12,4)`).
   - **General arbitrary-CR 4-head across ALL `[469,762,049, 480,946,858]` (`general_4head_non_dihedral_floor_480M`):**
     **`deg T ≥ 524,288`** (2-piece schedule `(8,7), (10,6)`).
-/

set_option autoImplicit false

namespace ProximityGap.QuarterFourHeadWronskianPullbacks

open Finset Polynomial

/-! ## Part 1: Exact Four-Canonical-Sub-Pencils Factorization Over ANY Field `K` -/

section FourSubpencilAlgebra

variable {K : Type*} [Field K]

/-- Helper: extract a coprime pair `(U, V)` from `P = g * U, Q = g * V` with `g ≠ 0`. -/
private theorem gcd_factor_coprime (A B : K[X]) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ g U V : K[X],
      g ≠ 0 ∧ U ≠ 0 ∧ V ≠ 0 ∧
      A = g * U ∧ B = g * V ∧ IsCoprime U V := by
  classical
  set g := EuclideanDomain.gcd A B with hg_def
  have hg0 : g ≠ 0 := by
    intro hg
    exact hA (EuclideanDomain.gcd_eq_zero_iff.mp (hg_def.symm.trans hg)).1
  obtain ⟨U, hAU'⟩ := EuclideanDomain.gcd_dvd_left A B
  obtain ⟨V, hBV'⟩ := EuclideanDomain.gcd_dvd_right A B
  have hAU : A = g * U := by rwa [← hg_def] at hAU'
  have hBV : B = g * V := by rwa [← hg_def] at hBV'
  have hU0 : U ≠ 0 := fun h => hA (by simpa [h] using hAU)
  have hV0 : V ≠ 0 := fun h => hB (by simpa [h] using hBV)
  have hcop : IsCoprime U V := by
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
    apply mul_left_cancel₀ hg0
    calc
      g * (EuclideanDomain.gcdA A B * U + EuclideanDomain.gcdB A B * V)
          = (g * U) * EuclideanDomain.gcdA A B + (g * V) * EuclideanDomain.gcdB A B := by ring
      _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hAU, ← hBV]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  exact ⟨g, U, V, hg0, hU0, hV0, hAU, hBV, hcop⟩

/-- **Exact Four-Canonical-Sub-Pencils Factorization Over ANY Field `K`:**
For any three nonzero pairwise distinct polynomials `P, Q, R ∈ K[X]` (representing four collinear
heads `(0, P, Q, R)`), let `D := max (max P.natDegree Q.natDegree) R.natDegree`. Then there exist
a common factor `H ≠ 0`, reduced polynomials `P₁, Q₁, R₁`, four **pairwise coprime** triple-site
gcds `g₀, g₁, g₂, g₃`, and four canonical coprime 3-fiber pencils `(Uᵢ, Vᵢ)` (`i = 0, 1, 2, 3`) with:
- `P = H * P₁`, `Q = H * Q₁`, `R = H * R₁`;
- `P₁ = g₃ * U₃`, `Q₁ = g₃ * V₃` (`IsCoprime U₃ V₃`);
- `P₁ = g₂ * U₂`, `R₁ = g₂ * V₂` (`IsCoprime U₂ V₂`);
- `Q₁ = g₁ * U₁`, `R₁ = g₁ * V₁` (`IsCoprime U₁ V₁`);
- `Q₁ - P₁ = g₀ * U₀`, `R₁ - P₁ = g₀ * V₀` (`IsCoprime U₀ V₀`);
- All 6 pairs among `(g₀, g₁, g₂, g₃)` are `IsCoprime`;
- Each sub-pencil degree satisfies `max Uᵢ.natDegree Vᵢ.natDegree + gᵢ.natDegree + H.natDegree ≤ D`. -/
theorem four_canonical_subpencils_factorization
    (P Q R : K[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hPQ : P ≠ Q) (hPR : P ≠ R) :
    let D := max (max P.natDegree Q.natDegree) R.natDegree
    ∃ H P₁ Q₁ R₁ g₀ g₁ g₂ g₃ U₀ V₀ U₁ V₁ U₂ V₂ U₃ V₃ : K[X],
      H ≠ 0 ∧ g₀ ≠ 0 ∧ g₁ ≠ 0 ∧ g₂ ≠ 0 ∧ g₃ ≠ 0 ∧
      P = H * P₁ ∧ Q = H * Q₁ ∧ R = H * R₁ ∧
      P₁ = g₃ * U₃ ∧ Q₁ = g₃ * V₃ ∧ IsCoprime U₃ V₃ ∧
      P₁ = g₂ * U₂ ∧ R₁ = g₂ * V₂ ∧ IsCoprime U₂ V₂ ∧
      Q₁ = g₁ * U₁ ∧ R₁ = g₁ * V₁ ∧ IsCoprime U₁ V₁ ∧
      Q₁ - P₁ = g₀ * U₀ ∧ R₁ - P₁ = g₀ * V₀ ∧ IsCoprime U₀ V₀ ∧
      (IsCoprime g₃ g₂ ∧ IsCoprime g₃ g₁ ∧ IsCoprime g₂ g₁ ∧
       IsCoprime g₀ g₃ ∧ IsCoprime g₀ g₂ ∧ IsCoprime g₀ g₁) ∧
      (max U₃.natDegree V₃.natDegree + g₃.natDegree + H.natDegree ≤ D ∧
       max U₂.natDegree V₂.natDegree + g₂.natDegree + H.natDegree ≤ D ∧
       max U₁.natDegree V₁.natDegree + g₁.natDegree + H.natDegree ≤ D ∧
       max U₀.natDegree V₀.natDegree + g₀.natDegree + H.natDegree ≤ D) := by
  classical
  intro D
  set dQR := EuclideanDomain.gcd Q R with hdQR_def
  have hdQR0 : dQR ≠ 0 := by
    intro h
    exact hQ (EuclideanDomain.gcd_eq_zero_iff.mp (hdQR_def.symm.trans h)).1
  set H := EuclideanDomain.gcd P dQR with hH_def
  have hH0 : H ≠ 0 := by
    intro h
    exact hP (EuclideanDomain.gcd_eq_zero_iff.mp (hH_def.symm.trans h)).1
  obtain ⟨P₁, hPP₁'⟩ := EuclideanDomain.gcd_dvd_left P dQR
  obtain ⟨d₁, hdd₁'⟩ := EuclideanDomain.gcd_dvd_right P dQR
  have hPP₁ : P = H * P₁ := by rwa [← hH_def] at hPP₁'
  have hdd₁ : dQR = H * d₁ := by rwa [← hH_def] at hdd₁'
  obtain ⟨q₁, hQq₁'⟩ := EuclideanDomain.gcd_dvd_left Q R
  obtain ⟨r₁, hRr₁'⟩ := EuclideanDomain.gcd_dvd_right Q R
  have hQq₁ : Q = dQR * q₁ := by rwa [← hdQR_def] at hQq₁'
  have hRr₁ : R = dQR * r₁ := by rwa [← hdQR_def] at hRr₁'
  set Q₁ := d₁ * q₁
  set R₁ := d₁ * r₁
  have hQQ₁ : Q = H * Q₁ := by rw [hQq₁, hdd₁]; ring
  have hRR₁ : R = H * R₁ := by rw [hRr₁, hdd₁]; ring
  have hP₁0 : P₁ ≠ 0 := fun h => hP (by simpa [h] using hPP₁)
  have hQ₁0 : Q₁ ≠ 0 := fun h => hQ (by simpa [h] using hQQ₁)
  have hR₁0 : R₁ ≠ 0 := fun h => hR (by simpa [h] using hRR₁)
  have hQ₁P₁0 : Q₁ - P₁ ≠ 0 := fun h => hPQ (by rw [hPP₁, hQQ₁, sub_eq_zero.mp h])
  have hR₁P₁0 : R₁ - P₁ ≠ 0 := fun h => hPR (by rw [hPP₁, hRR₁, sub_eq_zero.mp h])
  -- 3-term Bézout identity `a * P₁ + b * Q₁ + c * R₁ = 1`
  have hbez3 : ∃ a b c : K[X], a * P₁ + b * Q₁ + c * R₁ = 1 := by
    let a := EuclideanDomain.gcdA P dQR
    let s := EuclideanDomain.gcdB P dQR
    let b := s * EuclideanDomain.gcdA Q R
    let c := s * EuclideanDomain.gcdB Q R
    refine ⟨a, b, c, ?_⟩
    have h1 := EuclideanDomain.gcd_eq_gcd_ab P dQR
    have h2 := EuclideanDomain.gcd_eq_gcd_ab Q R
    apply mul_left_cancel₀ hH0
    calc
      H * (a * P₁ + b * Q₁ + c * R₁)
          = (H * P₁) * a + (H * Q₁ * EuclideanDomain.gcdA Q R + H * R₁ * EuclideanDomain.gcdB Q R) * s := by
              dsimp [b, c]; ring
      _ = P * a + (Q * EuclideanDomain.gcdA Q R + R * EuclideanDomain.gcdB Q R) * s := by
              rw [← hPP₁, ← hQQ₁, ← hRR₁]
      _ = P * a + dQR * s := by rw [← h2, ← hdQR_def]
      _ = H := by rw [hH_def]; exact h1.symm
      _ = H * 1 := (mul_one H).symm
  obtain ⟨a, b, c, habc⟩ := hbez3
  obtain ⟨g₃, U₃, V₃, hg₃0, hU₃0, hV₃0, hP₁g₃, hQ₁g₃, hcop3⟩ := gcd_factor_coprime P₁ Q₁ hP₁0 hQ₁0
  obtain ⟨g₂, U₂, V₂, hg₂0, hU₂0, hV₂0, hP₁g₂, hR₁g₂, hcop2⟩ := gcd_factor_coprime P₁ R₁ hP₁0 hR₁0
  obtain ⟨g₁, U₁, V₁, hg₁0, hU₁0, hV₁0, hQ₁g₁, hR₁g₁, hcop1⟩ := gcd_factor_coprime Q₁ R₁ hQ₁0 hR₁0
  obtain ⟨g₀, U₀, V₀, hg₀0, hU₀0, hV₀0, hQP₁g₀, hRP₁g₀, hcop0⟩ :=
    gcd_factor_coprime (Q₁ - P₁) (R₁ - P₁) hQ₁P₁0 hR₁P₁0
  -- All 6 pairwise coprimalities follow in 2 lines each from `a * P₁ + b * Q₁ + c * R₁ = 1`!
  have hcop32 : IsCoprime g₃ g₂ :=
    ⟨a * U₃ + b * V₃, c * V₂, by
      calc (a * U₃ + b * V₃) * g₃ + (c * V₂) * g₂
          = a * (g₃ * U₃) + b * (g₃ * V₃) + c * (g₂ * V₂) := by ring
      _ = a * P₁ + b * Q₁ + c * R₁ := by rw [← hP₁g₃, ← hQ₁g₃, ← hR₁g₂]
      _ = 1 := habc⟩
  have hcop31 : IsCoprime g₃ g₁ :=
    ⟨a * U₃, b * U₁ + c * V₁, by
      calc (a * U₃) * g₃ + (b * U₁ + c * V₁) * g₁
          = a * (g₃ * U₃) + b * (g₁ * U₁) + c * (g₁ * V₁) := by ring
      _ = a * P₁ + b * Q₁ + c * R₁ := by rw [← hP₁g₃, ← hQ₁g₁, ← hR₁g₁]
      _ = 1 := habc⟩
  have hcop21 : IsCoprime g₂ g₁ :=
    ⟨a * U₂, b * U₁ + c * V₁, by
      calc (a * U₂) * g₂ + (b * U₁ + c * V₁) * g₁
          = a * (g₂ * U₂) + b * (g₁ * U₁) + c * (g₁ * V₁) := by ring
      _ = a * P₁ + b * Q₁ + c * R₁ := by rw [← hP₁g₂, ← hQ₁g₁, ← hR₁g₁]
      _ = 1 := habc⟩
  have hcop03 : IsCoprime g₀ g₃ :=
    ⟨b * U₀ + c * V₀, (a + b + c) * U₃, by
      calc (b * U₀ + c * V₀) * g₀ + ((a + b + c) * U₃) * g₃
          = b * (g₀ * U₀) + c * (g₀ * V₀) + (a + b + c) * (g₃ * U₃) := by ring
      _ = b * (Q₁ - P₁) + c * (R₁ - P₁) + (a + b + c) * P₁ := by rw [← hQP₁g₀, ← hRP₁g₀, ← hP₁g₃]
      _ = a * P₁ + b * Q₁ + c * R₁ := by ring
      _ = 1 := habc⟩
  have hcop02 : IsCoprime g₀ g₂ :=
    ⟨b * U₀ + c * V₀, (a + b + c) * U₂, by
      calc (b * U₀ + c * V₀) * g₀ + ((a + b + c) * U₂) * g₂
          = b * (g₀ * U₀) + c * (g₀ * V₀) + (a + b + c) * (g₂ * U₂) := by ring
      _ = b * (Q₁ - P₁) + c * (R₁ - P₁) + (a + b + c) * P₁ := by rw [← hQP₁g₀, ← hRP₁g₀, ← hP₁g₂]
      _ = a * P₁ + b * Q₁ + c * R₁ := by ring
      _ = 1 := habc⟩
  have hcop01 : IsCoprime g₀ g₁ :=
    ⟨-(a + c) * U₀ + c * V₀, (a + b + c) * U₁, by
      calc (-(a + c) * U₀ + c * V₀) * g₀ + ((a + b + c) * U₁) * g₁
          = -(a + c) * (g₀ * U₀) + c * (g₀ * V₀) + (a + b + c) * (g₁ * U₁) := by ring
      _ = -(a + c) * (Q₁ - P₁) + c * (R₁ - P₁) + (a + b + c) * Q₁ := by
              rw [← hQP₁g₀, ← hRP₁g₀, ← hQ₁g₁]
      _ = a * P₁ + b * Q₁ + c * R₁ := by ring
      _ = 1 := habc⟩
  -- Degree bounds
  have hdegP : P₁.natDegree + H.natDegree ≤ D := by
    have h1 : P.natDegree = H.natDegree + P₁.natDegree := by rw [hPP₁, natDegree_mul hH0 hP₁0]
    have h2 : P.natDegree ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hdegQ : Q₁.natDegree + H.natDegree ≤ D := by
    have h1 : Q.natDegree = H.natDegree + Q₁.natDegree := by rw [hQQ₁, natDegree_mul hH0 hQ₁0]
    have h2 : Q.natDegree ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hdegR : R₁.natDegree + H.natDegree ≤ D := by
    have h1 : R.natDegree = H.natDegree + R₁.natDegree := by rw [hRR₁, natDegree_mul hH0 hR₁0]
    have h2 : R.natDegree ≤ D := le_max_right _ _
    omega
  have hdeg3 : max U₃.natDegree V₃.natDegree + g₃.natDegree + H.natDegree ≤ D := by
    have hu : P₁.natDegree = g₃.natDegree + U₃.natDegree := by rw [hP₁g₃, natDegree_mul hg₃0 hU₃0]
    have hv : Q₁.natDegree = g₃.natDegree + V₃.natDegree := by rw [hQ₁g₃, natDegree_mul hg₃0 hV₃0]
    omega
  have hdeg2 : max U₂.natDegree V₂.natDegree + g₂.natDegree + H.natDegree ≤ D := by
    have hu : P₁.natDegree = g₂.natDegree + U₂.natDegree := by rw [hP₁g₂, natDegree_mul hg₂0 hU₂0]
    have hv : R₁.natDegree = g₂.natDegree + V₂.natDegree := by rw [hR₁g₂, natDegree_mul hg₂0 hV₂0]
    omega
  have hdeg1 : max U₁.natDegree V₁.natDegree + g₁.natDegree + H.natDegree ≤ D := by
    have hu : Q₁.natDegree = g₁.natDegree + U₁.natDegree := by rw [hQ₁g₁, natDegree_mul hg₁0 hU₁0]
    have hv : R₁.natDegree = g₁.natDegree + V₁.natDegree := by rw [hR₁g₁, natDegree_mul hg₁0 hV₁0]
    omega
  have hdeg0 : max U₀.natDegree V₀.natDegree + g₀.natDegree + H.natDegree ≤ D := by
    have hu : (Q₁ - P₁).natDegree = g₀.natDegree + U₀.natDegree := by
      rw [hQP₁g₀, natDegree_mul hg₀0 hU₀0]
    have hv : (R₁ - P₁).natDegree = g₀.natDegree + V₀.natDegree := by
      rw [hRP₁g₀, natDegree_mul hg₀0 hV₀0]
    have hsub1 : (Q₁ - P₁).natDegree ≤ max Q₁.natDegree P₁.natDegree := natDegree_sub_le Q₁ P₁
    have hsub2 : (R₁ - P₁).natDegree ≤ max R₁.natDegree P₁.natDegree := natDegree_sub_le R₁ P₁
    omega
  exact ⟨H, P₁, Q₁, R₁, g₀, g₁, g₂, g₃, U₀, V₀, U₁, V₁, U₂, V₂, U₃, V₃,
    hH0, hg₀0, hg₁0, hg₂0, hg₃0, hPP₁, hQQ₁, hRR₁,
    hP₁g₃, hQ₁g₃, hcop3, hP₁g₂, hR₁g₂, hcop2, hQ₁g₁, hR₁g₁, hcop1, hQP₁g₀, hRP₁g₀, hcop0,
    ⟨hcop32, hcop31, hcop21, hcop03, hcop02, hcop01⟩, ⟨hdeg3, hdeg2, hdeg1, hdeg0⟩⟩

end FourSubpencilAlgebra

/-! ## Part 2: Exact Four-Pencil Site-Count Identity & Average Theorem on `Finset I` -/

section FourPencilSiteCount

variable {F : Type*} [DecidableEq F]

/-- Number of equal pairs `{i < j}` among four values `v : Fin 4 → F`. -/
def pairEq4 (v : Fin 4 → F) : ℕ :=
  (if v 0 = v 1 then 1 else 0) + (if v 0 = v 2 then 1 else 0) +
  (if v 0 = v 3 then 1 else 0) + (if v 1 = v 2 then 1 else 0) +
  (if v 1 = v 3 then 1 else 0) + (if v 2 = v 3 then 1 else 0)

/-- Number of equal pairs among the three values `{v j | j ≠ i}` (equals `1` iff exactly two of
the three match — a root of the `i`-th canonical reduced 3-fiber sub-pencil; equals `3` iff all
three match — a triple coincidence absorbed into `g_i` or `H`). -/
def subPairEq3 (v : Fin 4 → F) (i : Fin 4) : ℕ :=
  match i with
  | ⟨0, _⟩ => (if v 1 = v 2 then 1 else 0) + (if v 1 = v 3 then 1 else 0) + (if v 2 = v 3 then 1 else 0)
  | ⟨1, _⟩ => (if v 0 = v 2 then 1 else 0) + (if v 0 = v 3 then 1 else 0) + (if v 2 = v 3 then 1 else 0)
  | ⟨2, _⟩ => (if v 0 = v 1 then 1 else 0) + (if v 0 = v 3 then 1 else 0) + (if v 1 = v 3 then 1 else 0)
  | ⟨3, _⟩ => (if v 0 = v 1 then 1 else 0) + (if v 0 = v 2 then 1 else 0) + (if v 1 = v 2 then 1 else 0)

/-- Pure-`Nat` 24-case verification of the exact pointwise four-pencil count identity. -/
private theorem fin4_subpencil_table : ∀ (c1 : Fin 2) (c2 : Fin 3) (c3 : Fin 4),
    let a : ℕ := 0
    let b : ℕ := c1.val
    let c : ℕ := c2.val
    let d : ℕ := c3.val
    let p4 := (if a = b then 1 else 0) + (if a = c then 1 else 0) +
      (if a = d then 1 else 0) + (if b = c then 1 else 0) +
      (if b = d then 1 else 0) + (if c = d then 1 else 0)
    let s0 := (if b = c then 1 else 0) + (if b = d then 1 else 0) + (if c = d then 1 else 0)
    let s1 := (if a = c then 1 else 0) + (if a = d then 1 else 0) + (if c = d then 1 else 0)
    let s2 := (if a = b then 1 else 0) + (if a = d then 1 else 0) + (if b = d then 1 else 0)
    let s3 := (if a = b then 1 else 0) + (if a = c then 1 else 0) + (if b = c then 1 else 0)
    let wCnt := (if s0 = 1 then 1 else 0) + (if s1 = 1 then 1 else 0) +
      (if s2 = 1 then 1 else 0) + (if s3 = 1 then 1 else 0)
    let tCnt := (if s0 = 3 ∧ p4 = 3 then 1 else 0) + (if s1 = 3 ∧ p4 = 3 then 1 else 0) +
      (if s2 = 3 ∧ p4 = 3 then 1 else 0) + (if s3 = 3 ∧ p4 = 3 then 1 else 0)
    wCnt = 2 * (if p4 = 1 then 1 else 0) + 4 * (if p4 = 2 then 1 else 0) +
      3 * (if p4 = 3 then 1 else 0) ∧
    tCnt = (if p4 = 3 then 1 else 0) := by
  decide

/-- Pointwise four-pencil counting identity for ANY `v : Fin 4 → F`:
- `∑ i : Fin 4, [subPairEq3 v i = 1] = 2 * [pairEq4 v = 1] + 4 * [pairEq4 v = 2] + 3 * [pairEq4 v = 3]`,
- `∑ i : Fin 4, [subPairEq3 v i = 3 ∧ pairEq4 v = 3] = [pairEq4 v = 3]`. -/
theorem four_canonical_subpencils_pointwise (v : Fin 4 → F) :
    (∑ i : Fin 4, if subPairEq3 v i = 1 then 1 else 0) =
      2 * (if pairEq4 v = 1 then 1 else 0) +
      4 * (if pairEq4 v = 2 then 1 else 0) +
      3 * (if pairEq4 v = 3 then 1 else 0) ∧
    (∑ i : Fin 4, if subPairEq3 v i = 3 ∧ pairEq4 v = 3 then 1 else 0) =
      (if pairEq4 v = 3 then 1 else 0) := by
  -- Assign canonical labels `c : Fin 4 → Fin 4` with `c 0 = 0, c 1 < 2, c 2 < 3, c 3 < 4`
  let c : Fin 4 → Fin 4 := fun i =>
    if v i = v 0 then 0
    else if v i = v 1 then 1
    else if v i = v 2 then 2
    else 3
  have hc0 : (c 0).val = 0 := by simp [c]
  have hc1_lt : (c 1).val < 2 := by dsimp [c]; split_ifs <;> simp_all
  have hc2_lt : (c 2).val < 3 := by dsimp [c]; split_ifs <;> simp_all
  have hc3_lt : (c 3).val < 4 := (c 3).isLt
  have hv_eq : ∀ i : Fin 4, v i = v (c i) := by
    intro i
    fin_cases i <;> dsimp [c] <;> split_ifs with h1 h2 h3
    all_goals
      first | rfl | exact h1 | exact h2 | exact h3 |
        exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim
  have hvc : ∀ i j : Fin 4, (v i = v j ↔ (c i).val = (c j).val) := by
    intro i j
    constructor
    · intro h; exact congrArg Fin.val (by simp [c, h])
    · intro h
      have hfin : c i = c j := Fin.ext h
      rw [hv_eq i, hv_eq j, hfin]
  have htab := fin4_subpencil_table ⟨(c 1).val, hc1_lt⟩ ⟨(c 2).val, hc2_lt⟩ ⟨(c 3).val, hc3_lt⟩
  dsimp only at htab
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [pairEq4, subPairEq3, hvc, hc0]
  exact htab

/-- **Global Four-Canonical-Sub-Pencils Site-Count Identity on `Finset I`:**
For any finite evaluation domain `I` and four heads `v : I → Fin 4 → F`, letting
- `W i := |{x ∈ I | subPairEq3 (v x) i = 1}|` (roots of the `i`-th reduced 3-fiber sub-pencil),
- `T31 i := |{x ∈ I | subPairEq3 (v x) i = 3 ∧ pairEq4 (v x) = 3}|` (roots of `g_i` at `(3,1)` sites),
we have exact identities:
- `∑ i : Fin 4, W i = 2 * n_211 + 4 * n_22 + 3 * n_31`,
- `∑ i : Fin 4, T31 i = n_31`. -/
theorem four_canonical_subpencils_site_sum {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → Fin 4 → F) :
    let W (i : Fin 4) := (univ.filter fun x : I => subPairEq3 (v x) i = 1).card
    let T31 (i : Fin 4) := (univ.filter fun x : I => subPairEq3 (v x) i = 3 ∧ pairEq4 (v x) = 3).card
    let n211 := (univ.filter fun x : I => pairEq4 (v x) = 1).card
    let n22 := (univ.filter fun x : I => pairEq4 (v x) = 2).card
    let n31 := (univ.filter fun x : I => pairEq4 (v x) = 3).card
    (∑ i : Fin 4, W i) = 2 * n211 + 4 * n22 + 3 * n31 ∧
    (∑ i : Fin 4, T31 i) = n31 := by
  intro W T31 n211 n22 n31
  constructor
  · calc
      ∑ i : Fin 4, W i
          = ∑ i : Fin 4, ∑ x : I, if subPairEq3 (v x) i = 1 then 1 else 0 := by
              simp only [W, Finset.card_filter]
      _ = ∑ x : I, ∑ i : Fin 4, if subPairEq3 (v x) i = 1 then 1 else 0 := Finset.sum_comm
      _ = ∑ x : I, (2 * (if pairEq4 (v x) = 1 then 1 else 0) +
            4 * (if pairEq4 (v x) = 2 then 1 else 0) +
            3 * (if pairEq4 (v x) = 3 then 1 else 0)) :=
              Finset.sum_congr rfl fun x _ => (four_canonical_subpencils_pointwise (v x)).1
      _ = 2 * n211 + 4 * n22 + 3 * n31 := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, n211, n22, n31, Finset.card_filter]
  · calc
      ∑ i : Fin 4, T31 i
          = ∑ i : Fin 4, ∑ x : I, if subPairEq3 (v x) i = 3 ∧ pairEq4 (v x) = 3 then 1 else 0 := by
              simp only [T31, Finset.card_filter]
      _ = ∑ x : I, ∑ i : Fin 4, if subPairEq3 (v x) i = 3 ∧ pairEq4 (v x) = 3 then 1 else 0 :=
              Finset.sum_comm
      _ = ∑ x : I, if pairEq4 (v x) = 3 then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => (four_canonical_subpencils_pointwise (v x)).2
      _ = n31 := by simp only [n31, Finset.card_filter]

/-- **Four-Pencil Average Theorem across `[469,762,049, 480,946,858]` (Arbitrary Cross-Ratio!):**
This is a statement about natural numbers. The written model of a 4-head collinear overrun at
`e = 469,762,049 + j₄` (`j₄ ≤ 11,184,809`) with 4 canonical 3-fiber sub-pencils of degrees
`m : Fin 4 → ℕ` and subgroup root counts `W : Fin 4 → ℕ` supplies the hypotheses (they are assumed
here, not derived from a pencil):
- `∀ i, W i ≤ 3 * m i`,
- `∑ i, m i + n_31 + 4 * h ≤ 4 * D` (with `n_4 ≤ h`, `D = 268,435,454`),
- `∑ i, W i = 2 * n_211 + 4 * n_22 + 3 * n_31`,
- `8 * (603,979,774 - j₄) + 1,073,741,825 ≤ 4 * 1,073,741,824 + n_211 + n_22 + 3 * n_31 + 4 * n_4`.
From these we prove simultaneously:
1. Total missing roots across all 4 sub-pencils: `∑ i, (3 * m i - W i) ≤ 6 + 16 * j₄`;
2. Total 3-head score across all 4 sub-pencils: `1,610,612,715 - 24 * j₄ ≤ ∑ i, (2 * W i - 3 * m i)`;
3. **Everywhere in `[469,762,049, 480,946,858]`**: `∃ i : Fin 4, 335,544,325 + 3 * m i ≤ 2 * W i`;
4. **At `469,762,049` (`j₄ = 0`)**:
   - `∃ i : Fin 4, 402,653,179 + 3 * m i ≤ 2 * W i` (3-head score `≥ 3n/8`), AND
   - `∃ i : Fin 4, 402,653,177 + 2 * (3 * m i - W i) ≤ W i` (suborbit pair coefficient `≥ 402,653,177`)! -/
theorem four_pencil_average_barriers {j₄ n211 n22 n31 n4 h : ℕ}
    (m W : Fin 4 → ℕ)
    (hj : j₄ ≤ 11184809)
    (hn4 : n4 ≤ h)
    (hWm : ∀ i : Fin 4, W i ≤ 3 * m i)
    (hm_sum : (∑ i : Fin 4, m i) + n31 + 4 * h ≤ 4 * 268435454)
    (hW_sum : (∑ i : Fin 4, W i) = 2 * n211 + 4 * n22 + 3 * n31)
    (hover : 8 * (603979774 - j₄) + 1073741825 ≤
      4 * 1073741824 + n211 + n22 + 3 * n31 + 4 * n4) :
    (∑ i : Fin 4, (3 * m i - W i)) ≤ 6 + 16 * j₄ ∧
    1610612715 - 24 * j₄ + 3 * (∑ i : Fin 4, m i) ≤ 2 * (∑ i : Fin 4, W i) ∧
    (∃ i : Fin 4, 335544325 + 3 * m i ≤ 2 * W i) ∧
    (j₄ = 0 →
      (∃ i : Fin 4, 402653179 + 3 * m i ≤ 2 * W i) ∧
      (∃ i : Fin 4, 402653177 + 2 * (3 * m i - W i) ≤ W i)) := by
  have hm4 := hm_sum
  have hW4 := hW_sum
  simp only [Fin.sum_univ_four] at hm4 hW4 ⊢
  have hd0 : (3 * m 0 - W 0) + W 0 = 3 * m 0 := Nat.sub_add_cancel (hWm 0)
  have hd1 : (3 * m 1 - W 1) + W 1 = 3 * m 1 := Nat.sub_add_cancel (hWm 1)
  have hd2 : (3 * m 2 - W 2) + W 2 = 3 * m 2 := Nat.sub_add_cancel (hWm 2)
  have hd3 : (3 * m 3 - W 3) + W 3 = 3 * m 3 := Nat.sub_add_cancel (hWm 3)
  have hsub1 : (603979774 - j₄) + j₄ = 603979774 := by omega
  have hsub2 : (1610612715 - 24 * j₄) + 24 * j₄ = 1610612715 := by omega
  have hmiss : (3 * m 0 - W 0) + (3 * m 1 - W 1) + (3 * m 2 - W 2) + (3 * m 3 - W 3) ≤
      6 + 16 * j₄ := by
    linarith only [hd0, hd1, hd2, hd3, hm4, hW4, hover, hn4, hsub1]
  have hscore_sum : 1610612715 - 24 * j₄ + 3 * (m 0 + m 1 + m 2 + m 3) ≤
      2 * (W 0 + W 1 + W 2 + W 3) := by
    linarith only [hd0, hd1, hd2, hd3, hm4, hW4, hover, hn4, hsub1, hsub2]
  refine ⟨hmiss, hscore_sum, ?_, ?_⟩
  · by_contra! hall
    have ha0 := hall 0; have ha1 := hall 1; have ha2 := hall 2; have ha3 := hall 3
    linarith only [ha0, ha1, ha2, ha3, hscore_sum, hsub2, hj]
  · intro hj0
    subst hj0
    constructor
    · by_contra! hall
      have ha0 := hall 0; have ha1 := hall 1; have ha2 := hall 2; have ha3 := hall 3
      linarith only [ha0, ha1, ha2, ha3, hscore_sum, hsub2]
    · by_contra! hall
      have ha0 := hall 0; have ha1 := hall 1; have ha2 := hall 2; have ha3 := hall 3
      linarith only [ha0, ha1, ha2, ha3, hd0, hd1, hd2, hd3, hm4, hW4, hover, hn4, hsub1]

end FourPencilSiteCount

/-! ## Part 3: Constant-Cross-Ratio 4-Fiber Map `φ = U / V` at `469,762,049` (Subdegree, Rank, Divisors, Genus, Excess) -/

/-- **Subdegree floor (`a ≥ 7,848,990`) and permutation rank (`≤ 19`)** for ANY constant-cross-ratio
4-fiber map `φ = U / V` at `469,762,049` (`m₀ ∈ {134,217,726, 134,217,727}`, `|Z| ≥ 536,870,904 * a`),
using Wronskian `(h, k) = (4, 3)` (`M = 19`, `(M - 1) / 2 = 9`, `7 / 19`). -/
theorem const_cr_469M_subdegree_and_rank {a nontrivial singleton : ℕ} (ha : 0 < a) (chi : ℝ)
    (wronskian : 536870904 * (a : ℝ) ≤ (7 / 19 : ℝ) * 1073741824 * a + 9 * chi)
    (adjunction : chi ≤ 2 * (a : ℝ) ^ 2)
    (hs : singleton ≤ 2)
    (hdeg : 7848990 * nontrivial + singleton ≤ 134217727) :
    7848990 ≤ a ∧ nontrivial ≤ 17 ∧ nontrivial + singleton ≤ 19 := by
  have h1 : (2684354408 : ℝ) * a ≤ 342 * (a : ℝ) ^ 2 := by linarith only [wronskian, adjunction]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h2 : (2684354408 : ℝ) ≤ 342 * a := by
    apply (mul_le_mul_iff_of_pos_right ha').mp
    nlinarith only [h1]
  have hint : 2684354408 ≤ 342 * a := by exact_mod_cast h2
  exact ⟨by omega, by omega, by omega⟩

/-- **Complete Proper Inner-Degree Classification for `φ = U / V` at `469,762,049`:**
- When `n₄ = 0` (`m₀ = 134,217,727 = 7 * 73 * 262657`), the subdegree floor `7,848,990 ≤ t - 1`
  eliminates **5 of 6** proper divisors (`7, 73, 511, 262657, 1838599`), leaving ONLY
  `t = 19,173,961` (`s = 7`) and `t = 134,217,727` (`s = 1`)!
- When `n₄ = 1` (`m₀ = 134,217,726 = 2 * 3 * 2731 * 8191`, 16 divisors), it eliminates **12 of 16**
  divisors, leaving ONLY `t ∈ {22,369,621, 44,739,242, 67,108,863, 134,217,726}` (`s ∈ {6, 3, 2, 1}`)! -/
theorem const_cr_469M_divisor_classification :
    (∀ t : ℕ, t ∣ 134217727 → 7848990 ≤ t - 1 →
      t = 19173961 ∨ t = 134217727) ∧
    (∀ t : ℕ, t ∣ 134217726 → 7848990 ≤ t - 1 →
      t = 22369621 ∨ t = 44739242 ∨ t = 67108863 ∨ t = 134217726) := by
  constructor
  · intro t hdvd hlarge
    obtain ⟨s, hs⟩ := hdvd
    have hsb : s ≤ 17 := by
      by_contra! h
      have := Nat.mul_le_mul (show 7848991 ≤ t by omega) h
      omega
    have hs_pos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hp
      · simp at hs
      · exact hp
    interval_cases s <;> omega
  · intro t hdvd hlarge
    obtain ⟨s, hs⟩ := hdvd
    have hsb : s ≤ 17 := by
      by_contra! h
      have := Nat.mul_le_mul (show 7848991 ≤ t by omega) h
      omega
    have hs_pos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hp
      · simp at hs
      · exact hp
    interval_cases s <;> omega

/-- **Pair-curve genus and orbifold excess for ALL surviving `(n₄, s, h, m)` stages of `φ = U / V` at `469,762,049`:**
Combining `(h, k) = (4, 3)` (`M = 19`) Wronskian with weighted variance `euler * (E + 2) ≤ 2 * (m - 1)^2 * E`:
1. `2 * (2684354408 - 684 * h) ≤ (342 * (h * m + h) - 2684354408) * E`;
2. Exact genus floors `g(Y)` (minimum `87,789,411,477,551`; `> 1.053 × 10¹⁵` at `s = 1`);
3. Exact stage excess floors (`E > 1.386` at `s = 7`, `E > 1.081` at `s = 6` — **killing 100% of all
   3-branch / Belyi covers at BOTH `s = 7` and `s = 6`!**) and **unconditional whole-cover excess
   `E_full ≥ 0.124223`** (`31 / 250 = 0.124` and sharper `124223 / 1000000`) across all 8 stages! -/
theorem const_cr_469M_excess_and_genus {h m E euler : ℝ} (hh : 0 < h) (hm : 1 < m) (hE : 0 ≤ E + 2)
    (wronskian : 536870904 * h * (m - 1) ≤
      (7 / 19 : ℝ) * 1073741824 * h * (m - 1) + 9 * (h ^ 2 * (euler + 4 * (m - 1))))
    (genus : euler * (E + 2) ≤ 2 * (m - 1) ^ 2 * E) :
    2 * (2684354408 - 684 * h) ≤ (342 * (h * m + h) - 2684354408) * E ∧
    ((h * m = 19173961 ∧ h = 1) → (1386 : ℝ) / 1000 < E ∧ 150496172309436 < (euler + 2) / 2) ∧
    ((h * m = 134217727 ∧ h = 1) → (124223 : ℝ) / 1000000 < E ∧ 1053473253259976 < (euler + 2) / 2) ∧
    ((h * m = 22369621 ∧ h = 1) → (1081 : ℝ) / 1000 < E ∧ 175578867694342 < (euler + 2) / 2) ∧
    ((h * m = 44739242 ∧ (h = 1 ∨ h = 2)) →
      (425531 : ℝ) / 1000000 < E ∧ 87789411477551 < (euler + 2) / 2) ∧
    ((h * m = 67108863 ∧ h = 1) →
      (264900 : ℝ) / 1000000 < E ∧ 526736618781001 < (euler + 2) / 2) ∧
    ((h * m = 134217726 ∧ (h = 1 ∨ h = 2)) →
      (124223 : ℝ) / 1000000 < E ∧ 263368242281639 < (euler + 2) / 2) := by
  have hsimple : (2684354408 : ℝ) * (m - 1) ≤ 171 * h * (euler + 4 * (m - 1)) := by
    apply (mul_le_mul_iff_of_pos_left hh).mp
    nlinarith only [wronskian]
  have hbound : 2 * (2684354408 - 684 * h) ≤ (342 * (h * m + h) - 2684354408) * E := by
    have hmul := mul_le_mul_of_nonneg_right hsimple hE
    have hg := mul_le_mul_of_nonneg_left genus (show (0 : ℝ) ≤ 171 * h by positivity)
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hm)).mp
    nlinarith only [hmul, hg]
  refine ⟨hbound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨htm, rfl⟩
    have hm_eq : m = 19173961 := by linarith
    rw [hm_eq] at hsimple hbound
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨htm, rfl⟩
    have hm_eq : m = 134217727 := by linarith
    rw [hm_eq] at hsimple hbound
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨htm, rfl⟩
    have hm_eq : m = 22369621 := by linarith
    rw [hm_eq] at hsimple hbound
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨htm, rfl | rfl⟩
    · have hm_eq : m = 44739242 := by linarith
      rw [hm_eq] at hsimple hbound
      exact ⟨by linarith, by linarith⟩
    · have hm_eq : m = 22369621 := by linarith
      rw [hm_eq] at hsimple hbound
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨htm, rfl⟩
    have hm_eq : m = 67108863 := by linarith
    rw [hm_eq] at hsimple hbound
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨htm, rfl | rfl⟩
    · have hm_eq : m = 134217726 := by linarith
      rw [hm_eq] at hsimple hbound
      exact ⟨by linarith, by linarith⟩
    · have hm_eq : m = 67108863 := by linarith
      rw [hm_eq] at hsimple hbound
      exact ⟨by linarith, by linarith⟩

/-- **Excluded Whole-Cover & Proper-Stage Branch Signatures for `φ = U / V` at `469,762,049`:**
1. Whole-cover `E_full ≥ 124223 / 1000000` (across ALL 8 surviving `(s, h, m)` stages via `E ≤ s * E_full`)
   eliminates EVERY `(2, 3, c)` with `c ≤ 23` (including `(2, 3, 7)`!), EVERY `(2, 4, c)` with
   `c ≤ 7`, and EVERY `(3, 3, c)` with `c ≤ 4`!
2. At `s = 7` (`t = 19,173,961`, sole proper inner stage for `n₄ = 0`) and `s = 6` (`t = 22,369,621`),
   `E > 1` eliminates **100% of ALL 3-branch (Belyi / triangle) covers `(b₁, b₂, b₃)`**! -/
theorem const_cr_469M_excluded_signatures :
    (∀ s E full : ℝ, E ≤ s * full →
      ((s = 7 ∧ (1386 : ℝ) / 1000 < E) ∨ (s = 1 ∧ (124223 : ℝ) / 1000000 < E) ∨
       (s = 6 ∧ (1081 : ℝ) / 1000 < E) ∨ (s = 3 ∧ (425531 : ℝ) / 1000000 < E) ∨
       (s = 2 ∧ (264900 : ℝ) / 1000000 < E)) →
      (124223 : ℝ) / 1000000 < full) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ 23 → (1 : ℝ) - 1 / 2 - 1 / 3 - 1 / c < 124223 / 1000000) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ 7 → (1 : ℝ) - 1 / 2 - 1 / 4 - 1 / c < 124223 / 1000000) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ 4 → (1 : ℝ) - 1 / 3 - 1 / 3 - 1 / c < 124223 / 1000000) ∧
    (∀ b₁ b₂ b₃ : ℕ, 1 ≤ b₁ → 1 ≤ b₂ → 1 ≤ b₃ →
      (1 : ℝ) - 1 / b₁ - 1 / b₂ - 1 / b₃ < 1081 / 1000) := by
  have inv_pos : ∀ x : ℕ, 1 ≤ x → (0 : ℝ) < 1 / (x : ℝ) := fun x hx => by
    have : (0 : ℝ) < x := by exact_mod_cast hx
    positivity
  have inv_ge : ∀ (x N : ℕ), 1 ≤ x → x ≤ N → (1 : ℝ) / N ≤ 1 / x := fun x N hx hle =>
    one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hle)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s E full htr hcases
    rcases hcases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> linarith
  · intro c hc hle; have := inv_ge c 23 hc hle; linarith
  · intro c hc hle; have := inv_ge c 7 hc hle; linarith
  · intro c hc hle; have := inv_ge c 4 hc hle; linarith
  · intro b₁ b₂ b₃ h1 h2 h3
    have p1 := inv_pos b₁ h1; have p2 := inv_pos b₂ h2; have p3 := inv_pos b₃ h3
    linarith

/-! ## Part 4: General (Arbitrary Non-Constant Cross-Ratio!) 4-Head Subdegree, Genus & Excess at `469,762,049` -/

/-- **Subdegree (`a ≥ 2,864,403`), Pair-Curve Genus (`g(Y) ≥ 96,113,263,727,536`), and Orbifold
Excess (`E > 0.021571`) for ANY General 4-Head Collinear Attack at `469,762,049` (ARBITRARY Cross-Ratio!):**
Applies Wronskian `(h, k) = (6, 5)` (`M = 41`, `(M - 1) / 2 = 20`, `11 / 41`) to the best canonical
3-fiber sub-pencil `Uᵢ / Vᵢ` (guaranteed by `four_pencil_average_barriers` to have `|Z| ≥ 402,653,177 * a`
and degree `134,217,727 ≤ mᵢ ≤ 268,435,454`). -/
theorem general_469M_best_subpencil_bounds {a : ℕ} {h m E euler chi : ℝ}
    (ha : 0 < a) (hh : h = 1 ∨ h = 2)
    (hm_lo : 134217727 ≤ h * m) (hm_hi : h * m ≤ 268435454) (hE : 0 ≤ E + 2)
    (hwr_sub : 402653177 * (a : ℝ) ≤ (11 / 41 : ℝ) * 1073741824 * a + 20 * chi)
    (hadj : chi ≤ 2 * (a : ℝ) ^ 2)
    (hwr_pair : 402653177 * h * (m - 1) ≤
      (11 / 41 : ℝ) * 1073741824 * h * (m - 1) + 20 * (h ^ 2 * (euler + 4 * (m - 1))))
    (hgen : euler * (E + 2) ≤ 2 * (m - 1) ^ 2 * E) :
    2864403 ≤ a ∧
    96113263727536 < (euler + 2) / 2 ∧
    (21571 : ℝ) / 1000000 < E := by
  have h1 : (4697620193 : ℝ) * a ≤ 1640 * (a : ℝ) ^ 2 := by linarith only [hwr_sub, hadj]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h2 : (4697620193 : ℝ) ≤ 1640 * a := by
    apply (mul_le_mul_iff_of_pos_right ha').mp
    nlinarith only [h1]
  have ha_nat : 2864403 ≤ a := by
    have : 4697620193 ≤ 1640 * a := by exact_mod_cast h2
    omega
  have hhpos : (0 : ℝ) < h := by rcases hh with rfl | rfl <;> norm_num
  have hm1 : (1 : ℝ) < m := by rcases hh with rfl | rfl <;> linarith
  have hsimple : (4697620193 : ℝ) * (m - 1) ≤ 820 * h * (euler + 4 * (m - 1)) := by
    apply (mul_le_mul_iff_of_pos_left hhpos).mp
    nlinarith only [hwr_pair]
  have hbound : 2 * (4697620193 - 3280 * h) ≤ (1640 * (h * m + h) - 4697620193) * E := by
    have hmul := mul_le_mul_of_nonneg_right hsimple hE
    have hg := mul_le_mul_of_nonneg_left hgen (show (0 : ℝ) ≤ 820 * h by positivity)
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hm1)).mp
    nlinarith only [hmul, hg]
  have hE_nonneg : 0 ≤ E := by
    have hden_pos : (0 : ℝ) < 1640 * (h * m + h) - 4697620193 := by
      rcases hh with rfl | rfl <;> linarith
    have hnum_pos : (0 : ℝ) < 2 * (4697620193 - 3280 * h) := by
      rcases hh with rfl | rfl <;> linarith
    exact le_of_lt ((mul_pos_iff_of_pos_left hden_pos).mp (lt_of_lt_of_le hnum_pos hbound))
  have hden_le : 1640 * (h * m + h) - 4697620193 ≤ 1640 * (268435454 + h) - 4697620193 := by
    linarith
  have hbound_hi : 2 * (4697620193 - 3280 * h) ≤ (1640 * (268435454 + h) - 4697620193) * E :=
    hbound.trans (mul_le_mul_of_nonneg_right hden_le hE_nonneg)
  refine ⟨ha_nat, ?_, ?_⟩
  · rcases hh with rfl | rfl <;> linarith
  · rcases hh with rfl | rfl <;> linarith

/-! ## Part 5: Exact Algebraic Pair-Count & Kummer Floors + Uniform Non-Dihedral Inner-Degree Floors Across ALL `[469,762,049, 480,946,858]` -/

/-- **Exact Kummer Determinant Height Floors (`r ≤ 21` through `r ≤ 16`) at `n = 2^30`:**
Whenever `2^30 ≤ 4 * 2^r * H^4` (from `QuarterIntervalWronskianPullbacks.kummer_height_floor_of_sym`):
- `r ≤ 21 → 4 ≤ H` (justifying `k = 3`),
- `r ≤ 19 → 5 ≤ H` (justifying `k = 4`),
- `r ≤ 18 → 6 ≤ H` (justifying `k = 5`),
- `r ≤ 17 → 7 ≤ H` (justifying `k = 6`),
- `r ≤ 16 → 8 ≤ H` (justifying `k = 7`). -/
theorem kummer_extended_height_floors {r H : ℕ} (hfloor : 2 ^ 30 ≤ 4 * 2 ^ r * H ^ 4) :
    (r ≤ 21 → 4 ≤ H) ∧ (r ≤ 19 → 5 ≤ H) ∧ (r ≤ 18 → 6 ≤ H) ∧
    (r ≤ 17 → 7 ≤ H) ∧ (r ≤ 16 → 8 ≤ H) := by
  have step : ∀ R K : ℕ, 4 * 2 ^ R * K ^ 4 < 2 ^ 30 → r ≤ R → K + 1 ≤ H := by
    intro R K hlt hr
    by_contra! hH
    have h1 : 2 ^ r ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) hr
    have h2 : H ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h3 : 4 * 2 ^ r * H ^ 4 ≤ 4 * 2 ^ R * K ^ 4 := by gcongr
    omega
  exact ⟨step 21 3 (by decide), step 19 4 (by decide), step 18 5 (by decide),
    step 17 6 (by decide), step 16 7 (by decide)⟩

/-- **Exact Factored Constant-CR Pair-Count Floor across ALL `[469,762,049, 480,946,858]`:**
For EVERY constant-cross-ratio 4-head attack beating `480,946,859` (`2 * m₀ + n₄ ≤ 268,435,454`,
`n₃₁ ≤ 4 * m₀`, `3 * n₃₁ + 4 * n₄ ≥ 1,521,134,249`) and EVERY `w ≥ 2`,
  `447,392,433 * (w - 1) ≤ (n₃₁ ^ 2 / (4 * m₀)) * w - n₃₁`. -/
theorem const_cr_pair_count_floor {m₀ n31 n4 : ℕ} {w : ℝ}
    (hw : 2 ≤ w)
    (hdeg : 2 * m₀ + n4 ≤ 268435454)
    (hfib : n31 ≤ 4 * m₀)
    (hover : 1521134249 ≤ 3 * n31 + 4 * n4) :
    (447392433 : ℝ) * (w - 1) ≤ (n31 : ℝ) ^ 2 / (4 * (m₀ : ℝ)) * w - (n31 : ℝ) := by
  have hm0_nat : 111848109 ≤ m₀ := by omega
  have hn31_nat : 447392433 + 8 * m₀ ≤ 3 * n31 := by omega
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
  let C : ℝ := 447392433
  let L : ℝ := (C + 8 * (m₀ : ℝ)) / 3
  have hL_le : L ≤ (n31 : ℝ) := by
    have : C + 8 * (m₀ : ℝ) ≤ 3 * (n31 : ℝ) := by dsimp [C]; exact_mod_cast hn31_nat
    dsimp [L]; linarith
  have h4m_gt : C < 4 * (m₀ : ℝ) := by
    have : 447392433 < 4 * m₀ := by omega
    dsimp [C]; exact_mod_cast this
  have hL_ge_2m : 2 * (m₀ : ℝ) ≤ L := by dsimp [L]; linarith
  -- Step 1: monotonicity in `n31` (`n31 ≥ L ≥ 2 m₀, w ≥ 2`)
  have hmono : L ^ 2 / (4 * (m₀ : ℝ)) * w - L ≤ (n31 : ℝ) ^ 2 / (4 * (m₀ : ℝ)) * w - (n31 : ℝ) := by
    have hdiff : (n31 : ℝ) ^ 2 / (4 * (m₀ : ℝ)) * w - (n31 : ℝ) - (L ^ 2 / (4 * (m₀ : ℝ)) * w - L) =
        ((n31 : ℝ) - L) * (w * ((n31 : ℝ) + L) - 4 * (m₀ : ℝ)) / (4 * (m₀ : ℝ)) := by
      field_simp; ring
    rw [← sub_nonneg, hdiff]
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by linarith)
    nlinarith
  -- Step 2: exact algebraic factorization `36 m₀ * (L²/(4 m₀) * w - L - C*(w - 1)) = (w-2)(4m₀-C)(16m₀-C) + 2(4m₀-C)² ≥ 0`!
  have hbase : C * (w - 1) ≤ L ^ 2 / (4 * (m₀ : ℝ)) * w - L := by
    have hdiff : L ^ 2 / (4 * (m₀ : ℝ)) * w - L - C * (w - 1) =
        ((w - 2) * (4 * (m₀ : ℝ) - C) * (16 * (m₀ : ℝ) - C) + 2 * (4 * (m₀ : ℝ) - C) ^ 2) /
          (36 * (m₀ : ℝ)) := by
      dsimp [L]; field_simp; ring
    rw [← sub_nonneg, hdiff]
    apply div_nonneg _ (by positivity)
    have h1 : 0 ≤ (w - 2) * (4 * (m₀ : ℝ) - C) * (16 * (m₀ : ℝ) - C) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h2 : 0 ≤ 2 * (4 * (m₀ : ℝ) - C) ^ 2 := by positivity
    linarith
  exact hbase.trans hmono

/-- **Sharp Universal Linear Pair-Count Floor for `w ≥ 3` (`∀ m > 0, Smin ≥ 0`):**
Completes the square directly (zero square roots!) to prove
  `(933 / 1000) * Smin * (w - 1) ≤ ((Smin + 3 * m) / 2) ^ 2 / (3 * m) * w - (Smin + 3 * m) / 2`
for ALL `m > 0`, `Smin ≥ 0`, and `w ≥ 3`. -/
theorem pair_count_wge3_sharp {m Smin w : ℝ} (hm : 0 < m) (hw : 3 ≤ w) :
    (933 / 1000 : ℝ) * Smin * (w - 1) ≤
      ((Smin + 3 * m) / 2) ^ 2 / (3 * m) * w - (Smin + 3 * m) / 2 := by
  have hx : 0 < 3 * m := by positivity
  have hw2 : 0 < w - 2 := by linarith
  have hquad : 0 ≤ 4 * (w - 2) * ((w - 2) * (3 * m) ^ 2 -
      (433 / 250 : ℝ) * (w - 1) * Smin * (3 * m) + w * Smin ^ 2) := by
    have hid : 4 * (w - 2) * ((w - 2) * (3 * m) ^ 2 -
        (433 / 250 : ℝ) * (w - 1) * Smin * (3 * m) + w * Smin ^ 2) =
        (2 * (w - 2) * (3 * m) - (433 / 250 : ℝ) * (w - 1) * Smin) ^ 2 +
        (4 * w * (w - 2) - (433 / 250 : ℝ) ^ 2 * (w - 1) ^ 2) * Smin ^ 2 := by ring
    rw [hid]
    have hdisc : 0 ≤ 4 * w * (w - 2) - (433 / 250 : ℝ) ^ 2 * (w - 1) ^ 2 := by
      have hw1 : (4 : ℝ) ≤ (w - 1) ^ 2 := by nlinarith
      have hrewrite : 4 * w * (w - 2) = 4 * (w - 1) ^ 2 - 4 := by ring
      rw [hrewrite]
      nlinarith
    have h1 : 0 ≤ (2 * (w - 2) * (3 * m) - (433 / 250 : ℝ) * (w - 1) * Smin) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (4 * w * (w - 2) - (433 / 250 : ℝ) ^ 2 * (w - 1) ^ 2) * Smin ^ 2 :=
      mul_nonneg hdisc (sq_nonneg Smin)
    linarith
  have hnum : 0 ≤ (w - 2) * (3 * m) ^ 2 -
      (433 / 250 : ℝ) * (w - 1) * Smin * (3 * m) + w * Smin ^ 2 := by
    nlinarith
  have hdiff : ((Smin + 3 * m) / 2) ^ 2 / (3 * m) * w - (Smin + 3 * m) / 2 -
      (933 / 1000 : ℝ) * Smin * (w - 1) =
      ((w - 2) * (3 * m) ^ 2 - (433 / 250 : ℝ) * (w - 1) * Smin * (3 * m) + w * Smin ^ 2) /
        (4 * (3 * m)) := by
    field_simp; ring
  rw [← sub_nonneg, hdiff]
  exact div_nonneg hnum (by positivity)

/-- **Uniform Non-Dihedral Inner-Degree Floor (`deg T ≥ 4,135,562`) for EVERY Constant-Cross-Ratio
4-Head Attack Across the ENTIRE Interval `[469,762,049, 480,946,858]` (Direct Over `p₁` & `p₂`!):**
Uses the 4-piece Wronskian schedule `(5,5)` (`r ≤ 16`), `(5,4)` (`r ∈ {17, 18, 19}`), `(5,3)` (`r = 20`),
`(4,3)` (`r = 21`) justified by `kummer_extended_height_floors`, plus `2^22 * 2 = 8,388,608` for `r ≥ 22`. -/
theorem const_cr_non_dihedral_floor_480M {r w : ℕ} (hw : 2 ≤ w)
    (hwr55 : r ≤ 16 →
      (447392433 : ℝ) * ((w : ℝ) - 1) ≤
        (2 / 7 : ℝ) * 1073741824 * ((w : ℝ) - 1) + 34 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) ^ 2)
    (hwr54 : (r = 17 ∨ r = 18 ∨ r = 19) →
      (447392433 : ℝ) * ((w : ℝ) - 1) ≤
        (9 / 29 : ℝ) * 1073741824 * ((w : ℝ) - 1) + 28 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) ^ 2)
    (hwr53 : r = 20 →
      (447392433 : ℝ) * ((w : ℝ) - 1) ≤
        (8 / 23 : ℝ) * 1073741824 * ((w : ℝ) - 1) + 22 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) ^ 2)
    (hwr43 : r = 21 →
      (447392433 : ℝ) * ((w : ℝ) - 1) ≤
        (7 / 19 : ℝ) * 1073741824 * ((w : ℝ) - 1) + 18 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) ^ 2) :
    4135562 ≤ 2 ^ r * w := by
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hda_ge1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  by_cases hr22 : 22 ≤ r
  · have hpow : 2 ^ 22 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr22
    have hmul : 2 ^ 22 * 2 ≤ 2 ^ r * w := Nat.mul_le_mul hpow hw
    omega
  · by_cases hr21 : r = 21
    · subst hr21
      have hb := hwr43 rfl
      have hlin : (447392433 : ℝ) - (7 / 19 : ℝ) * 1073741824 ≤ 18 * ((2 ^ 21 : ℕ) : ℝ) * ((w : ℝ) - 1) :=
        (mul_le_mul_iff_of_pos_right hw1).mp (by linarith)
      have hw3 : (2 : ℝ) < w := by norm_num at hlin; linarith
      have hwn : 3 ≤ w := Nat.succ_le_of_lt (by exact_mod_cast hw3)
      have : 2 ^ 21 * 3 ≤ 2 ^ 21 * w := Nat.mul_le_mul_left _ hwn
      omega
    · by_cases hr20 : r = 20
      · subst hr20
        have hb := hwr53 rfl
        have hlin : (447392433 : ℝ) - (8 / 23 : ℝ) * 1073741824 ≤ 22 * ((2 ^ 20 : ℕ) : ℝ) * ((w : ℝ) - 1) :=
          (mul_le_mul_iff_of_pos_right hw1).mp (by linarith)
        have hw5 : (4 : ℝ) < w := by norm_num at hlin; linarith
        have hwn : 5 ≤ w := Nat.succ_le_of_lt (by exact_mod_cast hw5)
        have : 2 ^ 20 * 5 ≤ 2 ^ 20 * w := Nat.mul_le_mul_left _ hwn
        omega
      · by_cases hr17 : 17 ≤ r
        · have hcases : r = 17 ∨ r = 18 ∨ r = 19 := by omega
          have hb := hwr54 hcases
          have hlin : (447392433 : ℝ) - (9 / 29 : ℝ) * 1073741824 ≤
              28 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) :=
            (mul_le_mul_iff_of_pos_right hw1).mp (by linarith)
          rcases hcases with rfl | rfl | rfl
          · have hw_gt : (32 : ℝ) < w := by norm_num at hlin; linarith
            have hwn : 33 ≤ w := Nat.succ_le_of_lt (by exact_mod_cast hw_gt)
            have : 2 ^ 17 * 33 ≤ 2 ^ 17 * w := Nat.mul_le_mul_left _ hwn
            omega
          · have hw_gt : (16 : ℝ) < w := by norm_num at hlin; linarith
            have hwn : 17 ≤ w := Nat.succ_le_of_lt (by exact_mod_cast hw_gt)
            have : 2 ^ 18 * 17 ≤ 2 ^ 18 * w := Nat.mul_le_mul_left _ hwn
            omega
          · have hw_gt : (8 : ℝ) < w := by norm_num at hlin; linarith
            have hwn : 9 ≤ w := Nat.succ_le_of_lt (by exact_mod_cast hw_gt)
            have : 2 ^ 19 * 9 ≤ 2 ^ 19 * w := Nat.mul_le_mul_left _ hwn
            omega
        · have hr16 : r ≤ 16 := by omega
          have hb := hwr55 hr16
          have hlin : (447392433 : ℝ) - (2 / 7 : ℝ) * 1073741824 ≤
              34 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) :=
            (mul_le_mul_iff_of_pos_right hw1).mp (by linarith)
          have hreal : (4135560 : ℝ) < ((2 ^ r * (w - 1) : ℕ) : ℝ) := by
            have hcast : ((2 ^ r * (w - 1) : ℕ) : ℝ) = ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one]
            rw [hcast]
            linarith
          have hnat : 4135561 ≤ 2 ^ r * (w - 1) := by
            have : 4135560 < 2 ^ r * (w - 1) := by exact_mod_cast hreal
            omega
          have hmul : 2 ^ r * w = 2 ^ r * (w - 1) + 2 ^ r := by
            cases w with
            | zero => omega
            | succ k => simp [Nat.mul_succ]
          omega

/-- **Uniform Non-Dihedral Inner-Degree Floor (`deg T ≥ 2,097,152`) for EVERY General (Arbitrary
Cross-Ratio!) 4-Head Collinear Attack at `469,762,049` (Direct Over `p₁` & `p₂`!):**
Applies the 3-piece Wronskian schedule `(6,6)` (`r ≤ 17`), `(6,5)` (`r = 18`), `(12,4)` (`r = 19`)
to the best canonical 3-fiber sub-pencil (`Smin = 402,653,179`), plus `2^20 * 2 = 2,097,152` for `r ≥ 20`. -/
theorem general_4head_non_dihedral_floor_469M {r w : ℕ} (hw : 2 ≤ w)
    (hwr66 : r ≤ 17 →
      (if w = 2 then (402653179 : ℝ) ^ 2 / (6 * 268435454) + 402653179 / 2
       else (933 / 1000 : ℝ) * 402653179 * ((w : ℝ) - 1)) ≤
      (1 / 4 : ℝ) * 1073741824 * ((w : ℝ) - 1) + 47 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) ^ 2)
    (hwr65 : r = 18 →
      (if w = 2 then (402653179 : ℝ) ^ 2 / (6 * 268435454) + 402653179 / 2
       else (933 / 1000 : ℝ) * 402653179 * ((w : ℝ) - 1)) ≤
      (11 / 41 : ℝ) * 1073741824 * ((w : ℝ) - 1) + 40 * ((2 ^ 18 : ℕ) : ℝ) * ((w : ℝ) - 1) ^ 2)
    (hwr124 : r = 19 →
      (if w = 2 then (402653179 : ℝ) ^ 2 / (6 * 268435454) + 402653179 / 2
       else (933 / 1000 : ℝ) * 402653179 * ((w : ℝ) - 1)) ≤
      (1 / 4 : ℝ) * 1073741824 * ((w : ℝ) - 1) + 63 * ((2 ^ 19 : ℕ) : ℝ) * ((w : ℝ) - 1) ^ 2) :
    2097152 ≤ 2 ^ r * w := by
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  by_cases hr20 : 20 ≤ r
  · have hpow : 2 ^ 20 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr20
    have hmul : 2 ^ 20 * 2 ≤ 2 ^ r * w := Nat.mul_le_mul hpow hw
    omega
  · by_cases hr19 : r = 19
    · subst hr19
      have hb := hwr124 rfl
      by_cases hw2 : w = 2
      · subst hw2; exfalso; norm_num at hb
      · simp only [hw2, ↓reduceIte] at hb
        have hlin : (933 / 1000 : ℝ) * 402653179 - (1 / 4 : ℝ) * 1073741824 ≤
            63 * ((2 ^ 19 : ℕ) : ℝ) * ((w : ℝ) - 1) :=
          (mul_le_mul_iff_of_pos_right hw1).mp (by linarith)
        have hw5 : (4 : ℝ) < w := by norm_num at hlin; linarith
        have hwn : 5 ≤ w := Nat.succ_le_of_lt (by exact_mod_cast hw5)
        have : 2 ^ 19 * 5 ≤ 2 ^ 19 * w := Nat.mul_le_mul_left _ hwn
        omega
    · by_cases hr18 : r = 18
      · subst hr18
        have hb := hwr65 rfl
        by_cases hw2 : w = 2
        · subst hw2; exfalso; norm_num at hb
        · simp only [hw2, ↓reduceIte] at hb
          have hlin : (933 / 1000 : ℝ) * 402653179 - (11 / 41 : ℝ) * 1073741824 ≤
              40 * ((2 ^ 18 : ℕ) : ℝ) * ((w : ℝ) - 1) :=
            (mul_le_mul_iff_of_pos_right hw1).mp (by linarith)
          have hw10 : (9 : ℝ) < w := by norm_num at hlin; linarith
          have hwn : 10 ≤ w := Nat.succ_le_of_lt (by exact_mod_cast hw10)
          have : 2 ^ 18 * 10 ≤ 2 ^ 18 * w := Nat.mul_le_mul_left _ hwn
          omega
      · have hr17 : r ≤ 17 := by omega
        have hb := hwr66 hr17
        by_cases hw2 : w = 2
        · subst hw2
          simp only [↓reduceIte, Nat.cast_ofNat] at hb
          have hpow : ((2 ^ r : ℕ) : ℝ) ≤ ((2 ^ 17 : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide) hr17
          exfalso; norm_num at hpow hb; linarith
        · simp only [hw2, ↓reduceIte] at hb
          have hlin : (933 / 1000 : ℝ) * 402653179 - (1 / 4 : ℝ) * 1073741824 ≤
              47 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) :=
            (mul_le_mul_iff_of_pos_right hw1).mp (by linarith)
          have hreal : (2281701 : ℝ) < ((2 ^ r * (w - 1) : ℕ) : ℝ) := by
            have hcast : ((2 ^ r * (w - 1) : ℕ) : ℝ) = ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one]
            rw [hcast]
            linarith
          have hnat : 2281702 ≤ 2 ^ r * (w - 1) := by
            have : 2281701 < 2 ^ r * (w - 1) := by exact_mod_cast hreal
            omega
          have hle : 2 ^ r * (w - 1) ≤ 2 ^ r * w := Nat.mul_le_mul_left _ (by omega)
          omega

/-- **Uniform Non-Dihedral Inner-Degree Floor (`deg T ≥ 524,288`) for EVERY General (Arbitrary
Cross-Ratio!) 4-Head Collinear Attack Across the ENTIRE Interval `[469,762,049, 480,946,858]`
(Direct Over `p₁` & `p₂`!):**
Applies the 2-piece Wronskian schedule `(8,7)` (`r ≤ 16`) and `(10,6)` (`r = 17`) to the best
canonical 3-fiber sub-pencil (`Smin = 335,544,325`), plus `2^18 * 2 = 524,288` for `r ≥ 18`. -/
theorem general_4head_non_dihedral_floor_480M {r w : ℕ} (hw : 2 ≤ w)
    (hwr87 : r ≤ 16 →
      (if w = 2 then (335544325 : ℝ) ^ 2 / (6 * 268435454) + 335544325 / 2
       else (933 / 1000 : ℝ) * 335544325 * ((w : ℝ) - 1)) ≤
      (15 / 71 : ℝ) * 1073741824 * ((w : ℝ) - 1) + 70 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) ^ 2)
    (hwr106 : r = 17 →
      (if w = 2 then (335544325 : ℝ) ^ 2 / (6 * 268435454) + 335544325 / 2
       else (933 / 1000 : ℝ) * 335544325 * ((w : ℝ) - 1)) ≤
      (4 / 19 : ℝ) * 1073741824 * ((w : ℝ) - 1) + 75 * ((2 ^ 17 : ℕ) : ℝ) * ((w : ℝ) - 1) ^ 2) :
    524288 ≤ 2 ^ r * w := by
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  by_cases hr18 : 18 ≤ r
  · have hpow : 2 ^ 18 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr18
    have hmul : 2 ^ 18 * 2 ≤ 2 ^ r * w := Nat.mul_le_mul hpow hw
    omega
  · by_cases hr17 : r = 17
    · subst hr17
      have hb := hwr106 rfl
      by_cases hw2 : w = 2
      · subst hw2; exfalso; norm_num at hb
      · simp only [hw2, ↓reduceIte] at hb
        have hlin : (933 / 1000 : ℝ) * 335544325 - (4 / 19 : ℝ) * 1073741824 ≤
            75 * ((2 ^ 17 : ℕ) : ℝ) * ((w : ℝ) - 1) :=
          (mul_le_mul_iff_of_pos_right hw1).mp (by linarith)
        have hw10 : (9 : ℝ) < w := by norm_num at hlin; linarith
        have hwn : 10 ≤ w := Nat.succ_le_of_lt (by exact_mod_cast hw10)
        have : 2 ^ 17 * 10 ≤ 2 ^ 17 * w := Nat.mul_le_mul_left _ hwn
        omega
    · have hr16 : r ≤ 16 := by omega
      have hb := hwr87 hr16
      by_cases hw2 : w = 2
      · subst hw2
        simp only [↓reduceIte, Nat.cast_ofNat] at hb
        have hpow : ((2 ^ r : ℕ) : ℝ) ≤ ((2 ^ 16 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) hr16
        exfalso; norm_num at hpow hb; linarith
      · simp only [hw2, ↓reduceIte] at hb
        have hlin : (933 / 1000 : ℝ) * 335544325 - (15 / 71 : ℝ) * 1073741824 ≤
            70 * ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) :=
          (mul_le_mul_iff_of_pos_right hw1).mp (by linarith)
        have hreal : (1231656 : ℝ) < ((2 ^ r * (w - 1) : ℕ) : ℝ) := by
          have hcast : ((2 ^ r * (w - 1) : ℕ) : ℝ) = ((2 ^ r : ℕ) : ℝ) * ((w : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one]
          rw [hcast]
          linarith
        have hnat : 1231657 ≤ 2 ^ r * (w - 1) := by
          have : 1231656 < 2 ^ r * (w - 1) := by exact_mod_cast hreal
          omega
        have hle : 2 ^ r * (w - 1) ≤ 2 ^ r * w := Nat.mul_le_mul_left _ (by omega)
        omega

/-- Characteristic headroom for ALL Wronskian rectangles used in this module (`h + k ≤ 16`):
`16 * n * D < 2^62 ≪ p₁ < p₂` (more than 96 bits of headroom on both designated primes!). -/
theorem characteristic_headroom_four_head :
    16 * 1073741824 * 268435454 < 2 ^ 62 ∧
    2 ^ 62 < 365375409332725729550921208179070755120141565953 ∧
    2 ^ 62 < 730750818665451459101842416358141509841924915201 := by
  decide

#print axioms four_canonical_subpencils_factorization
#print axioms four_canonical_subpencils_pointwise
#print axioms four_canonical_subpencils_site_sum
#print axioms four_pencil_average_barriers
#print axioms const_cr_469M_subdegree_and_rank
#print axioms const_cr_469M_divisor_classification
#print axioms const_cr_469M_excess_and_genus
#print axioms const_cr_469M_excluded_signatures
#print axioms general_469M_best_subpencil_bounds
#print axioms kummer_extended_height_floors
#print axioms const_cr_pair_count_floor
#print axioms pair_count_wge3_sharp
#print axioms const_cr_non_dihedral_floor_480M
#print axioms general_4head_non_dihedral_floor_469M
#print axioms general_4head_non_dihedral_floor_480M
#print axioms characteristic_headroom_four_head

end ProximityGap.QuarterFourHeadWronskianPullbacks
