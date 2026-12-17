/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.LamLeungTwoPow
import ArkLib.Data.CodingTheory.ProximityGap.ClassChartBounds

/-!
# Swarm 2026-12-16, lane 17: power-sum fibres on `2`-power roots of unity are governed by
torsion cosets alone (characteristic zero, every class)

`ClassChartBounds.lean` (DISPROOF_LOG O51) bounds the power-sum class fibre
`psumFiber D₀ w t a = {S ⊆ D₀ : |S| = w, p_j(S) = a_j for 1 ≤ j ≤ t}` *conditionally*, through
two named hypotheses: `ASIsolatedBound` (the Aliev–Smyth bound for isolated torsion points of
the fibre variety, constant left abstract) and `CosetFamilyBound`.  No instance was claimed.

This file discharges both in characteristic zero on `2`-power torsion domains, by the in-tree
valued Lam–Leung law `LamLeungTwoPow.windowed_coeff_congr_invariant` alone, and shows that the
Aliev–Smyth input is not needed there: the isolated constant is `1`.

## What is proved (characteristic zero, `ζ` a primitive `2^(m+1)`-th root of unity, `k ≤ m`)

* `window_diff_congr` — if two sets `S, S'` of `2^(m+1)`-th roots of unity have the same power
  sums `p_{2^j}` for `j ≤ k`, then the difference of their indicator functions is constant on
  exponent classes modulo `2^(m-k)`, i.e. on cosets of `μ_{2^(k+1)}`.
* `mem_diff_coset_transfer` — hence a point of `S \ S'` drags its whole `μ_{2^(k+1)}`-coset
  into `S \ S'`: two members of one fibre differ only by exchanging full cosets against
  empty ones.
* `eq_of_no_coset` — two members of one fibre neither of which contains a full
  `μ_{2^(k+1)}`-coset are equal.
* `asIsolatedBound_two_pow` — `ClassChart.ASIsolatedBound D₀ w t (ContainsCoset k) 1` whenever
  `2^k ≤ t`: the isolated part of every class fibre has at most one member.
* `psumFiber_card_le_two_pow` — for **every** class `a` (zero or not),
  `(psumFiber D₀ w t a).card ≤ 2 ^ (D₀.image (· ^ 2^(k+1))).card`.  This extends
  `LamLeungTwoPow.sparse_tower_count` (the zero class) to all classes.
* `cosetFamilyBound_two_pow`, `nonzero_fiber_card_le_two_pow` — the instantiated O51
  decomposition, now with no hypotheses.

## What is not proved

Everything here is a characteristic-zero statement.  Over a finite field the conclusion is
false below the norm band (accidental coincidences of power sums exist; see the probe
`scripts/probes/s16_l17_psum_fibre_accidents.py`), and nothing in this file transfers it to a
prize field.  It moves no benchmark integer.  It records that for the power-sum (monomial
centre) chart the characteristic-zero model has no sporadic torsion points: the fibre is one
torsion-coset family.
-/

namespace S16L17PsumFiber

open Finset

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

/-- The number of members of `S` equal to a given element is the indicator of membership. -/
lemma card_filter_eq_ite (S : Finset F) (a : F) :
    (S.filter (fun y => y = a)).card = if a ∈ S then 1 else 0 := by
  rw [Finset.filter_eq']
  split_ifs <;> simp

/-- **Window rigidity for a pair of sets.**  Equal `2`-power power sums up to `2^k` force the
difference of indicators to be constant on exponent classes modulo `2^(m-k)`. -/
theorem window_diff_congr {m k : ℕ} (hk : k ≤ m) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    {S S' : Finset F} (hS : ∀ z ∈ S, z ^ (2 ^ (m + 1)) = 1)
    (hS' : ∀ z ∈ S', z ^ (2 ^ (m + 1)) = 1)
    (hwin : ∀ j, j ≤ k → ∑ z ∈ S, z ^ (2 ^ j) = ∑ z ∈ S', z ^ (2 ^ j)) :
    ∀ e e', e < 2 ^ (m + 1) → e' < 2 ^ (m + 1) →
      e % 2 ^ (m - k) = e' % 2 ^ (m - k) →
      ((if ζ ^ e ∈ S then (1 : ℚ) else 0) - (if ζ ^ e ∈ S' then 1 else 0))
        = ((if ζ ^ e' ∈ S then (1 : ℚ) else 0) - (if ζ ^ e' ∈ S' then 1 else 0)) := by
  classical
  set c : ℕ → ℚ := fun e =>
    (if ζ ^ e ∈ S then (1 : ℚ) else 0) - (if ζ ^ e ∈ S' then 1 else 0) with hc
  -- the fibre-sum identity at depth 0 for one set
  have hfib : ∀ (T : Finset F), (∀ z ∈ T, z ^ (2 ^ (m + 1)) = 1) → ∀ j : ℕ,
      ∑ z ∈ T, z ^ (2 ^ j)
        = ∑ e ∈ Finset.range (2 ^ (m + 1)),
            (if ζ ^ e ∈ T then (1 : F) else 0) * (ζ ^ e) ^ (2 ^ j) := by
    intro T hT j
    have h := LamLeungTwoPow.contraction_fiber_sum (m := m) (s := 0) (Nat.zero_le m) hζ hT
      (2 ^ j)
    simp only [pow_zero, pow_one, one_mul, Nat.sub_zero] at h
    rw [h]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [card_filter_eq_ite]
    split_ifs <;> simp
  have hcwin : ∀ j, j ≤ k →
      ∑ e ∈ Finset.range (2 ^ (m + 1)), (c e : F) * ζ ^ (2 ^ j * e) = 0 := by
    intro j hj
    have halign : ∀ e ∈ Finset.range (2 ^ (m + 1)),
        (c e : F) * ζ ^ (2 ^ j * e)
          = (if ζ ^ e ∈ S then (1 : F) else 0) * (ζ ^ e) ^ (2 ^ j)
            - (if ζ ^ e ∈ S' then (1 : F) else 0) * (ζ ^ e) ^ (2 ^ j) := by
      intro e _
      have hpow : ζ ^ (2 ^ j * e) = (ζ ^ e) ^ (2 ^ j) := pow_mul' ζ (2 ^ j) e
      simp only [hc]
      rw [hpow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl halign, Finset.sum_sub_distrib, ← hfib S hS j, ← hfib S' hS' j,
      hwin j hj, sub_self]
  have hinv := LamLeungTwoPow.windowed_coeff_congr_invariant (k := k) (m := m) hk hζ c hcwin
  intro e e' he he' hmod
  exact hinv e e' he he' hmod

/-- **Coset transfer.**  If `S, S'` share the `2`-power window up to `2^k`, a point of
`S \ S'` drags its whole `μ_{2^(k+1)}`-coset into `S \ S'`. -/
theorem mem_diff_coset_transfer {m k : ℕ} (hk : k ≤ m) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    {S S' : Finset F} (hS : ∀ z ∈ S, z ^ (2 ^ (m + 1)) = 1)
    (hS' : ∀ z ∈ S', z ^ (2 ^ (m + 1)) = 1)
    (hwin : ∀ j, j ≤ k → ∑ z ∈ S, z ^ (2 ^ j) = ∑ z ∈ S', z ^ (2 ^ j))
    {x : F} (hxS : x ∈ S) (hxS' : x ∉ S') {h : F} (hh : h ^ (2 ^ (k + 1)) = 1) :
    h * x ∈ S ∧ h * x ∉ S' := by
  classical
  have hrig := window_diff_congr hk hζ hS hS' hwin
  have hωk : IsPrimitiveRoot (ζ ^ (2 ^ (m - k))) (2 ^ (k + 1)) := by
    refine hζ.pow (pow_pos two_pos _) ?_
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨i, _, hig⟩ := hωk.eq_pow_of_pow_eq_one hh
  obtain ⟨e, he, hex⟩ := hζ.eq_pow_of_pow_eq_one (hS x hxS)
  set e2 := (e + i * 2 ^ (m - k)) % 2 ^ (m + 1) with he2
  have he2lt : e2 < 2 ^ (m + 1) := Nat.mod_lt _ (pow_pos two_pos _)
  have hhx : h * x = ζ ^ e2 := by
    rw [← hig, ← hex, ← pow_mul, ← pow_add]
    rw [show 2 ^ (m - k) * i + e = e + i * 2 ^ (m - k) from by ring]
    conv_lhs => rw [← Nat.div_add_mod (e + i * 2 ^ (m - k)) (2 ^ (m + 1))]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, he2]
  have hdvd : (2 : ℕ) ^ (m - k) ∣ 2 ^ (m + 1) := pow_dvd_pow 2 (by omega)
  have hres : e2 % 2 ^ (m - k) = e % 2 ^ (m - k) := by
    rw [he2, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_right]
  have hd := hrig e2 e he2lt he hres
  rw [hex, ← hhx] at hd
  rw [if_pos hxS, if_neg hxS'] at hd
  by_cases h1 : h * x ∈ S <;> by_cases h2 : h * x ∈ S'
  · rw [if_pos h1, if_pos h2] at hd; norm_num at hd
  · exact ⟨h1, h2⟩
  · rw [if_neg h1, if_pos h2] at hd; norm_num at hd
  · rw [if_neg h1, if_neg h2] at hd; norm_num at hd

/-- `S` contains a full coset of `μ_{2^(k+1)}`: the structural predicate of a
positive-dimensional torsion-coset family in the power-sum fibre variety. -/
def ContainsCoset (k : ℕ) (S : Finset F) : Prop :=
  ∃ x ∈ S, ∀ h : F, h ^ (2 ^ (k + 1)) = 1 → h * x ∈ S

/-- **No two isolated members.**  Two sets with the same `2`-power window, neither containing
a full `μ_{2^(k+1)}`-coset, coincide. -/
theorem eq_of_no_coset {m k : ℕ} (hk : k ≤ m) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    {S S' : Finset F} (hS : ∀ z ∈ S, z ^ (2 ^ (m + 1)) = 1)
    (hS' : ∀ z ∈ S', z ^ (2 ^ (m + 1)) = 1)
    (hwin : ∀ j, j ≤ k → ∑ z ∈ S, z ^ (2 ^ j) = ∑ z ∈ S', z ^ (2 ^ j))
    (hnc : ¬ ContainsCoset k S) (hnc' : ¬ ContainsCoset k S') : S = S' := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hx'
    exact hnc ⟨x, hx, fun h hh =>
      (mem_diff_coset_transfer hk hζ hS hS' hwin hx hx' hh).1⟩
  · intro hx
    by_contra hx'
    exact hnc' ⟨x, hx, fun h hh =>
      (mem_diff_coset_transfer hk hζ hS' hS (fun j hj => (hwin j hj).symm) hx hx' hh).1⟩

/-- Members of a class fibre share the `2`-power window up to `2^k` once `2^k ≤ t`. -/
lemma window_of_mem_psumFiber {D₀ : Finset F} {w t k : ℕ} (ht : 2 ^ k ≤ t) {a : ℕ → F}
    {S S' : Finset F} (hS : S ∈ ClassChart.psumFiber D₀ w t a)
    (hS' : S' ∈ ClassChart.psumFiber D₀ w t a) :
    ∀ j, j ≤ k → ∑ z ∈ S, z ^ (2 ^ j) = ∑ z ∈ S', z ^ (2 ^ j) := by
  intro j hj
  have hmem : 2 ^ j ∈ Finset.Icc 1 t :=
    Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, le_trans (Nat.pow_le_pow_right two_pos hj) ht⟩
  rw [(ClassChart.mem_psumFiber.mp hS).2.2 _ hmem, (ClassChart.mem_psumFiber.mp hS').2.2 _ hmem]

/-- **The Aliev–Smyth named hypothesis of `ClassChartBounds`, discharged in characteristic
zero on `2`-power torsion with constant `1`.**  No toric geometry is used. -/
theorem asIsolatedBound_two_pow {m k t w : ℕ} (hk : k ≤ m) (ht : 2 ^ k ≤ t) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    {D₀ : Finset F} (hD₀ : ∀ x ∈ D₀, x ^ (2 ^ (m + 1)) = 1) :
    @ClassChart.ASIsolatedBound F _ _ D₀ w t (ContainsCoset k) (Classical.decPred _) 1 := by
  classical
  intro a _
  refine Finset.card_le_one.mpr fun S hS S' hS' => ?_
  obtain ⟨hSf, hSnc⟩ := Finset.mem_filter.mp hS
  obtain ⟨hS'f, hS'nc⟩ := Finset.mem_filter.mp hS'
  have hsub := (ClassChart.mem_psumFiber.mp hSf).1
  have hsub' := (ClassChart.mem_psumFiber.mp hS'f).1
  exact eq_of_no_coset hk hζ (fun z hz => hD₀ z (hsub hz)) (fun z hz => hD₀ z (hsub' hz))
    (window_of_mem_psumFiber ht hSf hS'f) hSnc hS'nc

/-- **Every class fibre is one torsion-coset family.**  For every class `a`, zero or not, the
power-sum fibre over a set of `2^(m+1)`-th roots of unity has at most
`2 ^ #(μ_{2^(k+1)}-classes of D₀)` members when `2^k ≤ t`.  Extends
`LamLeungTwoPow.sparse_tower_count` from the zero class to all classes. -/
theorem psumFiber_card_le_two_pow {m k t : ℕ} (hk : k ≤ m) (ht : 2 ^ k ≤ t) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    {D₀ : Finset F} (hD₀ : ∀ x ∈ D₀, x ^ (2 ^ (m + 1)) = 1) (w : ℕ) (a : ℕ → F) :
    (ClassChart.psumFiber D₀ w t a).card ≤ 2 ^ (D₀.image (· ^ (2 ^ (k + 1)))).card := by
  classical
  -- record the classes on which a member is full
  set Φ : Finset F → Finset F := fun S =>
    (D₀.image (· ^ (2 ^ (k + 1)))).filter
      (fun y => ∀ x ∈ D₀, x ^ (2 ^ (k + 1)) = y → x ∈ S) with hΦ
  have hmaps : ∀ S ∈ ClassChart.psumFiber D₀ w t a,
      Φ S ∈ (D₀.image (· ^ (2 ^ (k + 1)))).powerset := by
    intro S _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hinj : ∀ S ∈ ClassChart.psumFiber D₀ w t a, ∀ S' ∈ ClassChart.psumFiber D₀ w t a,
      Φ S = Φ S' → S = S' := by
    intro S hS S' hS' hΦeq
    have hsub := (ClassChart.mem_psumFiber.mp hS).1
    have hsub' := (ClassChart.mem_psumFiber.mp hS').1
    have hμ : ∀ z ∈ S, z ^ (2 ^ (m + 1)) = 1 := fun z hz => hD₀ z (hsub hz)
    have hμ' : ∀ z ∈ S', z ^ (2 ^ (m + 1)) = 1 := fun z hz => hD₀ z (hsub' hz)
    have hwin := window_of_mem_psumFiber ht hS hS'
    -- a point of one set outside the other puts its class in exactly one of the two records
    have key : ∀ (T T' : Finset F), T ⊆ D₀ → (∀ z ∈ T, z ^ (2 ^ (m + 1)) = 1) →
        (∀ z ∈ T', z ^ (2 ^ (m + 1)) = 1) →
        (∀ j, j ≤ k → ∑ z ∈ T, z ^ (2 ^ j) = ∑ z ∈ T', z ^ (2 ^ j)) →
        Φ T = Φ T' → ∀ x ∈ T, x ∈ T' := by
      intro T T' hTsub hT hT' hw hΦTT x hx
      by_contra hx'
      have hx0 : x ≠ 0 := by
        rintro rfl
        have := hT 0 hx
        simp at this
      have hmemΦ : x ^ (2 ^ (k + 1)) ∈ Φ T := by
        simp only [hΦ, Finset.mem_filter, Finset.mem_image]
        refine ⟨⟨x, hTsub hx, rfl⟩, fun x' _ hx'pow => ?_⟩
        have hh : (x' / x) ^ (2 ^ (k + 1)) = 1 := by
          rw [div_pow, hx'pow]
          exact div_self (pow_ne_zero _ hx0)
        have := (mem_diff_coset_transfer hk hζ hT hT' hw hx hx' hh).1
        rwa [div_mul_cancel₀ _ hx0] at this
      rw [hΦTT] at hmemΦ
      simp only [hΦ, Finset.mem_filter, Finset.mem_image] at hmemΦ
      exact hx' (hmemΦ.2 x (hTsub hx) rfl)
    ext x
    exact ⟨key S S' hsub hμ hμ' hwin hΦeq x,
      key S' S hsub' hμ' hμ (fun j hj => (hwin j hj).symm) hΦeq.symm x⟩
  calc (ClassChart.psumFiber D₀ w t a).card
      ≤ ((D₀.image (· ^ (2 ^ (k + 1)))).powerset).card :=
        Finset.card_le_card_of_injOn Φ hmaps hinj
    _ = 2 ^ (D₀.image (· ^ (2 ^ (k + 1)))).card := Finset.card_powerset _

/-- The coset-family named hypothesis, discharged with the class-count budget. -/
theorem cosetFamilyBound_two_pow {m k t w : ℕ} (hk : k ≤ m) (ht : 2 ^ k ≤ t) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    {D₀ : Finset F} (hD₀ : ∀ x ∈ D₀, x ^ (2 ^ (m + 1)) = 1) :
    @ClassChart.CosetFamilyBound F _ _ D₀ w t (ContainsCoset k) (Classical.decPred _)
      (2 ^ (D₀.image (· ^ (2 ^ (k + 1)))).card) := by
  classical
  intro a _
  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _))
    (psumFiber_card_le_two_pow hk ht hζ hD₀ w a)

/-- The O51 decomposition `nonzero_fiber_card_le`, instantiated with no hypotheses left
(characteristic zero, `2`-power torsion). -/
theorem nonzero_fiber_card_le_two_pow {m k t w : ℕ} (hk : k ≤ m) (ht : 2 ^ k ≤ t) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    {D₀ : Finset F} (hD₀ : ∀ x ∈ D₀, x ^ (2 ^ (m + 1)) = 1)
    {a : ℕ → F} (ha : ∃ j ∈ Finset.Icc 1 t, a j ≠ 0) :
    (ClassChart.psumFiber D₀ w t a).card
      ≤ 1 + 2 ^ (D₀.image (· ^ (2 ^ (k + 1)))).card := by
  classical
  exact @ClassChart.nonzero_fiber_card_le F _ _ (ContainsCoset k) (Classical.decPred _)
    D₀ w t 1 _ (asIsolatedBound_two_pow hk ht hζ hD₀) (cosetFamilyBound_two_pow hk ht hζ hD₀)
    a ha

end S16L17PsumFiber

/-! ## Axiom audit -/
#print axioms S16L17PsumFiber.window_diff_congr
#print axioms S16L17PsumFiber.mem_diff_coset_transfer
#print axioms S16L17PsumFiber.eq_of_no_coset
#print axioms S16L17PsumFiber.asIsolatedBound_two_pow
#print axioms S16L17PsumFiber.psumFiber_card_le_two_pow
#print axioms S16L17PsumFiber.cosetFamilyBound_two_pow
#print axioms S16L17PsumFiber.nonzero_fiber_card_le_two_pow
