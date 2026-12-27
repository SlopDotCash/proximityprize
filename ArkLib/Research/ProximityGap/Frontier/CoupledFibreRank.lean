/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.FibreDifferenceRank

/-!
# Strengthened quotient-rank list bound (`PQ`) using low-rank fibres

Formalizes the sharpened common-zero cap from
`docs/research/proximity-gap/coupled-half-fibres.md` (§ "Eliminating the other rational ranks")
on top of `FibreDifferenceRank`:

If `U ≤ F[X]` consists of polynomials of degree `≤ D`, satisfies `HasRatRankLE U h R`, has
`Module.finrank F U = a * R + b + 1` with `b ≥ 1` (hence valid for every `R ≥ 2` when `i % R ≠ 0`),
and admits `q ≥ 2` pairwise disjoint size-`h` subsets of the domain `α` on each of which `U`
has evaluation rank at most `1`, then the number `c` of common zeros of `U` in `α` satisfies:

  `c ≤ q * (D - (a + 1) * h) / (q - 1)`.

Note that the proof actually applies for every `R ≥ 2` (not only `R ≥ 3`) whenever `b ≥ 1`, and
requires no group structure on the `q` subsets (only pairwise disjointness of size-`h` blocks).

Plugging this sharpened cap `cmaxQ n? D h R q i` into the successive-hits induction yields the
monotone bound `card_le_PQ_of_hasRatRankLE`, strictly improving `PR` at every `i % R ≠ 0` step
whenever `q * (D - (i / R + 1) * h) / (q - 1) < D - h * (i / R)` (e.g., at `N = 128`, `a = 50`,
`q = 78`, it saves `0.83 h` per step).

Note: as in `FibreDifferenceRank`, this bounds any list contained in a rational rank-`≤ R` flat
with `q` rank-`≤ 1` blocks; discharging a global rank-collapse cover hypothesis to move
`RankReview.listAnswer` remains open.
-/

set_option autoImplicit false

namespace ProximityGap.CoupledFibreRank

open Polynomial Finset ProximityGap.FibreDifferenceRank
open scoped BigOperators

section Definitions

/-- Evaluation rank of a polynomial subspace `U` on a finite set of sites `S` is at most `1`:
any two polynomials in `U` are linearly dependent on `S`. -/
def RankOneOn {F : Type*} [Field F] (U : Submodule F F[X]) (S : Finset F) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, ∃ α β : F, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ x ∈ S, α * p.eval x + β * q.eval x = 0

lemma RankOneOn.mono_submodule {F : Type*} [Field F] {U V : Submodule F F[X]} {S : Finset F}
    (hUV : U ≤ V) (hV : RankOneOn V S) : RankOneOn U S :=
  fun p hp q hq => hV p (hUV hp) q (hUV hq)

/-- Sharpened common-zero cap at affine dimension step `i + 1` (`a = i / R`, `b = i % R`). -/
def cmaxQ (D h R q i : ℕ) : ℕ :=
  if 2 ≤ q ∧ i % R ≠ 0 then
    min (D - h * (i / R)) (q * (D - (i / R + 1) * h) / (q - 1))
  else
    D - h * (i / R)

lemma cmaxQ_le_std (D h R q i : ℕ) : cmaxQ D h R q i ≤ D - h * (i / R) := by
  unfold cmaxQ
  split_ifs
  · exact Nat.min_le_left _ _
  · exact le_rfl

/-- Sharpened quotient-rank list bound `PQ`. -/
def PQ (n A D h R q r : ℕ) : ℚ :=
  ∏ j ∈ range r,
    ((n - cmaxQ D h R q j : ℕ) : ℚ) / ((A - cmaxQ D h R q j : ℕ) : ℚ)

lemma PQ_zero (n A D h R q : ℕ) : PQ n A D h R q 0 = 1 := by
  simp [PQ]

lemma PQ_succ (n A D h R q r : ℕ) :
    PQ n A D h R q (r + 1) =
      PQ n A D h R q r *
        (((n - cmaxQ D h R q r : ℕ) : ℚ) / ((A - cmaxQ D h R q r : ℕ) : ℚ)) := by
  simp only [PQ, prod_range_succ]

lemma PQ_factor_one_le {n A D h R q j : ℕ} (hDA : D < A) (hAn : A ≤ n) :
    (1 : ℚ) ≤ ((n - cmaxQ D h R q j : ℕ) : ℚ) / ((A - cmaxQ D h R q j : ℕ) : ℚ) := by
  have hle : cmaxQ D h R q j ≤ D := (cmaxQ_le_std D h R q j).trans (Nat.sub_le _ _)
  have hden : (0 : ℚ) < ((A - cmaxQ D h R q j : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < A - cmaxQ D h R q j by omega)
  rw [le_div_iff₀ hden, one_mul]
  exact_mod_cast (show A - cmaxQ D h R q j ≤ n - cmaxQ D h R q j by omega)

lemma PQ_one_le {n A D h R q r : ℕ} (hDA : D < A) (hAn : A ≤ n) :
    (1 : ℚ) ≤ PQ n A D h R q r := by
  induction r with
  | zero => simp [PQ_zero]
  | succ r ih =>
    rw [PQ_succ]
    exact one_le_mul_of_one_le_of_one_le ih (PQ_factor_one_le hDA hAn)

lemma PQ_mono {n A D h R q r₁ r₂ : ℕ} (hDA : D < A) (hAn : A ≤ n) (hr : r₁ ≤ r₂) :
    PQ n A D h R q r₁ ≤ PQ n A D h R q r₂ := by
  induction hr with
  | refl => exact le_rfl
  | step _ ih =>
    rw [PQ_succ]
    exact ih.trans (le_mul_of_one_le_right
      (le_trans zero_le_one (PQ_one_le hDA hAn))
      (PQ_factor_one_le hDA hAn))

/-- `PQ` is termwise at most `PR` on the entire feasible dimension range `r ≤ R * (D / h + 1)`. -/
theorem PQ_le_PR {n A D h R q r : ℕ} (hR : 0 < R) (hDA : D < A) (hAn : A ≤ n)
    (hr : r ≤ R * (D / h + 1)) :
    PQ n A D h R q r ≤ PR n A D h R r := by
  have hstep : ∀ j < r,
      ((n - cmaxQ D h R q j : ℕ) : ℚ) / ((A - cmaxQ D h R q j : ℕ) : ℚ) ≤
        ((n - D + h * (j / R) : ℕ) : ℚ) / ((A - D + h * (j / R) : ℕ) : ℚ) := by
    intro j hj
    have hsub : h * (j / R) ≤ D := by
      have hj1 : j / R < D / h + 1 := by
        have hm1 : R * (j / R) ≤ j := Nat.mul_div_le j R
        have hlt : R * (j / R) < R * (D / h + 1) := by omega
        exact Nat.lt_of_mul_lt_mul_left hlt
      exact (Nat.mul_le_mul_left h (Nat.lt_succ_iff.mp hj1)).trans (Nat.mul_div_le D h)
    have hc_le : cmaxQ D h R q j ≤ D - h * (j / R) := cmaxQ_le_std D h R q j
    have hle_D : D - h * (j / R) ≤ D := Nat.sub_le _ _
    have hden1 : (0 : ℚ) < ((A - cmaxQ D h R q j : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < A - cmaxQ D h R q j by omega)
    have hden2 : (0 : ℚ) < ((A - D + h * (j / R) : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < A - D + h * (j / R) by omega)
    have hn_eq : n - (D - h * (j / R)) = n - D + h * (j / R) := by omega
    have hA_eq : A - (D - h * (j / R)) = A - D + h * (j / R) := by omega
    rw [← hn_eq, ← hA_eq]
    rw [← hA_eq] at hden2
    rw [div_le_div_iff₀ hden1 hden2]
    have hnat : (n - cmaxQ D h R q j) * (A - (D - h * (j / R))) ≤
        (n - (D - h * (j / R))) * (A - cmaxQ D h R q j) := by
      have hid : (n - cmaxQ D h R q j) * (A - (D - h * (j / R))) +
          (n - A) * (D - h * (j / R) - cmaxQ D h R q j) =
          (n - (D - h * (j / R))) * (A - cmaxQ D h R q j) := by
        zify [show cmaxQ D h R q j ≤ n by omega, show D - h * (j / R) ≤ n by omega,
              show cmaxQ D h R q j ≤ A by omega, show D - h * (j / R) ≤ A by omega,
              hc_le, hAn]
        ring
      omega
    exact_mod_cast hnat
  clear hR
  induction r with
  | zero => simp [PQ_zero, PR_zero]
  | succ r ih =>
    rw [PQ_succ, PR_succ]
    exact mul_le_mul (ih (Nat.le_of_succ_le hr) (fun j hj => hstep j (Nat.lt_succ_of_lt hj)))
      (hstep r (Nat.lt_succ_self r))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (le_trans zero_le_one (PR_one_le hDA hAn))

end Definitions

section Shortening

variable {F : Type*} [Field F]

/-- Monic nodal locator polynomial `∏ x ∈ S, (X - C x)`. -/
private noncomputable def nodal (S : Finset F) : F[X] :=
  open scoped Classical in ∏ x ∈ S, (X - C x)

private lemma nodal_monic (S : Finset F) : (nodal S).Monic := by
  classical
  exact Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)

private lemma nodal_natDegree (S : Finset F) : (nodal S).natDegree = S.card := by
  classical
  unfold nodal
  rw [natDegree_prod _ _ (fun x _ => (monic_X_sub_C x).ne_zero)]
  simp

private lemma nodal_eval_ne_zero {S : Finset F} {x : F} (hx : x ∉ S) : (nodal S).eval x ≠ 0 := by
  classical
  simp only [nodal, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr (fun y hy => sub_ne_zero.mpr (fun he => hx (he ▸ hy)))

private lemma nodal_dvd_of_eval_eq_zero {S : Finset F} {p : F[X]}
    (h : ∀ x ∈ S, p.eval x = 0) : nodal S ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nodal]
  | insert a s ha ih =>
    obtain ⟨q, rfl⟩ := ih (fun x hx => h x (mem_insert_of_mem hx))
    have hpa : (nodal s).eval a * q.eval a = 0 := by
      simpa [eval_mul] using h a (mem_insert_self a s)
    have hqa : q.eval a = 0 := (mul_eq_zero.mp hpa).resolve_left (nodal_eval_ne_zero ha)
    obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hqa
    refine ⟨r, ?_⟩
    simp only [nodal, prod_insert ha]
    ring

/-- **Key `coupled-half-fibres` shortening lemma:**
if `U ≤ F[X]` has degree `≤ D`, `HasRatRankLE U h R`, `finrank F U = i + 1` with `i % R ≠ 0`,
and `q ≥ 2` pairwise disjoint size-`h` sets `fib k` on each of which `RankOneOn U (fib k)`,
then any finite set `S` of common zeros of `U` satisfies
`S.card ≤ q * (D - (i / R + 1) * h) / (q - 1)`. -/
theorem commonZeros_le_of_rank_one_fibres {U : Submodule F F[X]} {D h R q i : ℕ}
    (hh : 0 < h) (hq : 2 ≤ q) (hb : i % R ≠ 0)
    (hdeg : ∀ p ∈ U, p.natDegree ≤ D)
    (hrat : HasRatRankLE U h R)
    (hdim : Module.finrank F U = i + 1)
    (fib : Fin q → Finset F)
    (hfib_card : ∀ k, (fib k).card = h)
    (hfib_disj : Pairwise fun k₁ k₂ => Disjoint (fib k₁) (fib k₂))
    (hfib_rk : ∀ k, RankOneOn U (fib k))
    (S : Finset F) (hS : ∀ p ∈ U, ∀ x ∈ S, p.eval x = 0) :
    S.card ≤ q * (D - (i / R + 1) * h) / (q - 1) := by
  classical
  let a : ℕ := i / R
  let c : ℕ := S.card
  -- Case 1: c ≤ D - (a + 1) * h. Trivial since q / (q - 1) ≥ 1.
  by_cases hE : (a + 1) * h ≤ D - c
  · have hah_pos : 0 < (a + 1) * h := Nat.mul_pos (Nat.succ_pos a) hh
    have hle1 : c ≤ D - (a + 1) * h := by omega
    have hmul : (q - 1) * c ≤ q * (D - (a + 1) * h) :=
      Nat.mul_le_mul (Nat.sub_le q 1) hle1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
  -- Case 2: E := D - c < (a + 1) * h.
  -- Divide out Z = nodal S; get U' of finrank i + 1, deg ≤ E, HasRatRankLE U' h R.
  let Z : F[X] := nodal S
  have hZ_ne : Z ≠ 0 := (nodal_monic S).ne_zero
  have hZ_deg : Z.natDegree = c := nodal_natDegree S
  let U' : Submodule F F[X] :=
    { carrier := {p | Z * p ∈ U}
      add_mem' := fun {x y} hx hy => by
        change Z * (x + y) ∈ U; rw [mul_add]; exact U.add_mem hx hy
      zero_mem' := by simp only [Set.mem_ofPred_eq, mul_zero]; exact U.zero_mem
      smul_mem' := fun r p hp => by
        change Z * (r • p) ∈ U; rw [mul_smul_comm]; exact U.smul_mem r hp }
  have hZ_dvd : ∀ p ∈ U, Z ∣ p := fun p hp => nodal_dvd_of_eval_eq_zero (hS p hp)
  let ψ : U' →ₗ[F] U :=
    { toFun := fun p => ⟨Z * p.val, p.property⟩
      map_add' := fun p q => by apply Subtype.ext; dsimp; ring
      map_smul' := fun r p => by apply Subtype.ext; dsimp; rw [mul_smul_comm] }
  have hfin_eq : Module.finrank F U' = i + 1 := by
    rw [← hdim]
    refine (LinearEquiv.ofBijective ψ ⟨?_, ?_⟩).finrank_eq
    · intro p q heq; apply Subtype.ext; exact mul_left_cancel₀ hZ_ne (congrArg Subtype.val heq)
    · rintro ⟨p, hp⟩; obtain ⟨q0, rfl⟩ := hZ_dvd p hp; exact ⟨⟨q0, hp⟩, rfl⟩
  let E : ℕ := D - c
  have hU'_deg : ∀ p ∈ U', p.natDegree ≤ E := by
    intro p hp
    by_cases hp0 : p = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    · have hle : (Z * p).natDegree ≤ D := hdeg (Z * p) hp
      rw [natDegree_mul hZ_ne hp0, hZ_deg] at hle
      omega
  have hU'_rat : HasRatRankLE U' h R := hasRatRankLE_div_factor hZ_ne hrat
  -- Obtain distinct degrees Dset of cardinality i + 1 inside U'.
  obtain ⟨Dset, hDcard, hDmem⟩ := exists_distinct_natDegree_mem hU'_deg
  rw [hfin_eq] at hDcard
  let reds : Finset ℕ := Dset.image (· % h)
  have hred_le : reds.card ≤ R := by
    by_contra hgt
    push Not at hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show R + 1 ≤ reds.card by omega)
    let e : Fin (R + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    have hex : ∀ j : Fin (R + 1), ∃ p ∈ U', p ≠ 0 ∧ p.natDegree % h = (e j).val := by
      intro j
      obtain ⟨d, hdD, hmod⟩ := mem_image.mp (hTsub (e j).property)
      obtain ⟨p, hpU, hpne, hpdeg⟩ := hDmem d hdD
      exact ⟨p, hpU, hpne, hpdeg.symm ▸ hmod⟩
    choose bfun hbU hbne hbmod using hex
    have hinj : Function.Injective (fun j => (bfun j).natDegree % h) := by
      intro x y hxy; apply e.injective; apply Subtype.ext; dsimp only at hxy
      rw [← hbmod x, ← hbmod y]; exact hxy
    obtain ⟨qvec, hqne, hsum⟩ := hU'_rat bfun hbU
    exact no_relation_of_mod_natDegree_inj hh bfun hbne hinj qvec hqne hsum
  -- Every residue class has at most a + 1 elements since E < (a + 1) * h.
  have hfib_le : ∀ r ∈ reds, (Dset.filter (fun d => d % h = r)).card ≤ a + 1 := by
    intro r _
    let φ : ℕ → ℕ := fun d => d / h
    have hinj : Set.InjOn φ (Dset.filter (fun d => d % h = r) : Set ℕ) := by
      intro d₁ h₁ d₂ h₂ heq
      have m₁ := (mem_filter.mp h₁).2
      have m₂ := (mem_filter.mp h₂).2
      have h1 := Nat.div_add_mod d₁ h
      have h2 := Nat.div_add_mod d₂ h
      dsimp [φ] at heq
      rw [← h1, ← h2, heq, m₁, m₂]
    have hsub : (Dset.filter (fun d => d % h = r)).image φ ⊆ range (a + 1) := by
      intro t ht
      obtain ⟨d, hd, rfl⟩ := mem_image.mp ht
      obtain ⟨p, hpU, _, hpdeg⟩ := hDmem d (mem_filter.mp hd).1
      have hdE : d ≤ E := hpdeg ▸ hU'_deg p hpU
      have hlt : d / h < a + 1 := by
        have := Nat.mul_div_le d h
        by_contra hge
        push Not at hge
        nlinarith
      exact mem_range.mpr hlt
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
    exact hc
  -- Since i + 1 = a * R + (i % R) + 1 ≥ a * R + 2, at least two residues have size a + 1!
  let full : Finset ℕ := reds.filter (fun r => (Dset.filter (fun d => d % h = r)).card = a + 1)
  have hfull_ge2 : 2 ≤ full.card := by
    by_contra hlt2
    push Not at hlt2
    have hsum_eq : Dset.card = ∑ r ∈ reds, (Dset.filter (fun d => d % h = r)).card :=
      Finset.card_eq_sum_card_image (· % h) Dset
    have hrest : ∑ r ∈ reds \ full, (Dset.filter (fun d => d % h = r)).card ≤
        (reds \ full).card * a := by
      calc
        ∑ r ∈ reds \ full, (Dset.filter (fun d => d % h = r)).card
            ≤ ∑ _r ∈ reds \ full, a := Finset.sum_le_sum fun r hr => by
              have hred : r ∈ reds := (mem_sdiff.mp hr).1
              have hnf : r ∉ full := (mem_sdiff.mp hr).2
              have hle := hfib_le r hred
              have hne : (Dset.filter (fun d => d % h = r)).card ≠ a + 1 :=
                fun he => hnf (mem_filter.mpr ⟨hred, he⟩)
              omega
        _ = (reds \ full).card * a := by simp
    have hfull_sum : ∑ r ∈ full, (Dset.filter (fun d => d % h = r)).card = full.card * (a + 1) := by
      calc
        ∑ r ∈ full, (Dset.filter (fun d => d % h = r)).card
            = ∑ _r ∈ full, (a + 1) := Finset.sum_congr rfl fun r hr => (mem_filter.mp hr).2
        _ = full.card * (a + 1) := by simp
    have hsplit : ∑ r ∈ reds, (Dset.filter (fun d => d % h = r)).card =
        (∑ r ∈ full, (Dset.filter (fun d => d % h = r)).card) +
        ∑ r ∈ reds \ full, (Dset.filter (fun d => d % h = r)).card := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (filter_subset _ _)]
    have hcard_split : full.card + (reds \ full).card = reds.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (filter_subset _ _)]
    have hdiv_mod : R * a + i % R = i := Nat.div_add_mod i R
    have hub : i + 1 ≤ a * R + 1 := by
      rw [hDcard.symm, hsum_eq, hsplit, hfull_sum]
      nlinarith
    have hbpos : 1 ≤ i % R := Nat.pos_of_ne_zero hb
    nlinarith
  -- Pick two distinct full residues r₁ ≠ r₂ and their lowest-degree members p₁, p₂ ∈ U'.
  obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp (show 1 < full.card by omega)
  have low_deg_of_full : ∀ r ∈ full, ∃ p ∈ U', p ≠ 0 ∧ p.natDegree ≤ E - a * h ∧
      p.natDegree % h = r := by
    intro r hr
    let Fr := Dset.filter (fun d => d % h = r)
    have hFcard : Fr.card = a + 1 := (mem_filter.mp hr).2
    have hmem_F : ∀ d ∈ Fr, d / h ∈ range (a + 1) := by
      intro d hd
      obtain ⟨p, hpU, _, hpdeg⟩ := hDmem d (mem_filter.mp hd).1
      have hdE : d ≤ E := hpdeg ▸ hU'_deg p hpU
      have hlt : d / h < a + 1 := by
        have h1 : h * (d / h) ≤ d := Nat.mul_div_le d h
        have h2 : h * (d / h) < h * (a + 1) := by
          have : (a + 1) * h = h * (a + 1) := mul_comm _ _
          omega
        exact Nat.lt_of_mul_lt_mul_left h2
      exact mem_range.mpr hlt
    have hinj_div : Set.InjOn (· / h) (Fr : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have mx := (mem_filter.mp hx).2
      have my := (mem_filter.mp hy).2
      rw [← Nat.div_add_mod x h, ← Nat.div_add_mod y h, hxy, mx, my]
    have himg_eq : Fr.image (· / h) = range (a + 1) :=
      Finset.eq_of_subset_of_card_le
        (fun t ht => let ⟨d, hd, he⟩ := mem_image.mp ht; he ▸ hmem_F d hd)
        (by rw [Finset.card_image_of_injOn hinj_div, Finset.card_range, hFcard])
    have h0_mem : 0 ∈ Fr.image (· / h) := himg_eq ▸ mem_range.mpr (Nat.succ_pos a)
    have ha_mem : a ∈ Fr.image (· / h) := himg_eq ▸ mem_range.mpr (Nat.lt_succ_self a)
    obtain ⟨d0, hd0, hd0q⟩ := mem_image.mp h0_mem
    obtain ⟨da, hda, hdaq⟩ := mem_image.mp ha_mem
    have hd0_eq : d0 = r := by
      have := Nat.div_add_mod d0 h; rw [hd0q, mul_zero, zero_add, (mem_filter.mp hd0).2] at this
      exact this.symm
    have hda_eq : da = h * a + r := by
      have := Nat.div_add_mod da h; rw [hdaq, (mem_filter.mp hda).2] at this
      exact this.symm
    obtain ⟨pa, hpaU, _, hpadeg⟩ := hDmem da (mem_filter.mp hda).1
    have hda_le : da ≤ E := hpadeg ▸ hU'_deg pa hpaU
    have hr_le : r ≤ E - a * h := by
      rw [hda_eq, mul_comm h a] at hda_le
      omega
    have hr_lt : r < h := by
      rw [← hd0_eq]
      exact (Nat.div_eq_zero_iff.mp hd0q).resolve_left hh.ne'
    obtain ⟨p, hpU, hpne, hpdeg⟩ := hDmem d0 (mem_filter.mp hd0).1
    exact ⟨p, hpU, hpne, by rw [hpdeg, hd0_eq]; exact hr_le,
      by rw [hpdeg, hd0_eq]; exact Nat.mod_eq_of_lt hr_lt⟩
  obtain ⟨p₁, hp₁U, hp₁ne, hp₁deg, hp₁mod⟩ := low_deg_of_full r₁ hr₁
  obtain ⟨p₂, hp₂U, hp₂ne, hp₂deg, hp₂mod⟩ := low_deg_of_full r₂ hr₂
  have hp_deg_ne : p₁.natDegree ≠ p₂.natDegree := fun he => hrne (by rw [← hp₁mod, ← hp₂mod, he])
  -- On every fibre k, surviving sites (fib k \ S) number at most E - a * h.
  have hsurv_le : ∀ k : Fin q, (fib k \ S).card ≤ E - a * h := by
    intro k
    obtain ⟨α, β, hne, hrel⟩ := hfib_rk k (Z * p₁) hp₁U (Z * p₂) hp₂U
    let g : F[X] := C α * p₁ + C β * p₂
    have hg_ne : g ≠ 0 := by
      intro h0
      have hterm_ne : ∀ (c0 : F) (p : F[X]), c0 ≠ 0 → p ≠ 0 → (C c0 * p) ≠ 0 :=
        fun c0 p hc hp => mul_ne_zero (C_ne_zero.mpr hc) hp
      have hterm_deg : ∀ (c0 : F) (p : F[X]), c0 ≠ 0 → p ≠ 0 →
          (C c0 * p).natDegree = p.natDegree := fun c0 p hc _ => by
        rw [natDegree_C_mul hc]
      by_cases hα : α = 0
      · have hβ : β ≠ 0 := hne.resolve_left (by simp [hα])
        simp [g, hα] at h0
        exact hterm_ne β p₂ hβ hp₂ne (by simp [h0])
      · by_cases hβ : β = 0
        · simp [g, hβ] at h0
          exact hterm_ne α p₁ hα hp₁ne (by simp [h0])
        · have heq : C α * p₁ = -(C β * p₂) := eq_neg_of_add_eq_zero_left h0
          have := congrArg Polynomial.natDegree heq
          rw [natDegree_neg, hterm_deg α p₁ hα hp₁ne, hterm_deg β p₂ hβ hp₂ne] at this
          exact hp_deg_ne this
    have hg_deg : g.natDegree ≤ E - a * h := by
      calc
        g.natDegree ≤ max (C α * p₁).natDegree (C β * p₂).natDegree := natDegree_add_le _ _
        _ ≤ max p₁.natDegree p₂.natDegree :=
          max_le_max (natDegree_C_mul_le _ _) (natDegree_C_mul_le _ _)
        _ ≤ E - a * h := max_le hp₁deg hp₂deg
    have hg_zero : ∀ x ∈ fib k \ S, g.eval x = 0 := by
      intro x hx
      have hxf : x ∈ fib k := (mem_sdiff.mp hx).1
      have hxS : x ∉ S := (mem_sdiff.mp hx).2
      have hzx : Z.eval x ≠ 0 := nodal_eval_ne_zero hxS
      have hr := hrel x hxf
      simp only [eval_mul] at hr
      have hfac : Z.eval x * g.eval x = 0 := by
        simp only [g, eval_add, eval_mul, eval_C]
        calc
          Z.eval x * (α * p₁.eval x + β * p₂.eval x)
              = α * (Z.eval x * p₁.eval x) + β * (Z.eval x * p₂.eval x) := by ring
          _ = 0 := hr
      exact (mul_eq_zero.mp hfac).resolve_left hzx
    have hdvd : nodal (fib k \ S) ∣ g := nodal_dvd_of_eval_eq_zero hg_zero
    have hcard_le : (fib k \ S).card ≤ g.natDegree := by
      rw [← nodal_natDegree]
      exact Polynomial.natDegree_le_of_dvd hdvd hg_ne
    exact hcard_le.trans hg_deg
  -- Sum surviving sites across the q pairwise disjoint fibres.
  have hsum_inter : ∑ k : Fin q, (fib k ∩ S).card ≤ c := by
    have hpd : Set.PairwiseDisjoint ((univ : Finset (Fin q)) : Set (Fin q))
        (fun k => fib k ∩ S) :=
      fun k₁ _ k₂ _ hne => (hfib_disj hne).mono inter_subset_left inter_subset_left
    calc
      ∑ k : Fin q, (fib k ∩ S).card = ((univ : Finset (Fin q)).biUnion fun k => fib k ∩ S).card :=
        (Finset.card_biUnion hpd).symm
      _ ≤ S.card := Finset.card_le_card (by
          intro x hx; obtain ⟨_, _, h⟩ := mem_biUnion.mp hx; exact (mem_inter.mp h).2)
  have hq_surv : q * h - c ≤ q * (E - a * h) := by
    have h1 : ∀ k : Fin q, h = (fib k \ S).card + (fib k ∩ S).card := by
      intro k
      rw [← hfib_card k, Finset.card_sdiff_add_card_inter]
    have hsum_h : q * h = (∑ k : Fin q, (fib k \ S).card) + ∑ k : Fin q, (fib k ∩ S).card := by
      calc
        q * h = ∑ _k : Fin q, h := by simp
        _ = ∑ k : Fin q, ((fib k \ S).card + (fib k ∩ S).card) :=
          Finset.sum_congr rfl fun k _ => h1 k
        _ = (∑ k : Fin q, (fib k \ S).card) + ∑ k : Fin q, (fib k ∩ S).card :=
          Finset.sum_add_distrib
    have hsum_surv : ∑ k : Fin q, (fib k \ S).card ≤ q * (E - a * h) := by
      calc
        ∑ k : Fin q, (fib k \ S).card ≤ ∑ _k : Fin q, (E - a * h) :=
          Finset.sum_le_sum fun k _ => hsurv_le k
        _ = q * (E - a * h) := by simp
    omega
  -- Rearrange q * h - c ≤ q * (D - c - a * h) into (q - 1) * c ≤ q * (D - (a + 1) * h).
  have hE_ge : a * h ≤ E := by
    by_contra hlt
    push Not at hlt
    have hcard_r : (Dset.filter (fun d => d % h = r₁)).card = a + 1 := (mem_filter.mp hr₁).2
    have hlt_a : E / h < a :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_div_le E h)
        (by rw [mul_comm h a]; exact hlt))
    have hsub_a : (Dset.filter (fun d => d % h = r₁)).image (· / h) ⊆ range a := by
      intro t ht
      obtain ⟨d, hd, rfl⟩ := mem_image.mp ht
      obtain ⟨p, hpU, _, hpdeg⟩ := hDmem d (mem_filter.mp hd).1
      have hdE : d ≤ E := hpdeg ▸ hU'_deg p hpU
      exact mem_range.mpr (lt_of_le_of_lt (Nat.div_le_div_right hdE) hlt_a)
    have hinj_a : Set.InjOn (· / h) (Dset.filter (fun d => d % h = r₁) : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      rw [← Nat.div_add_mod x h, ← Nat.div_add_mod y h, hxy,
        (mem_filter.mp hx).2, (mem_filter.mp hy).2]
    have hle_a := Finset.card_le_card hsub_a
    rw [Finset.card_image_of_injOn hinj_a, Finset.card_range, hcard_r] at hle_a
    omega
  have hc_le_D : c ≤ D := by
    by_contra hgt
    push Not at hgt
    have hE0 : E = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hsub1 : Dset ⊆ {0} := fun d hd => by
      obtain ⟨p, hpU, _, hpdeg⟩ := hDmem d hd
      have hd0 : d = 0 := by have := hU'_deg p hpU; omega
      simp [hd0]
    have hcard1 : Dset.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
    have hRpos : 0 < R := by
      by_contra h0; push Not at h0
      rw [Nat.le_zero.mp h0, Nat.mod_zero] at hb
      exact hb (by
        have hlt1 : i + 1 ≤ 1 := hDcard ▸ hcard1
        omega)
    have hlt_i : i + 1 ≤ 1 := hDcard ▸ hcard1
    have hmod0 : i % R = 0 := by simp [show i = 0 by omega]
    exact hb hmod0
  -- From q*h - c ≤ q*(D - c - a*h) with a*h ≤ D - c, derive (q-1)*c + q*(a+1)*h ≤ q*D.
  have hlin_z : ((q - 1 : ℕ) : ℤ) * (c : ℤ) + (q : ℤ) * (((a + 1) * h : ℕ) : ℤ) ≤
      (q : ℤ) * (D : ℤ) := by
    have hqh_z : (q : ℤ) * (h : ℤ) - (c : ℤ) ≤ (q : ℤ) * ((E : ℤ) - (a : ℤ) * (h : ℤ)) := by
      have hz1 : (q : ℤ) * (h : ℤ) - (c : ℤ) ≤ ((q * h - c : ℕ) : ℤ) := by
        by_cases hle : c ≤ q * h
        · rw [Nat.cast_sub hle]; push_cast; rfl
        · push Not at hle; push_cast; omega
      have hz2 : ((q * (E - a * h) : ℕ) : ℤ) = (q : ℤ) * ((E : ℤ) - (a : ℤ) * (h : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hE_ge, Nat.cast_mul]
      linarith [show ((q * h - c : ℕ) : ℤ) ≤ ((q * (E - a * h) : ℕ) : ℤ) by exact_mod_cast hq_surv]
    have hE_z : (E : ℤ) = (D : ℤ) - (c : ℤ) := by
      change ((D - c : ℕ) : ℤ) = (D : ℤ) - (c : ℤ)
      exact Nat.cast_sub hc_le_D
    have hq1_z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [hE_z] at hqh_z
    rw [hq1_z, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have hD_ge : (a + 1) * h ≤ D := by
    by_contra hltD
    push Not at hltD
    have : (q : ℤ) * (((a + 1) * h : ℕ) : ℤ) > (q : ℤ) * (D : ℤ) := by
      have hqpos : (0 : ℤ) < (q : ℤ) := by omega
      have hlt_z : (D : ℤ) < (((a + 1) * h : ℕ) : ℤ) := by exact_mod_cast hltD
      exact mul_lt_mul_of_pos_left hlt_z hqpos
    have hnn : (0 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) * (c : ℤ) := by positivity
    linarith
  have hmul_ineq : (q - 1) * c ≤ q * (D - (a + 1) * h) := by
    have hz : ((q - 1 : ℕ) : ℤ) * (c : ℤ) ≤ (q : ℤ) * ((D : ℤ) - (((a + 1) * h : ℕ) : ℤ)) := by
      linarith
    rw [← Nat.cast_sub hD_ge] at hz
    exact_mod_cast hz
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul_ineq)

end Shortening

section ListBound

variable {F : Type*} [Field F]

/-- **Sharpened quotient-rank list bound (`PQ`):**
same hypotheses as `FibreDifferenceRank.card_le_PR_of_le_dim`, plus `q` pairwise disjoint
size-`h` blocks `fib k ⊆ Finset.univ.image α` on each of which `diffSpan L` has rank `≤ 1`. -/
theorem card_le_PQ_of_le_dim {n A D h R q : ℕ} (hh : 0 < h) (_hR : 0 < R)
    (hDA : D < A) (hAn : A ≤ n)
    (α : Fin n ↪ F) (w : Fin n → F)
    (fib : Fin q → Finset F)
    (hfib_card : ∀ k, (fib k).card = h)
    (hfib_disj : Pairwise fun k₁ k₂ => Disjoint (fib k₁) (fib k₂)) :
    ∀ (i : ℕ) (L : Finset F[X]),
      (∀ f ∈ L, f.natDegree ≤ D) →
      (∀ f ∈ L, A ≤ (open scoped Classical in
        univ.filter fun j : Fin n => f.eval (α j) = w j).card) →
      HasRatRankLE (diffSpan L) h R →
      (∀ k, RankOneOn (diffSpan L) (fib k)) →
      Module.finrank F (diffSpan L) ≤ i →
      (L.card : ℚ) ≤ PQ n A D h R q i := by
  classical
  intro i
  induction i with
  | zero =>
    intro L hdeg _ _ _ hdim
    rw [PQ_zero]
    by_cases hcard : L.card ≤ 1
    · exact_mod_cast hcard
    · push Not at hcard
      obtain ⟨f, hf, g, hg, hne⟩ := Finset.one_lt_card.mp hcard
      have hdegU : ∀ p ∈ diffSpan L, p.natDegree ≤ D := fun p hp => by
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy => (natDegree_add_le x y).trans (max_le hx hy))
          (fun c x _ hx => (natDegree_smul_le c x).trans hx) hp
        rintro _ ⟨a0, ha0, b0, hb0, rfl⟩
        exact (natDegree_sub_le a0 b0).trans (max_le (hdeg a0 ha0) (hdeg b0 hb0))
      have hfin : Module.Finite F (diffSpan L) := by
        let φ : diffSpan L →ₗ[F] (Fin (D + 1) → F) :=
          { toFun := fun p k => p.val.coeff k.val
            map_add' := fun p q => by ext k; simp
            map_smul' := fun c p => by ext k; simp }
        have hφ : Function.Injective φ := fun p q h0 => by
          apply Subtype.ext; ext m
          by_cases hm : m ≤ D
          · exact congrFun h0 ⟨m, Nat.lt_succ_of_le hm⟩
          · have hp0 : p.val.coeff m = 0 := coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hdegU p.val p.property) (Nat.lt_of_not_ge hm))
            have hq0 : q.val.coeff m = 0 := coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hdegU q.val q.property) (Nat.lt_of_not_ge hm))
            rw [hp0, hq0]
        exact Module.Finite.of_injective φ hφ
      have hbot : diffSpan L = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
      have hmem := sub_mem_diffSpan hf hg
      rw [hbot] at hmem
      exact False.elim (sub_ne_zero.mpr hne ((Submodule.mem_bot F).mp hmem))
  | succ i ih =>
    intro L hdeg hagr hrat hrk hdim
    by_cases hcard : L.card ≤ 1
    · exact le_trans (by exact_mod_cast hcard) (PQ_one_le hDA hAn)
    push Not at hcard
    have hdegU : ∀ p ∈ diffSpan L, p.natDegree ≤ D := fun p hp => by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => (natDegree_add_le x y).trans (max_le hx hy))
        (fun c x _ hx => (natDegree_smul_le c x).trans hx) hp
      rintro _ ⟨a0, ha0, b0, hb0, rfl⟩
      exact (natDegree_sub_le a0 b0).trans (max_le (hdeg a0 ha0) (hdeg b0 hb0))
    have hfinU : Module.Finite F (diffSpan L) := by
      let φ : diffSpan L →ₗ[F] (Fin (D + 1) → F) :=
        { toFun := fun p k => p.val.coeff k.val
          map_add' := fun p q => by ext k; simp
          map_smul' := fun c p => by ext k; simp }
      have hφ : Function.Injective φ := fun p q h0 => by
        apply Subtype.ext; ext m
        by_cases hm : m ≤ D
        · exact congrFun h0 ⟨m, Nat.lt_succ_of_le hm⟩
        · have hp0 : p.val.coeff m = 0 := coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (hdegU p.val p.property) (Nat.lt_of_not_ge hm))
          have hq0 : q.val.coeff m = 0 := coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (hdegU q.val q.property) (Nat.lt_of_not_ge hm))
          rw [hp0, hq0]
      exact Module.Finite.of_injective φ hφ
    by_cases hlt : Module.finrank F (diffSpan L) ≤ i
    · exact (ih L hdeg hagr hrat hrk hlt).trans (PQ_mono hDA hAn (Nat.le_succ i))
    have hdim_eq : Module.finrank F (diffSpan L) = i + 1 := by omega
    let Cidx : Finset (Fin n) :=
      univ.filter (fun j => ∀ f ∈ L, ∀ g ∈ L, f.eval (α j) = g.eval (α j))
    let c : ℕ := Cidx.card
    let Sval : Finset F := Cidx.image α
    have hScard : Sval.card = c := card_image_of_injective _ α.injective
    have hSzero : ∀ p ∈ diffSpan L, ∀ x ∈ Sval, p.eval x = 0 := by
      intro p hp x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by simp [hu, hv])
        (fun r u _ hu => by rw [smul_eq_C_mul, eval_mul, hu, mul_zero]) hp
      rintro _ ⟨f, hf, g, hg, rfl⟩
      obtain ⟨j, hjC, rfl⟩ := mem_image.mp hx
      rw [eval_sub, (mem_filter.mp hjC).2 f hf g hg, sub_self]
    -- Standard bound c ≤ D - h * (i / R).
    have hc_std : c ≤ D - h * (i / R) := by
      let Z : F[X] := nodal Sval
      have hZ_ne : Z ≠ 0 := (nodal_monic Sval).ne_zero
      have hZ_deg : Z.natDegree = c := by rw [nodal_natDegree, hScard]
      let U' : Submodule F F[X] :=
        { carrier := {p | Z * p ∈ diffSpan L}
          add_mem' := fun {x y} hx hy => by
            change Z * (x + y) ∈ diffSpan L; rw [mul_add]; exact (diffSpan L).add_mem hx hy
          zero_mem' := by simp only [Set.mem_ofPred_eq, mul_zero]; exact (diffSpan L).zero_mem
          smul_mem' := fun r p hp => by
            change Z * (r • p) ∈ diffSpan L; rw [mul_smul_comm]; exact (diffSpan L).smul_mem r hp }
      let ψ : U' →ₗ[F] diffSpan L :=
        { toFun := fun p => ⟨Z * p.val, p.property⟩
          map_add' := fun p q => by apply Subtype.ext; dsimp; ring
          map_smul' := fun r p => by apply Subtype.ext; dsimp; rw [mul_smul_comm] }
      have hfin_eq : Module.finrank F U' = i + 1 := by
        rw [← hdim_eq]
        refine (LinearEquiv.ofBijective ψ ⟨?_, ?_⟩).finrank_eq
        · intro p q heq; apply Subtype.ext; exact mul_left_cancel₀ hZ_ne (congrArg Subtype.val heq)
        · rintro ⟨p, hp⟩
          obtain ⟨q0, rfl⟩ := nodal_dvd_of_eval_eq_zero (hSzero p hp)
          exact ⟨⟨q0, hp⟩, rfl⟩
      have hU'_deg : ∀ p ∈ U', p.natDegree ≤ D - c := by
        intro p hp
        by_cases hp0 : p = 0
        · rw [hp0, natDegree_zero]; exact Nat.zero_le _
        · have hle : (Z * p).natDegree ≤ D := hdegU (Z * p) hp
          rw [natDegree_mul hZ_ne hp0, hZ_deg] at hle
          omega
      have hdb : i + 1 ≤ R * ((D - c) / h + 1) := by
        rw [← hfin_eq]
        exact finrank_le_mul_of_hasRatRankLE hh hU'_deg (hasRatRankLE_div_factor hZ_ne hrat)
      have hq_le : i / R ≤ (D - c) / h := by
        have hm1 : R * (i / R) ≤ i := Nat.mul_div_le i R
        have h1 : R * (i / R) < R * ((D - c) / h + 1) := by omega
        have h2 : i / R < (D - c) / h + 1 := Nat.lt_of_mul_lt_mul_left h1
        omega
      have hm2 : h * (i / R) ≤ D - c :=
        (Nat.mul_le_mul_left h hq_le).trans (Nat.mul_div_le (D - c) h)
      have hc_le_D : c ≤ D := by
        obtain ⟨f, hf, g, hg, hne⟩ := Finset.one_lt_card.mp hcard
        obtain ⟨q0, hq0⟩ := nodal_dvd_of_eval_eq_zero (hSzero (f - g) (sub_mem_diffSpan hf hg))
        have hq0ne : q0 ≠ 0 := fun h0 => sub_ne_zero.mpr hne (by rw [hq0, h0, mul_zero])
        have hsub_deg : (f - g).natDegree ≤ D := hdegU (f - g) (sub_mem_diffSpan hf hg)
        rw [hq0, natDegree_mul hZ_ne hq0ne, hZ_deg] at hsub_deg
        omega
      omega
    have hc_cap : c ≤ cmaxQ D h R q i := by
      unfold cmaxQ
      split_ifs with hcond
      · refine le_min hc_std ?_
        rw [← hScard]
        exact commonZeros_le_of_rank_one_fibres hh hcond.1 hcond.2 hdegU hrat hdim_eq
          fib hfib_card hfib_disj hrk Sval hSzero
      · exact hc_std
    -- Every nonconstant site cuts affine dimension strictly below i + 1.
    let Lsite (j : Fin n) : Finset F[X] := L.filter (fun f => f.eval (α j) = w j)
    have hsite_le : ∀ j ∈ univ \ Cidx, ((Lsite j).card : ℚ) ≤ PQ n A D h R q i := by
      intro j hj
      have hj_nc : j ∉ Cidx := (mem_sdiff.mp hj).2
      have hsub : Lsite j ⊆ L := filter_subset _ _
      have hdim_lt : Module.finrank F (diffSpan (Lsite j)) ≤ i := by
        have hle_sub : diffSpan (Lsite j) ≤ diffSpan L := diffSpan_mono hsub
        have hne_sub : diffSpan (Lsite j) < diffSpan L := by
          apply lt_of_le_of_ne hle_sub
          intro heq
          have hcz : ∀ p ∈ diffSpan (Lsite j), p.eval (α j) = 0 := fun p hp => by
            refine Submodule.span_induction ?_ (by simp)
              (fun u v _ _ hu hv => by simp [hu, hv])
              (fun r u _ hu => by rw [smul_eq_C_mul, eval_mul, hu, mul_zero]) hp
            rintro _ ⟨f, hf, g, hg, rfl⟩
            rw [eval_sub, (mem_filter.mp hf).2, (mem_filter.mp hg).2, sub_self]
          apply hj_nc
          refine mem_filter.mpr ⟨mem_univ j, fun f hf g hg => ?_⟩
          have hz := hcz (f - g) (heq.symm ▸ sub_mem_diffSpan hf hg)
          rw [eval_sub] at hz
          exact sub_eq_zero.mp hz
        have hflt := Submodule.finrank_lt_finrank_of_lt hne_sub
        omega
      exact ih (Lsite j) (fun f hf => hdeg f (hsub hf)) (fun f hf => hagr f (hsub hf))
        (hrat.mono_submodule (diffSpan_mono hsub))
        (fun k => (hrk k).mono_submodule (diffSpan_mono hsub)) hdim_lt
    -- Double-count incidences.
    have hdc : ∑ f ∈ L, (univ.filter fun j : Fin n => f.eval (α j) = w j).card =
        ∑ j : Fin n, (Lsite j).card := by
      simp_rw [Lsite, Finset.card_filter]
      exact Finset.sum_comm
    have hlow : L.card * A ≤ ∑ j : Fin n, (Lsite j).card := by
      rw [← hdc]
      calc
        L.card * A = ∑ _f ∈ L, A := by simp
        _ ≤ ∑ f ∈ L, (univ.filter fun j : Fin n => f.eval (α j) = w j).card :=
          Finset.sum_le_sum hagr
    have hsplit : ∑ j : Fin n, (Lsite j).card =
        (∑ j ∈ Cidx, (Lsite j).card) + ∑ j ∈ univ \ Cidx, (Lsite j).card := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (subset_univ Cidx)]
    have hc_le_D : c ≤ D := hc_cap.trans ((cmaxQ_le_std D h R q i).trans (Nat.sub_le _ _))
    have hlow_q : (L.card : ℚ) * (A : ℚ) ≤
        (c : ℚ) * (L.card : ℚ) + ((n - c : ℕ) : ℚ) * PQ n A D h R q i := by
      have h1 : ((L.card * A : ℕ) : ℚ) ≤
          (∑ j ∈ Cidx, ((Lsite j).card : ℚ)) + ∑ j ∈ univ \ Cidx, ((Lsite j).card : ℚ) := by
        have := hlow; rw [hsplit] at this; exact_mod_cast this
      have h2 : ∑ j ∈ Cidx, ((Lsite j).card : ℚ) ≤ (c : ℚ) * (L.card : ℚ) := by
        calc
          ∑ j ∈ Cidx, ((Lsite j).card : ℚ) ≤ ∑ _j ∈ Cidx, (L.card : ℚ) :=
            Finset.sum_le_sum fun j _ => by exact_mod_cast Finset.card_le_card (filter_subset _ _)
          _ = (c : ℚ) * (L.card : ℚ) := by simp [c]
      have h3 : ∑ j ∈ univ \ Cidx, ((Lsite j).card : ℚ) ≤
          ((n - c : ℕ) : ℚ) * PQ n A D h R q i := by
        have hsc : (univ \ Cidx).card = n - c := by
          rw [card_sdiff_of_subset (subset_univ Cidx), card_univ, Fintype.card_fin]
        calc
          ∑ j ∈ univ \ Cidx, ((Lsite j).card : ℚ) ≤ ∑ _j ∈ univ \ Cidx, PQ n A D h R q i :=
            Finset.sum_le_sum hsite_le
          _ = ((n - c : ℕ) : ℚ) * PQ n A D h R q i := by simp [hsc]
      push_cast at h1; linarith
    have hAc_pos : (0 : ℚ) < ((A - c : ℕ) : ℚ) := by exact_mod_cast (show 0 < A - c by omega)
    have hAc_eq : (A : ℚ) - (c : ℚ) = ((A - c : ℕ) : ℚ) :=
      (Nat.cast_sub (show c ≤ A by omega)).symm
    have hstep1 : (L.card : ℚ) ≤
        (((n - c : ℕ) : ℚ) / ((A - c : ℕ) : ℚ)) * PQ n A D h R q i := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hAc_pos]
      rw [← hAc_eq]; linarith
    let cmax := cmaxQ D h R q i
    have hcmax_le_D : cmax ≤ D := (cmaxQ_le_std D h R q i).trans (Nat.sub_le _ _)
    have hAmax_pos : (0 : ℚ) < ((A - cmax : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < A - cmax by omega)
    have hratio_mono : ((n - c : ℕ) : ℚ) / ((A - c : ℕ) : ℚ) ≤
        ((n - cmax : ℕ) : ℚ) / ((A - cmax : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ hAc_pos hAmax_pos]
      have hnat : (n - c) * (A - cmax) ≤ (n - cmax) * (A - c) := by
        have hc_le : c ≤ cmax := hc_cap
        have hid : (n - c) * (A - cmax) + (n - A) * (cmax - c) = (n - cmax) * (A - c) := by
          zify [show c ≤ n by omega, show cmax ≤ n by omega,
                show c ≤ A by omega, show cmax ≤ A by omega, hc_le, hAn]
          ring
        omega
      exact_mod_cast hnat
    rw [PQ_succ]
    have hPQ_nn : (0 : ℚ) ≤ PQ n A D h R q i := le_trans zero_le_one (PQ_one_le hDA hAn)
    calc
      (L.card : ℚ) ≤ (((n - c : ℕ) : ℚ) / ((A - c : ℕ) : ℚ)) * PQ n A D h R q i := hstep1
      _ ≤ (((n - cmax : ℕ) : ℚ) / ((A - cmax : ℕ) : ℚ)) * PQ n A D h R q i :=
        mul_le_mul_of_nonneg_right hratio_mono hPQ_nn
      _ = PQ n A D h R q i * (((n - cmax : ℕ) : ℚ) / ((A - cmax : ℕ) : ℚ)) := mul_comm _ _

/-- Direct form using `Module.finrank F (diffSpan L)`. -/
theorem card_le_PQ_of_hasRatRankLE {n A D h R q : ℕ} (hh : 0 < h) (hR : 0 < R)
    (hDA : D < A) (hAn : A ≤ n)
    (α : Fin n ↪ F) (w : Fin n → F)
    (fib : Fin q → Finset F)
    (hfib_card : ∀ k, (fib k).card = h)
    (hfib_disj : Pairwise fun k₁ k₂ => Disjoint (fib k₁) (fib k₂))
    (L : Finset F[X])
    (hdeg : ∀ f ∈ L, f.natDegree ≤ D)
    (hagr : ∀ f ∈ L, A ≤ (open scoped Classical in
      univ.filter fun j : Fin n => f.eval (α j) = w j).card)
    (hrat : HasRatRankLE (diffSpan L) h R)
    (hrk : ∀ k, RankOneOn (diffSpan L) (fib k)) :
    (L.card : ℚ) ≤ PQ n A D h R q (Module.finrank F (diffSpan L)) :=
  card_le_PQ_of_le_dim hh hR hDA hAn α w fib hfib_card hfib_disj _ L hdeg hagr hrat hrk le_rfl

/-- Concrete strict improvement example at `N = 128`, `D = 64 h - 1`, `R = 3`, `q = 78`,
`i = 151` (`a = 50, b = 1`): `cmaxQ` strictly beats the standard bound `D - 50 h`. -/
theorem cmaxQ_strict_lt_std_example :
    cmaxQ (64 * 2 ^ 23 - 1) (2 ^ 23) 3 78 151 <
      (64 * 2 ^ 23 - 1) - 2 ^ 23 * (151 / 3) := by
  unfold cmaxQ
  norm_num

end ListBound

end ProximityGap.CoupledFibreRank
