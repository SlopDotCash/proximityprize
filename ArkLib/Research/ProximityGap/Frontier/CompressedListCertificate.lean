/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.MixedJetDescent
import ArkLib.Research.ProximityGap.Frontier.FrobeniusJetCompression

/-!
# A common compressed equation for a Reed–Solomon list

From a nonzero Taylor interpolant of sufficiently small weighted degree,
produce a single nonzero equation over the function field at all jet points
of words hitting at least A sites. The order and the nonnegative degree
weights are arbitrary. The numerical checks at the end take the dimensions
and geometric estimate as inputs to a separate arithmetic comparison.
-/

open MvPolynomial
open ProximityGap.MixedJetDescent ProximityGap.FrobeniusJetCompression

namespace ProximityGap.CompressedListCertificate

/-- Compression at every polynomial with a choice of A distinct hits.
The small equation and all its support bounds are independent of this choice. -/
theorem common_equation {F K : Type*} [Field F] [Field K]
    {p d m h D L a A : ℕ} (E : Type*) [Field E] [Algebra K E]
    [ExpChar E p] [IsAlgClosed E] (θ : Polynomial F →+* K)
    (inj : Function.Injective θ) (char : ∀ t : ℕ, 0 < t → t ≤ h → (t : K) ≠ 0)
    (sites : Finset F) (y : F → F)
    (Q : MvPolynomial (Fin (d + 1)) (Polynomial F)) (hne : Q ≠ 0)
    (support : ∀ e ∈ Q.support, (Q.coeff e).natDegree + (∑ i, e i) * D < L)
    (contact : ∀ x ∈ sites, C ((Polynomial.X - Polynomial.C x) ^ m) ∣
      taylorChart d (Polynomial.X - Polynomial.C x) (Polynomial.C (y x))
        (rename Fin.val Q))
    (hm : h ≤ m) (cutoff : L + h * (A - D) ≤ m * A)
    (power : (d + 1) * (p - 1) < a * (h + 1)) :
    ∃ H : MvPolynomial (Fin (d + 1)) K, H ≠ 0 ∧
      (∀ (w : Fin (d + 1) → ℕ) (B : ℕ), (∀ e ∈ Q.support, ∑ i, w i * e i ≤ B) →
        ∀ e ∈ H.support, p * (∑ i, w i * e i) ≤ a * B) ∧
      ∀ f : Polynomial F, f.natDegree ≤ D →
        (∃ s : Finset F, s ⊆ sites ∧ s.card = A ∧ ∀ x ∈ s, f.eval x = y x) →
          eval (jetPoint d θ f) H = 0 := by
  have nz : MvPolynomial.map θ Q ≠ 0 := fun eq =>
    hne (MvPolynomial.map_injective θ inj (eq.trans (map_zero _).symm))
  obtain ⟨H, hn, hs, hz⟩ := compress_over E (MvPolynomial.map θ Q) nz a (h + 1)
    (p := p) (by simpa using power)
  refine ⟨H, hn, ?_, ?_⟩
  · intro w B hb
    apply support_bound w _ H a B hs
    exact fun e he => hb e (support_map_subset _ _ he)
  · rintro f hf ⟨s, sub, card, hits⟩
    apply hz
    exact translated_order θ char (fun x hx => contact x (sub hx)) hits hf support hm
      (by rw [card]; exact cutoff)

#print axioms common_equation

/-- Test (1) from frobenius-jet-lists.md by clearing the incidence denominators.
The source N and per-site rank upper bound R are computed independently. -/
def fits (budget den m W v h b A L R N : Nat) (pinned : Bool := false) : Bool :=
  let n := 2 ^ 30
  let k := n/den
  let l := h + 1
  let w := 10 + 3 * b
  let M := 10 * (10 + b) * (10 + 2 * b) * w
  let J := 10 * v + b * W
  let Jr := 10 * (v/l) + b * (W/l)
  let v0 := 4 * v/l
  let U := 10 * v0 + b * (4 * W/l)
  let E := w + k * (b + Jr - w)
  let B := w + k * (b + 2 * (U - w))
  let B0 := 1 + 2 * k * (v0 - 1)
  let a1 := if pinned then n else n - k + 1
  let a2 := if pinned then n else n - k + 2
  let a3 := if pinned then n else n - k + 3
  let d1 := if pinned then A else A - k + 1
  let d2 := if pinned then A else A - k + 2
  let d3 := if pinned then A else A - k + 3
  let z3 := Jr * E ^ 2 * (E + 3 * k * (Jr + b))
  let z2 := U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2
  let z1 := U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0
  let z0 := U ^ 4 + M * v0 ^ 3
  decide ((pinned = true → 10 ≤ b ∧ 2 ≤ v0) ∧
    5 ≤ k ∧ k ≤ A ∧ A ≤ n ∧ 0 < h ∧ h < m ∧
    w ≤ Jr ∧ Jr ≤ U ∧ 1 ≤ v0 ∧ (k - 1) * v < L ∧ L + h * (A - (k - 1)) ≤ m * A ∧ n * R < N ∧
    max (max n (2 * W + v + 1)) (max (l * max v W) (max v0 w)) < budget * 2 ^ 128 ∧
    z3 * a1 * a2 * a3 + z2 * a1 * a2 * d3 + z1 * a1 * d2 * d3 + z0 * d1 * d2 * d3 ≤
      budget * M * d1 * d2 * d3)

def bls : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2 ^ 128

theorem bls_2 :
    fits bls 2 94500 56388 126632 220 45 725869890 68553124761386
      12133005089959553464773 13027715015894464701550736775122 = true := by
  decide +kernel

theorem large_2 :
    fits (2 ^ 127) 2 94500 56388 126840 215 45 725858817 68553025788626
      12133422229054681773644 13028162915587558200681386367626 = true := by
  decide +kernel

theorem bls_4 :
    fits bls 4 78940 64391 140584 185 43 479063278 37778288956918
      10964304352765010305647 11772832154629257452254609550224 = true := by
  decide +kernel

theorem large_4 :
    fits (2 ^ 127) 4 78940 64391 140272 180 43 479051397 37778406394744
      10964221274246105785781 11772742949749135721930382969370 = true := by
  decide +kernel

theorem bls_8 :
    fits bls 8 68000 68898 160104 151 49 316426160 21489465352244
      8624875652614985811393 9260889715012158388876482755909 = true := by
  decide +kernel

theorem large_8 :
    fits (2 ^ 127) 8 68000 68898 160104 147 49 316415418 21489465352244
      8624875652614985811393 9260889715012158388876482755909 = true := by
  decide +kernel

theorem bls_16 :
    fits bls 16 60100 73388 187120 124 60 210073030 12607661533910
      7362291698009553548756 7905200516641545806669313697569 = true := by
  decide +kernel

theorem large_16 :
    fits (2 ^ 127) 16 60100 73388 187752 121 60 210063896 12607542583103
      7362291698009553548756 7905200516641750187392633386415 = true := by
  decide +kernel

#print axioms bls_2
#print axioms large_2
#print axioms bls_4
#print axioms large_4
#print axioms bls_8
#print axioms large_8
#print axioms bls_16
#print axioms large_16

/- The sharpened calculation in pinned-incidence.md replaces every incidence
ratio by n/A using the shorter prefix on each component. -/
theorem pinned_bls_2 :
    fits bls 2 94500 56388 126832 135 45 725698599 68553025855732
      12133406412919785199975 13028145933141844194874459811864 true = true := by
  decide +kernel

theorem pinned_large_2 :
    fits (2 ^ 127) 2 94500 56388 126832 132 45 725692596 68553025855732
      12133406412919785199975 13028145933141844194874459811864 true = true := by
  decide +kernel

theorem pinned_bls_4 :
    fits bls 4 78940 64391 140584 124 43 478900261 37778288956918
      10964304352765010305647 11772832154629257452254609550224 true = true := by
  decide +kernel

theorem pinned_large_4 :
    fits (2 ^ 127) 4 78940 64391 140584 121 43 478892251 37778288956918
      10964304352765010305647 11772832154629257452254609550224 true = true := by
  decide +kernel

theorem pinned_bls_8 :
    fits bls 8 68000 68898 160104 110 49 316316121 21489465352244
      8624875652614985811393 9260889715012158388876482755909 true = true := by
  decide +kernel

theorem pinned_large_8 :
    fits (2 ^ 127) 8 68000 68898 160104 107 49 316308074 21489465352244
      8624875652614985811393 9260889715012158388876482755909 true = true := by
  decide +kernel

theorem pinned_bls_16 :
    fits bls 16 60100 73388 187864 98 60 210009051 12607539731264
      7362291698009553548756 7905200516641522851338295594597 true = true := by
  decide +kernel

theorem pinned_large_16 :
    fits (2 ^ 127) 16 60100 73388 187672 95 60 210002044 12607547968101
      7362291698009553548756 7905200516641524558687744463779 true = true := by
  decide +kernel

#print axioms pinned_bls_2
#print axioms pinned_large_2
#print axioms pinned_bls_4
#print axioms pinned_large_4
#print axioms pinned_bls_8
#print axioms pinned_large_8
#print axioms pinned_bls_16
#print axioms pinned_large_16

end ProximityGap.CompressedListCertificate
