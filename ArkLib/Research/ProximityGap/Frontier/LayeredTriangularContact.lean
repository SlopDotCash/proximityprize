/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularContact

/-! # Triangular rank with a separate weight allowance in every total degree

The product identities and reduction argument below are adapted from
`TriangularContact`. Their integer coefficients are unchanged. The new support
allows `W(t)`, because every triangular tail preserves total jet degree.
No monotonicity of `W` is needed for this origin-rank inequality.
-/
namespace ProximityGap.LayeredTriangularContact
open Module Finset TriangularContact
noncomputable section
variable {R : Type*} [CommRing R]
variable {q : Chart R} {e g : Jet} {z c u k z' c' u' k' : ℕ} {v w : R}

private theorem Tail.mul_col (hv : Tail q e z c u v) (g : Jet) (z' c' u' : ℕ) :
    Tail q (e.plus g) (z + z') (c + c') (u + u') (v * col q g) := by
  induction hv with
  | zero => rw [zero_mul]; exact .zero
  | term f n hf =>
    rw [mul_assoc, ← col_plus]
    exact .term _ _ (hf.left _ _ _ _)
  | add _ _ i j => rw [add_mul]; exact .add i j
  | neg _ i => rw [neg_mul]; exact .neg i

private theorem Tail.col_mul (hw : Tail q g z' c' u' w) (e : Jet) (z c u : ℕ) :
    Tail q (e.plus g) (z + z') (c + c') (u + u') (col q e * w) := by
  induction hw with
  | zero => rw [mul_zero]; exact .zero
  | term f n hf =>
    rw [mul_left_comm, ← col_plus]
    exact .term _ _ (hf.right _ _ _ _)
  | add _ _ i j => rw [mul_add]; exact .add i j
  | neg _ i => rw [mul_neg]; exact .neg i

private theorem Tail.mul (hv : Tail q e z c u v) (hw : Tail q g z' c' u' w) :
    Tail q (e.plus g) (z + z') (c + c') (u + u') (v * w) := by
  induction hv with
  | zero => rw [zero_mul]; exact .zero
  | term f n hf =>
    induction hw with
    | zero => rw [mul_zero]; exact .zero
    | term l m hl =>
      rw [mul_mul_mul_comm, ← pow_add, ← col_plus]
      exact .term _ _ (hf.both hl)
    | add _ _ i j => rw [mul_add]; exact .add i j
    | neg _ i => rw [mul_neg]; exact .neg i
  | add _ _ i j => rw [add_mul]; exact .add i j
  | neg _ i => rw [neg_mul]; exact .neg i

private def Witness (q : Chart R) (e : Jet) (z c u k : ℕ) : Prop :=
  ∃ v, Tail q e z c u v ∧ q.T ^ k ∣ col q e + v

private theorem Witness.base (q : Chart R) (e : Jet) : Witness q e 0 0 0 e.b := by
  refine ⟨0, .zero, ?_⟩
  rw [add_zero, col, mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _

private theorem Witness.pair (h₁ : Witness q e z c u k) (h₂ : Witness q g z' c' u' k') :
    Witness q (e.plus g) (z + z') (c + c') (u + u') (k + k') := by
  obtain ⟨s, hs, ds⟩ := h₁
  obtain ⟨t, ht, dt⟩ := h₂
  refine ⟨s * col q g + col q e * t + s * t,
    .add (.add (Tail.mul_col hs g z' c' u') (Tail.col_mul ht e z c u)) (Tail.mul hs ht), ?_⟩
  rw [col_plus, pow_add, show col q e * col q g + (s * col q g + col q e * t + s * t) =
    (col q e + s) * (col q g + t) by ring]
  exact mul_dvd_mul ds dt


private theorem cert0 (q : Chart R) : Witness q ⟨1, 0, 0, 1, 0⟩ 3 1 1 5 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 1, 0, 1, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 0, 0, 0, 1⟩) +
    (q.T ^ 2 * col q ⟨0, 0, 1, 1, 0⟩) +
    -(q.T ^ 2 * col q ⟨0, 1, 0, 0, 1⟩) +
    -(q.T ^ 3 * col q ⟨0, 0, 0, 2, 0⟩) +
    (q.T ^ 3 * col q ⟨0, 0, 1, 0, 1⟩),
    (.add (.add (.add (.add (.add (.neg (.term ⟨0, 1, 0, 1, 0⟩ 1 (by decide)))
      (.term ⟨1, 0, 0, 0, 1⟩ 1 (by decide)))
      (.term ⟨0, 0, 1, 1, 0⟩ 2 (by decide)))
      (.neg (.term ⟨0, 1, 0, 0, 1⟩ 2 (by decide))))
      (.neg (.term ⟨0, 0, 0, 2, 0⟩ 3 (by decide))))
      (.term ⟨0, 0, 1, 0, 1⟩ 3 (by decide))),
    -q.y3 * q.y3 +
    q.y2 * q.y4, ?_⟩
  simp only [col]
  ring

private theorem cert1 (q : Chart R) : Witness q ⟨1, 0, 0, 0, 0⟩ 1 0 1 2 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 1, 0, 0, 0⟩),
    (.neg (.term ⟨0, 1, 0, 0, 0⟩ 1 (by decide))),
    -q.y1, ?_⟩
  simp only [col]
  ring

private theorem cert2 (q : Chart R) : Witness q ⟨1, 1, 0, 0, 0⟩ 1 0 1 3 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 2, 0, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 0, 1, 0, 0⟩),
    (.add (.neg (.term ⟨0, 2, 0, 0, 0⟩ 1 (by decide)))
      (.term ⟨1, 0, 1, 0, 0⟩ 1 (by decide))),
    -q.y1 * q.y1 +
    q.y0 * q.y2, ?_⟩
  simp only [col]
  ring

private theorem cert3 (q : Chart R) : Witness q ⟨1, 2, 0, 0, 0⟩ 1 0 1 4 := by
  refine ⟨-(q.T ^ 0 * col q ⟨2, 0, 1, 0, 0⟩) +
    -(q.T ^ 1 * col q ⟨0, 3, 0, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 1, 1, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 1, 1, 0, 0⟩) +
    -(q.T ^ 1 * col q ⟨2, 0, 0, 1, 0⟩),
    (.add (.add (.add (.add (.neg (.term ⟨2, 0, 1, 0, 0⟩ 0 (by decide)))
      (.neg (.term ⟨0, 3, 0, 0, 0⟩ 1 (by decide))))
      (.term ⟨1, 1, 1, 0, 0⟩ 1 (by decide)))
      (.term ⟨1, 1, 1, 0, 0⟩ 1 (by decide)))
      (.neg (.term ⟨2, 0, 0, 1, 0⟩ 1 (by decide)))),
    -q.y1 * q.y1 * q.y1 +
    2 * q.y0 * q.y1 * q.y2 +
    -q.y0 * q.y0 * q.y3, ?_⟩
  simp only [col]
  ring

private theorem cert4 (q : Chart R) : Witness q ⟨1, 3, 0, 0, 0⟩ 1 1 1 5 := by
  refine ⟨-(q.T ^ 0 * col q ⟨2, 1, 1, 0, 0⟩) +
    -(q.T ^ 0 * col q ⟨2, 1, 1, 0, 0⟩) +
    (q.T ^ 0 * col q ⟨3, 0, 0, 1, 0⟩) +
    -(q.T ^ 1 * col q ⟨0, 4, 0, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 2, 1, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 2, 1, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 2, 1, 0, 0⟩) +
    -(q.T ^ 1 * col q ⟨2, 0, 2, 0, 0⟩) +
    -(q.T ^ 1 * col q ⟨2, 1, 0, 1, 0⟩) +
    -(q.T ^ 1 * col q ⟨2, 1, 0, 1, 0⟩) +
    (q.T ^ 1 * col q ⟨3, 0, 0, 0, 1⟩),
    (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
      (.neg (.term ⟨2, 1, 1, 0, 0⟩ 0 (by decide)))
      (.neg (.term ⟨2, 1, 1, 0, 0⟩ 0 (by decide))))
      (.term ⟨3, 0, 0, 1, 0⟩ 0 (by decide)))
      (.neg (.term ⟨0, 4, 0, 0, 0⟩ 1 (by decide))))
      (.term ⟨1, 2, 1, 0, 0⟩ 1 (by decide)))
      (.term ⟨1, 2, 1, 0, 0⟩ 1 (by decide)))
      (.term ⟨1, 2, 1, 0, 0⟩ 1 (by decide)))
      (.neg (.term ⟨2, 0, 2, 0, 0⟩ 1 (by decide))))
      (.neg (.term ⟨2, 1, 0, 1, 0⟩ 1 (by decide))))
      (.neg (.term ⟨2, 1, 0, 1, 0⟩ 1 (by decide))))
      (.term ⟨3, 0, 0, 0, 1⟩ 1 (by decide))),
    -q.y1 * q.y1 * q.y1 * q.y1 +
    3 * q.y0 * q.y1 * q.y1 * q.y2 +
    -2 * q.y0 * q.y0 * q.y1 * q.y3 +
    -q.y0 * q.y0 * q.y2 * q.y2 +
    q.y0 * q.y0 * q.y0 * q.y4, ?_⟩
  simp only [col]
  ring

private theorem cert5 (q : Chart R) : Witness q ⟨1, 0, 0, 0, 0⟩ 2 0 1 3 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 1, 0, 0, 0⟩) +
    (q.T ^ 2 * col q ⟨0, 0, 1, 0, 0⟩),
    (.add (.neg (.term ⟨0, 1, 0, 0, 0⟩ 1 (by decide)))
      (.term ⟨0, 0, 1, 0, 0⟩ 2 (by decide))),
    q.y2, ?_⟩
  simp only [col]
  ring

private theorem cert6 (q : Chart R) : Witness q ⟨1, 0, 0, 0, 0⟩ 3 0 1 4 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 1, 0, 0, 0⟩) +
    (q.T ^ 2 * col q ⟨0, 0, 1, 0, 0⟩) +
    -(q.T ^ 3 * col q ⟨0, 0, 0, 1, 0⟩),
    (.add (.add (.neg (.term ⟨0, 1, 0, 0, 0⟩ 1 (by decide)))
      (.term ⟨0, 0, 1, 0, 0⟩ 2 (by decide)))
      (.neg (.term ⟨0, 0, 0, 1, 0⟩ 3 (by decide)))),
    -q.y3, ?_⟩
  simp only [col]
  ring

private theorem cert7 (q : Chart R) : Witness q ⟨1, 1, 0, 0, 0⟩ 2 0 1 4 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 2, 0, 0, 0⟩) +
    (q.T ^ 2 * col q ⟨0, 1, 1, 0, 0⟩) +
    -(q.T ^ 2 * col q ⟨1, 0, 0, 1, 0⟩),
    (.add (.add (.neg (.term ⟨0, 2, 0, 0, 0⟩ 1 (by decide)))
      (.term ⟨0, 1, 1, 0, 0⟩ 2 (by decide)))
      (.neg (.term ⟨1, 0, 0, 1, 0⟩ 2 (by decide)))),
    q.y1 * q.y2 +
    -q.y0 * q.y3, ?_⟩
  simp only [col]
  ring

private theorem cert8 (q : Chart R) : Witness q ⟨1, 0, 1, 0, 0⟩ 2 0 1 4 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 1, 1, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 0, 0, 1, 0⟩) +
    (q.T ^ 2 * col q ⟨0, 0, 2, 0, 0⟩) +
    -(q.T ^ 2 * col q ⟨0, 1, 0, 1, 0⟩),
    (.add (.add (.add (.neg (.term ⟨0, 1, 1, 0, 0⟩ 1 (by decide)))
      (.term ⟨1, 0, 0, 1, 0⟩ 1 (by decide)))
      (.term ⟨0, 0, 2, 0, 0⟩ 2 (by decide)))
      (.neg (.term ⟨0, 1, 0, 1, 0⟩ 2 (by decide)))),
    q.y2 * q.y2 +
    -q.y1 * q.y3, ?_⟩
  simp only [col]
  ring

private theorem cert9 (q : Chart R) : Witness q ⟨1, 0, 0, 0, 0⟩ 4 1 1 5 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 1, 0, 0, 0⟩) +
    (q.T ^ 2 * col q ⟨0, 0, 1, 0, 0⟩) +
    -(q.T ^ 3 * col q ⟨0, 0, 0, 1, 0⟩) +
    (q.T ^ 4 * col q ⟨0, 0, 0, 0, 1⟩),
    (.add (.add (.add (.neg (.term ⟨0, 1, 0, 0, 0⟩ 1 (by decide)))
      (.term ⟨0, 0, 1, 0, 0⟩ 2 (by decide)))
      (.neg (.term ⟨0, 0, 0, 1, 0⟩ 3 (by decide))))
      (.term ⟨0, 0, 0, 0, 1⟩ 4 (by decide))),
    q.y4, ?_⟩
  simp only [col]
  ring

private theorem cert10 (q : Chart R) : Witness q ⟨1, 1, 0, 0, 0⟩ 3 1 1 5 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 2, 0, 0, 0⟩) +
    (q.T ^ 2 * col q ⟨0, 1, 1, 0, 0⟩) +
    -(q.T ^ 3 * col q ⟨0, 1, 0, 1, 0⟩) +
    (q.T ^ 3 * col q ⟨1, 0, 0, 0, 1⟩),
    (.add (.add (.add (.neg (.term ⟨0, 2, 0, 0, 0⟩ 1 (by decide)))
      (.term ⟨0, 1, 1, 0, 0⟩ 2 (by decide)))
      (.neg (.term ⟨0, 1, 0, 1, 0⟩ 3 (by decide))))
      (.term ⟨1, 0, 0, 0, 1⟩ 3 (by decide))),
    -q.y1 * q.y3 +
    q.y0 * q.y4, ?_⟩
  simp only [col]
  ring

private theorem cert11 (q : Chart R) : Witness q ⟨1, 0, 1, 0, 0⟩ 3 1 1 5 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 1, 1, 0, 0⟩) +
    (q.T ^ 2 * col q ⟨0, 0, 2, 0, 0⟩) +
    -(q.T ^ 2 * col q ⟨1, 0, 0, 0, 1⟩) +
    -(q.T ^ 3 * col q ⟨0, 0, 1, 1, 0⟩) +
    (q.T ^ 3 * col q ⟨0, 1, 0, 0, 1⟩),
    (.add (.add (.add (.add (.neg (.term ⟨0, 1, 1, 0, 0⟩ 1 (by decide)))
      (.term ⟨0, 0, 2, 0, 0⟩ 2 (by decide)))
      (.neg (.term ⟨1, 0, 0, 0, 1⟩ 2 (by decide))))
      (.neg (.term ⟨0, 0, 1, 1, 0⟩ 3 (by decide))))
      (.term ⟨0, 1, 0, 0, 1⟩ 3 (by decide))),
    -q.y2 * q.y3 +
    q.y1 * q.y4, ?_⟩
  simp only [col]
  ring

private theorem cert12 (q : Chart R) : Witness q ⟨1, 2, 0, 0, 0⟩ 2 1 1 5 := by
  refine ⟨-(q.T ^ 1 * col q ⟨0, 3, 0, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨2, 0, 0, 1, 0⟩) +
    (q.T ^ 2 * col q ⟨0, 2, 1, 0, 0⟩) +
    -(q.T ^ 2 * col q ⟨1, 1, 0, 1, 0⟩) +
    -(q.T ^ 2 * col q ⟨1, 1, 0, 1, 0⟩) +
    (q.T ^ 2 * col q ⟨2, 0, 0, 0, 1⟩),
    (.add (.add (.add (.add (.add (.neg (.term ⟨0, 3, 0, 0, 0⟩ 1 (by decide)))
      (.term ⟨2, 0, 0, 1, 0⟩ 1 (by decide)))
      (.term ⟨0, 2, 1, 0, 0⟩ 2 (by decide)))
      (.neg (.term ⟨1, 1, 0, 1, 0⟩ 2 (by decide))))
      (.neg (.term ⟨1, 1, 0, 1, 0⟩ 2 (by decide))))
      (.term ⟨2, 0, 0, 0, 1⟩ 2 (by decide))),
    q.y1 * q.y1 * q.y2 +
    -2 * q.y0 * q.y1 * q.y3 +
    q.y0 * q.y0 * q.y4, ?_⟩
  simp only [col]
  ring

private theorem cert13 (q : Chart R) : Witness q ⟨1, 1, 1, 0, 0⟩ 2 1 1 5 := by
  refine ⟨-(q.T ^ 0 * col q ⟨2, 0, 0, 1, 0⟩) +
    -(q.T ^ 1 * col q ⟨0, 2, 1, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 1, 0, 1, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 1, 0, 1, 0⟩) +
    -(q.T ^ 1 * col q ⟨2, 0, 0, 0, 1⟩) +
    (q.T ^ 2 * col q ⟨0, 1, 2, 0, 0⟩) +
    -(q.T ^ 2 * col q ⟨0, 2, 0, 1, 0⟩) +
    -(q.T ^ 2 * col q ⟨1, 0, 1, 1, 0⟩) +
    (q.T ^ 2 * col q ⟨1, 1, 0, 0, 1⟩),
    (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.term ⟨2, 0, 0, 1, 0⟩ 0 (by decide)))
      (.neg (.term ⟨0, 2, 1, 0, 0⟩ 1 (by decide))))
      (.term ⟨1, 1, 0, 1, 0⟩ 1 (by decide)))
      (.term ⟨1, 1, 0, 1, 0⟩ 1 (by decide)))
      (.neg (.term ⟨2, 0, 0, 0, 1⟩ 1 (by decide))))
      (.term ⟨0, 1, 2, 0, 0⟩ 2 (by decide)))
      (.neg (.term ⟨0, 2, 0, 1, 0⟩ 2 (by decide))))
      (.neg (.term ⟨1, 0, 1, 1, 0⟩ 2 (by decide))))
      (.term ⟨1, 1, 0, 0, 1⟩ 2 (by decide))),
    q.y1 * q.y2 * q.y2 +
    -q.y1 * q.y1 * q.y3 +
    -q.y0 * q.y2 * q.y3 +
    q.y0 * q.y1 * q.y4, ?_⟩
  simp only [col]
  ring

private theorem cert14 (q : Chart R) : Witness q ⟨1, 0, 2, 0, 0⟩ 2 1 1 5 := by
  refine ⟨-(q.T ^ 0 * col q ⟨1, 1, 0, 1, 0⟩) +
    -(q.T ^ 1 * col q ⟨0, 1, 2, 0, 0⟩) +
    (q.T ^ 1 * col q ⟨0, 2, 0, 1, 0⟩) +
    (q.T ^ 1 * col q ⟨1, 0, 1, 1, 0⟩) +
    -(q.T ^ 1 * col q ⟨1, 1, 0, 0, 1⟩) +
    (q.T ^ 2 * col q ⟨0, 0, 3, 0, 0⟩) +
    -(q.T ^ 2 * col q ⟨0, 1, 1, 1, 0⟩) +
    -(q.T ^ 2 * col q ⟨0, 1, 1, 1, 0⟩) +
    (q.T ^ 2 * col q ⟨0, 2, 0, 0, 1⟩) +
    (q.T ^ 2 * col q ⟨1, 0, 0, 2, 0⟩) +
    -(q.T ^ 2 * col q ⟨1, 0, 1, 0, 1⟩),
    (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
      (.neg (.term ⟨1, 1, 0, 1, 0⟩ 0 (by decide)))
      (.neg (.term ⟨0, 1, 2, 0, 0⟩ 1 (by decide))))
      (.term ⟨0, 2, 0, 1, 0⟩ 1 (by decide)))
      (.term ⟨1, 0, 1, 1, 0⟩ 1 (by decide)))
      (.neg (.term ⟨1, 1, 0, 0, 1⟩ 1 (by decide))))
      (.term ⟨0, 0, 3, 0, 0⟩ 2 (by decide)))
      (.neg (.term ⟨0, 1, 1, 1, 0⟩ 2 (by decide))))
      (.neg (.term ⟨0, 1, 1, 1, 0⟩ 2 (by decide))))
      (.term ⟨0, 2, 0, 0, 1⟩ 2 (by decide)))
      (.term ⟨1, 0, 0, 2, 0⟩ 2 (by decide)))
      (.neg (.term ⟨1, 0, 1, 0, 1⟩ 2 (by decide)))),
    q.y2 * q.y2 * q.y2 +
    -2 * q.y1 * q.y2 * q.y3 +
    q.y1 * q.y1 * q.y4 +
    q.y0 * q.y3 * q.y3 +
    -q.y0 * q.y2 * q.y4, ?_⟩
  simp only [col]
  ring

private theorem Plan.sound (h : Plan e z c u k) (q : Chart R) :
    Witness q e z c u k := by
  induction h with
  | base j => exact Witness.base q j
  | pair _ _ h₁ h₂ => exact h₁.pair h₂
  | p0 => exact cert0 q
  | p1 => exact cert1 q
  | p2 => exact cert2 q
  | p3 => exact cert3 q
  | p4 => exact cert4 q
  | p5 => exact cert5 q
  | p6 => exact cert6 q
  | p7 => exact cert7 q
  | p8 => exact cert8 q
  | p9 => exact cert9 q
  | p10 => exact cert10 q
  | p11 => exact cert11 q
  | p12 => exact cert12 q
  | p13 => exact cert13 q
  | p14 => exact cert14 q


/-- Homogeneous support, with a cap X(t) on the number of nonzero-order factors. -/
structure Caps where
  V : ℕ
  W : ℕ → ℕ
  c : ℕ
  X : ℕ → ℕ

def Fits (s : Caps) (e : Jet) : Prop :=
  e.total ≤ s.V ∧ e.wt ≤ s.W e.total ∧ e.r ≤ s.c ∧ e.pos ≤ s.X e.total

instance (s : Caps) (e : Jet) : Decidable (Fits s e) := by
  unfold Fits
  infer_instance

def jets (s : Caps) : Finset Jet :=
  let B := range (s.V + 1)
  ((B ×ˢ B ×ˢ B ×ˢ B ×ˢ B).image
    (fun p => (⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩ : Jet))).filter (Fits s)

@[simp] theorem mem_jets {s : Caps} : e ∈ jets s ↔ Fits s e := by
  simp only [jets, mem_filter, mem_image, mem_product, mem_range]
  refine ⟨fun h => h.2, fun hf => ⟨?_, hf⟩⟩
  refine ⟨(e.b,e.i,e.j,e.a,e.r), ?_, rfl⟩
  have := hf.1
  simp only [Jet.total, Jet.pos] at this
  dsimp only
  omega

/-- A purely combinatorial lower bound on contact from a product of elementary rules. -/
def Reaches (s : Caps) (e : Jet) (n : ℕ) : Prop :=
  ∃ z c u k, Plan e z c u k ∧ n ≤ k ∧
    e.wt + z ≤ s.W e.total ∧ e.r + c ≤ s.c ∧ e.pos + u ≤ s.X e.total

open Classical in
def depth (s : Caps) (m : ℕ) (e : Jet) : ℕ :=
  Nat.findGreatest (Reaches s e) m

theorem depth_spec {s : Caps} (he : Fits s e) (m : ℕ) :
    Reaches s e (depth s m e) := by
  classical
  unfold depth
  apply Nat.findGreatest_spec (Nat.zero_le m)
  exact ⟨0, 0, 0, e.b, .base e, Nat.zero_le _, he.2.1, he.2.2.1, he.2.2.2⟩

theorem depth_ge {s : Caps} {m n : ℕ} (hn : n ≤ m) (h : Reaches s e n) :
    n ≤ depth s m e := by
  classical
  unfold depth
  exact Nat.le_findGreatest hn h

/-- Number of remaining parameter powers after reduction. -/
def budget (s : Caps) (m : ℕ) : ℕ :=
  ∑ j : ↥(jets s), (m - depth s m j.val)

private def remaining (s : Caps) (e : Jet) : ℕ :=
  (s.W e.total - e.wt) * (3 * s.V + 1) + (3 * s.V - e.tie)

private theorem decreases {s : Caps} (he : Fits s e)
    (hz : e.wt + z ≤ s.W e.total) (hl : e.Later z c u g) :
    remaining s g < remaining s e := by
  have ht := he.1
  have hb : e.tie ≤ 3 * s.V ∧ g.tie ≤ 3 * s.V := by
    have h := hl.1
    simp only [Jet.total, Jet.tie, Jet.pos] at h ht ⊢
    omega
  unfold remaining
  rw [hl.1]
  unfold Jet.Later at hl
  by_cases h : e.wt < g.wt
  · have hm := Nat.mul_le_mul_right (3 * s.V + 1)
      (show s.W e.total - g.wt + 1 ≤ s.W e.total - e.wt by omega)
    rw [Nat.add_mul, one_mul] at hm
    omega
  · rw [show g.wt = e.wt by omega]
    omega

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

private theorem Tail.map_mem (hv : Tail q e z c u v) (f : R →+ M)
    (S : Submodule F M) (n : ℕ)
    (step : ∀ j, e.Later z c u j → ∀ l : ℕ, f (q.T ^ l * col q j) ∈ S) :
    f (q.T ^ n * v) ∈ S := by
  induction hv with
  | zero => rw [mul_zero, map_zero]; exact S.zero_mem
  | term j l hj => rw [← mul_assoc, ← pow_add]; exact step j hj _
  | add _ _ i j => rw [mul_add, map_add]; exact S.add_mem i j
  | neg _ i => rw [mul_neg, map_neg]; exact S.neg_mem i

/-- All translated forward columns with unrestricted powers of the local parameter. -/
def output (s : Caps) (q : Chart R) (f : R →+ M) : Set M :=
  {y | ∃ e, Fits s e ∧ ∃ n : ℕ, f (q.T ^ n * col q e) = y}

/-- The span of all allowed forward columns after any additive readout killing
multiples of T^m has dimension at most the combinatorial budget. In particular,
f can read all coefficients with parameter degree strictly below m. -/
theorem rank_le_budget (s : Caps) (m : ℕ) (q : Chart R) (f : R →+ M)
    (hf : ∀ P : R, q.T ^ m ∣ P → f P = 0) :
    finrank F (Submodule.span F (output s q f)) ≤ budget s m := by
  classical
  let J := Σ j : ↥(jets s), Fin (m - depth s m j.val)
  let vec : J → M := fun j => f (q.T ^ j.2.val * col q j.1.val)
  let S := Submodule.span F (Set.range vec)
  have red (e : Jet) (he : Fits s e) (n : ℕ) : f (q.T ^ n * col q e) ∈ S := by
    induction hn : remaining s e using Nat.strong_induction_on generalizing e n with
    | ind d ih =>
      by_cases h : n < m - depth s m e
      · exact Submodule.subset_span (show f (q.T ^ n * col q e) ∈ Set.range vec from
          ⟨⟨⟨e,mem_jets.mpr he⟩,⟨n,h⟩⟩, rfl⟩)
      obtain ⟨z,c,u,k,hp,hk,hz,hc,hu⟩ := depth_spec he m
      obtain ⟨v,hv,dv⟩ := Plan.sound hp q
      have kill : f (q.T ^ n * (col q e + v)) = 0 := by
        apply hf
        apply dvd_trans (pow_dvd_pow q.T (show m ≤ n + k by omega))
        rw [pow_add]
        exact mul_dvd_mul (dvd_refl _) dv
      rw [mul_add, map_add] at kill
      rw [eq_neg_of_add_eq_zero_left kill]
      apply S.neg_mem
      apply Tail.map_mem hv f S n
      intro j hj l
      have hj' : Fits s j := by
        have hh := hj.1
        unfold Fits
        rw [hh]
        have := he.1
        unfold Jet.Later at hj
        omega
      exact ih _ ((decreases he hz hj).trans_eq hn) j hj' l rfl
  have le : Submodule.span F (output s q f) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,n,rfl⟩
    exact red e he n
  let : Module.Finite F S := Module.Finite.span_of_finite F (Set.finite_range vec)
  refine (Submodule.finrank_mono le).trans ?_
  change (Set.range vec).finrank F ≤ _
  refine (finrank_range_le_card (R := F) vec).trans ?_
  simp only [J, Fintype.card_sigma, Fintype.card_fin, budget, le_refl]

#print axioms rank_le_budget

end
end ProximityGap.LayeredTriangularContact
