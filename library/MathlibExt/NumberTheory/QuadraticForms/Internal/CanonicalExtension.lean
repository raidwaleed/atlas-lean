/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TernaryStages
import MathlibExt.NumberTheory.QuadraticForms.Internal.InitialPoint
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normalisation of the fourth generator

Fix a symmetric ternary polar matrix of nonzero determinant. Two extensions of the same
bordered determinant represent the same values if their shifts agree up to sign modulo the
ternary determinant. This avoids transporting the local solution or the mark uniqueness
certificate between extensions.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Extension

/- The equivalence checked for each raw fourth pairing against a canonical row. -/
def sameKey (A C : Extension) : Prop :=
  C.T = A.T ∧ C.discriminant = A.discriminant ∧
    ∃ e : ℤ, e ^ 2 = 1 ∧ ∀ i, A.T.det ∣ e * C.shift 1 i - A.shift 1 i

/- The conclusion to transport from the normalised row to the original extension. -/
def represents (A : Extension) (m : ℕ) : Prop := ∃ x w, A.value x w = 2 * m

private theorem marked_of_value {A : Extension} {m : ℕ} {x : Fin 3 → ℤ} {w : ℤ}
    (hs : A.T.IsSymm) (hx : A.value x w = 2 * m) : A.marked m w := by
  have ht : A.T.map (fun n => (n : ℤ)) = A.T := by ext; simp
  have hq := eval_shift (K := ℤ) (A := A) (m := m) (w := w) hs x (by
    simpa only [ht, Int.cast_id, value] using hx)
  refine ⟨A.T.det • x + A.shift w, ?_, ?_⟩
  · simpa only [ht, Int.cast_id] using hq
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_right]
    exact dvd_mul_right _ _

/- The marked representation is insensitive to a sign change of the shift class. -/
theorem sameKey.marked {A C : Extension} {m : ℕ} {w : ℤ} (h : A.sameKey C)
    (hc : C.marked m w) : A.marked m w := by
  obtain ⟨hT, hD, e, he, hshift⟩ := h
  obtain ⟨y, hy, hres⟩ := hc
  have hgamma : C.residual m w = A.residual m w := by rw [residual, residual, hD, hT]
  have heq : ∀ i, A.T.det ∣ e * C.shift w i - A.shift w i := by
    intro i
    have h1 := (hshift i).mul_left w
    simp only [shift, Pi.smul_apply, smul_eq_mul, one_mul] at h1 ⊢
    convert h1 using 1
    ring
  rw [hgamma, hT] at hy
  refine ⟨e • y, ?_, ?_⟩
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, he, one_mul, hy]
  · intro i
    have h1 := hres i
    rw [hT] at h1
    have h2 := dvd_add (h1.mul_left e) (heq i)
    change A.T.det ∣ e * y i - A.shift w i
    convert h2 using 1
    ring

/- For a symmetric ternary part of nonzero determinant, a natural number represented by an
extension with the same key is represented by the original extension. -/
theorem sameKey.represents {A C : Extension} {m : ℕ} (h : A.sameKey C)
    (hs : A.T.IsSymm) (hd : A.T.det ≠ 0) (hc : C.represents m) : A.represents m := by
  obtain ⟨x, w, hx⟩ := hc
  have hs' : C.T.IsSymm := by rw [h.1]; exact hs
  obtain ⟨z, hz⟩ := A.value_of_marked hs hd m w (h.marked (marked_of_value hs' hx))
  exact ⟨z, w, hz⟩

/- Local and arithmetic conditions sufficient to transfer a residual from a receiving lattice. -/
def admissibleResidual (S : Stage) (A : Extension) (m : ℕ) (w : ℤ) : Prop :=
  A.residual m w < 0 ∧ A.locallySoluble m w ∧ A.uniqueMark w ∧
    ∃ l : ℤ, 0 < l ∧ IsCoprime l A.T.det ∧ l ^ 2 ∣ A.residual m w ∧ S.allows (A.residual m w) l

/- A direct representation or a locally solvable residual satisfying the transfer conditions. -/
def covered (S : Stage) (A : Extension) (m : ℕ) : Prop :=
  A.represents m ∨ ∃ w, admissibleResidual S A m w

end NumberTheory.QuadraticForms.Internal.Extension
