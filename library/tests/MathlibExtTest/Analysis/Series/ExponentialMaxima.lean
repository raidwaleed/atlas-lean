/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.ExponentialMaxima

open MathlibExt

-- There is no empty-subset contribution, even when the ground set is empty.
example (w : ℕ → ℝ) (D : ℕ → Empty → ℝ) :
    (∑ s : {s : Finset Empty // s.Nonempty}, (-1 : ℝ) ^ (s.val.card - 1) *
      Real.exp (-(∑' j, w j * s.val.sup' s.property (D j)))) = 0 := by
  have : IsEmpty {s : Finset Empty // s.Nonempty} :=
    ⟨fun s => by obtain ⟨x, _⟩ := s.property; exact isEmptyElim x⟩
  exact Finset.sum_of_isEmpty _

-- For one element the only term has sign +1.
example (w : ℕ → ℝ) (D : ℕ → Unit → ℝ) :
    (∑ s : {s : Finset Unit // s.Nonempty}, (-1 : ℝ) ^ (s.val.card - 1) *
      Real.exp (-(∑' j, w j * s.val.sup' s.property (D j)))) =
      Real.exp (-(∑' j, w j * D j ())) := by
  let s : {s : Finset Unit // s.Nonempty} := ⟨{()}, Finset.singleton_nonempty _⟩
  have hs : Finset.univ = ({s} : Finset {s : Finset Unit // s.Nonempty}) := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.nonempty_iff_eq_singleton_default.mp t.property)
  rw [hs, Finset.sum_singleton]
  simp [s]

-- A maximum over two coordinates remains summable.
example (w : ℕ → ℝ) (D : ℕ → Bool → ℝ) (hw : ∀ j, 0 < w j)
    (hD : ∀ j x, 0 ≤ D j x) (hs : ∀ x, Summable (fun j => w j * D j x)) :
    Summable (fun j => w j * max (D j true) (D j false)) := by
  simpa [Finset.sup'_insert] using
    (alternating_exp_coordinate_max_nonneg w D hw hD hs).1 ⟨{true, false}, by simp⟩
