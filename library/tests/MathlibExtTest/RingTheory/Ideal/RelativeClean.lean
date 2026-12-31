/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.RelativeClean
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.Algebra.Ring.Units

open RelativeClean

-- At a = 0 the summands are 1 and -1. Only the original element times 1 lies in the zero ideal.
example {K : Type*} [Field K] : relative (⊥ : Ideal K) ∧ clean K := by
  have h : relative (⊥ : Ideal K) := by
    apply (relative_clean_iff _).mpr
    intro a
    by_cases ha : a = 0
    · subst a
      exact ⟨1, -1, (add_neg_cancel _).symm, .one, isUnit_neg_one, by simp⟩
    · exact ⟨0, a, (zero_add _).symm, .zero, isUnit_iff_ne_zero.mpr ha, by simp⟩
  exact ⟨h, h.clean⟩

-- The definitions also apply when zero equals one.
example {R : Type*} [CommRing R] [Subsingleton R] : relative (⊤ : Ideal R) :=
  relative_top_iff.mpr fun _ ↦ ⟨1, 1, Subsingleton.elim _ _, .one, isUnit_one⟩
