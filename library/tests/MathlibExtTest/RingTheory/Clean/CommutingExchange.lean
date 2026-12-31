/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Clean.CommutingExchange
import Mathlib.Data.ZMod.Basic

open MathlibExt

/-- A unipotent unit need not equal `1`: in `ℤ/4ℤ` the deviation of `3` is nonzero. -/
example : (3 : ZMod 4) - 1 ≠ 0 ∧ IsNilpotent ((3 : ZMod 4) - 1) := by
  have h : ∀ a : ZMod 4, ∃ e u : ZMod 4, a = e + u ∧ e * e = e ∧ u ^ 2 = 0 := by decide
  have hd : ∀ a : ZMod 4,
      ∃ e u, a = e + u ∧ e * e = e ∧ Commute e u ∧ IsNilpotent u := by
    intro a
    obtain ⟨e, u, ha, he, hu⟩ := h a
    exact ⟨e, u, ha, he, Commute.all e u, 2, hu⟩
  have hunit : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  exact ⟨by decide, (commuting_nilpotent_exchange hd).2 3 hunit⟩

/-- The quotient exchange conclusion does not require a nonzero ring. -/
example {R : Type*} [Ring R] [Subsingleton R] (a : R ⧸ Ring.jacobson R) :
    ∃ e b c, e * e = e ∧ e = b * a ∧ 1 - e = c * (1 - a) := by
  have h : ∀ x : R, ∃ e u, x = e + u ∧ e * e = e ∧ Commute e u ∧ IsNilpotent u :=
    fun x ↦ ⟨0, 0, Subsingleton.elim _ _, zero_mul _, Commute.refl _, IsNilpotent.zero⟩
  exact (jacobson_commuting_nilpotent_exchange h).2.2.1 a
