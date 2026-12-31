/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.CurvatureIdentities
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! # Tests for pair symmetry and the first Bianchi identity -/

-- Characteristic three is allowed, with no inner product or dimension hypothesis.
example {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (T : V →ₗ[ZMod 3] V →ₗ[ZMod 3] V →ₗ[ZMod 3] V →ₗ[ZMod 3] ZMod 3)
    (hl : ∀ a b c d, T a b c d = -T b a c d)
    (hr : ∀ a b c d, T a b c d = -T a b d c)
    (hcyc : ∀ a b c d, T a b c d + T a c d b + T a d b c = 0) (x y z w : V) :
    T x y z w = T z w x y ∧ T x y z w + T y z x w + T z x y w = 0 := by
  let : NeZero (2 : ZMod 3) := ⟨by decide⟩
  obtain ⟨pair, cyclic⟩ := CurvatureIdentities.pair_and_cyclic T hl hr hcyc
  exact ⟨pair x y z w, cyclic x y z w⟩

open AlgebraicCurvatureTensor

-- Check the real criterion on the constant-curvature form without assuming pair symmetry.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℝ) :
    IsAlgebraicCurvatureTensor (constantCurvature (V := V) k) := by
  apply IsAlgebraicCurvatureTensor.of_bianchi_last
  · intros; simp only [constantCurvature_apply]; ring
  · intros; simp only [constantCurvature_apply]; ring
  · intro a b c d
    simp only [constantCurvature_apply]
    rw [real_inner_comm c b, real_inner_comm d b, real_inner_comm d c]
    ring
