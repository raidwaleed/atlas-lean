/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.ComplementarySandwich
import MathlibExt.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.ComplementarySqrt

/-! # Complementary squares and sandwich limits -/

open Filter
open scoped Topology

example {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : IsSelfAdjoint a) (h : ‖a‖ ≤ 1) :
    a * a + CFC.sqrt (1 - a ^ 2) * CFC.sqrt (1 - a ^ 2) = 1 ∧
    ‖CFC.sqrt (1 - a ^ 2)‖ ≤ 1 := by
  refine ⟨?_, CFC.norm_sqrt_one_sub_sq_le_one ha h⟩
  rw [CFC.sqrt_one_sub_sq_mul_self ha h, ← pow_two, add_sub_cancel]

-- Only the second family needs to be self-adjoint.
example {A ι : Type*} [NormedRing A] [StarRing A] [CStarRing A] {l : Filter ι}
    {u v : ι → A} {a b : A} (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hstar : ∀ i, IsSelfAdjoint (v i)) (hp : ∀ i, u i * u i + v i * v i = 1)
    (h₁ : Tendsto (fun i ↦ u i * a - a * u i) l (𝓝 0))
    (h₂ : Tendsto (fun i ↦ v i * a - a * v i) l (𝓝 0))
    (h : Tendsto (fun i ↦ u i * (a - b)) l (𝓝 (a - b))) :
    Tendsto (fun i ↦ u i * a * u i + v i * b * v i - a) l (𝓝 0) := by
  apply tendsto_sub_nhds_zero_iff.mpr
  exact CStarRing.tendsto_complementary_sandwich
    ⟨1, eventually_map.mpr (Eventually.of_forall hu)⟩
    ⟨1, eventually_map.mpr (Eventually.of_forall hv)⟩ hstar hp h₁ h₂ h tendsto_const_nhds
