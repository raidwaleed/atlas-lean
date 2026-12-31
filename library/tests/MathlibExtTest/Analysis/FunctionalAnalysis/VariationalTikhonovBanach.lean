/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.VariationalTikhonovBanach

/-!
# Tests for convex variational Tikhonov regularization in Banach spaces

A concrete `Setting` on `ℝ` (norm topology, identity operator, `p = 2`, zero penalty), the
value of the functional there, an `ℛ`-minimizing solution, and two facts about any setting:
for `α > 0` the functional is `⊤` off the effective domain, while for `α ≤ 0` the penalty drops
out (the case outside the method's range `α > 0`).
-/

open Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Analysis.FunctionalAnalysis.VariationalTikhonovBanach

namespace MathlibExtTest.Analysis.FunctionalAnalysis.VariationalTikhonovBanach

/-- The setting on `ℝ` with the norm topology as `τ`, the identity operator, `p = 2` and the
zero penalty. -/
noncomputable def zeroSetting : Setting ℝ ℝ where
  A := ContinuousLinearMap.id ℝ ℝ
  τ := inferInstance
  norm_le_τ := le_rfl
  seqContinuous_τ_weak u x hu φ := (φ.continuous.tendsto x).comp hu
  p := 2
  one_le_p := by norm_num
  R := fun _ => 0
  convexOn_R := convexOn_const 0 convex_univ
  seqLSC_R _ _ _ := bot_le
  nonempty_effectiveDomain := ⟨0, by simp [effectiveDomain]⟩

-- Outside the structure, `τ` is compared with the norm topology of `X`, not with itself.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (S : Setting X Y) :
    (inferInstance : TopologicalSpace X) ≤ S.τ :=
  S.norm_le_τ

-- Every `τ`-open set is open for the norm topology of `X`.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (S : Setting X Y) (s : Set X)
    (hs : IsOpen[S.τ] s) : IsOpen s :=
  S.norm_le_τ s hs

-- The operator is continuous for the norm topologies of `X` and `Y`.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (S : Setting X Y) :
    Continuous (S.A : X → Y) :=
  S.A.continuous

-- The functional of the zero setting is half the squared misfit.
example (α y x : ℝ) :
    zeroSetting.tikhonovFunctional α y x = ENNReal.ofReal (1 / 2 * ‖x - y‖ ^ (2 : ℝ)) := by
  simp [Setting.tikhonovFunctional, zeroSetting]

-- With the zero penalty, every exact solution is `ℛ`-minimizing.
example (y : ℝ) : zeroSetting.IsRMinimizingSolution y y := by
  refine ⟨by simp [effectiveDomain, zeroSetting], rfl, ?_⟩
  exact le_antisymm bot_le (iInf₂_le y ⟨by simp [effectiveDomain, zeroSetting], rfl⟩)

-- An `ℛ`-minimizing solution exists only for data in `A(𝒟(ℛ))`.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (S : Setting X Y) {y : Y} {x : X}
    (h : S.IsRMinimizingSolution y x) : y ∈ S.A '' effectiveDomain S.R :=
  ⟨x, h.1, h.2.1⟩

-- For `α > 0` the functional is `⊤` off the effective domain.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (S : Setting X Y) {α : ℝ}
    (hα : 0 < α) (y : Y) {x : X} (hx : x ∉ effectiveDomain S.R) :
    S.tikhonovFunctional α y x = ⊤ := by
  have hR : S.R x = ⊤ := by simpa [effectiveDomain] using hx
  simp [Setting.tikhonovFunctional, hR, hα]

-- For `α ≤ 0` the penalty drops out, even where it is infinite: the range `α > 0` matters.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (S : Setting X Y) {α : ℝ}
    (hα : α ≤ 0) (y : Y) (x : X) :
    S.tikhonovFunctional α y x = ENNReal.ofReal (1 / S.p * ‖S.A x - y‖ ^ S.p) := by
  simp [Setting.tikhonovFunctional, ENNReal.ofReal_of_nonpos hα]

end MathlibExtTest.Analysis.FunctionalAnalysis.VariationalTikhonovBanach
