/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LocalSystemMonodromy

/-! Local loops act trivially even without assuming the frame open simply connected. -/

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels

variable {M : Type} [TopologicalSpace M] {G : CoefficientSheaf (M := M)}

example (h : LocallyConstantFinite G) {U : Opens M} {r : ℕ} (F : LocalCoefficientFrame G U r)
    {x : M} (p : Path x x) (hp : Set.range p ⊆ U) :
    stalkPathMap (native_local_system_monodromy G h).toStalkFunctorModel p =
      𝟙 (coefficientStalk G x) := by
  have hx : x ∈ U := hp ⟨0, p.source⟩
  let C := native_local_system_stalk_coordinates G U r F x hx
  ext v
  exact C.iso.injective ((native_local_system_monodromy G h).normalized U r F x x hx hx C C p hp v)
