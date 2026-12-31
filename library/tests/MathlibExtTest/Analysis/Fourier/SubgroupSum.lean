/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.SubgroupSum

/-! # Tests for the subgroup Gauss sum bound -/

variable {E : Type*} [Field E] [Fintype E] (χ : MulChar E ℂ) (hχ : χ ≠ 1)

include hχ

/-- The trivial additive character gives the untwisted sum on any additive subgroup. -/
example (V : AddSubgroup E) [Fintype V] :
    ‖∑ x : V, χ (x : E)‖ ≤ Real.sqrt (Fintype.card E) := by
  simpa using FiniteField.norm_gaussSum_addSubgroup χ hχ V 0

/-- The full additive subgroup recovers the whole-field bound. -/
example (η : AddChar E ℂ) : ‖gaussSum χ η‖ ≤ Real.sqrt (Fintype.card E) := by
  classical
  let V := (⊤ : AddSubgroup E)
  have he : (∑ x : V, χ (x : E) * η (x : E)) = gaussSum χ η :=
    Equiv.sum_comp AddSubgroup.topEquiv.toEquiv (fun x : E ↦ χ x * η x)
  rw [← he]
  exact FiniteField.norm_gaussSum_addSubgroup χ hχ V (η.compAddMonoidHom V.subtype)
