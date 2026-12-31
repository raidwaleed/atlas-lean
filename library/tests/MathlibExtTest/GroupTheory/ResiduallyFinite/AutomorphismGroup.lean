/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite
import MathlibExt.GroupTheory.ResiduallyFinite.AutomorphismGroup

example : Group.ResiduallyFinite (MulAut Unit) := MulAut.residuallyFinite

-- The integers: `n` is nonzero modulo `|n| + 1` unless `n = 0`.
private instance instResiduallyFiniteInt : Group.ResiduallyFinite (Multiplicative ℤ) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun n hn => ?_
  refine ⟨Multiplicative (ZMod (n.toAdd.natAbs + 1)), inferInstance, inferInstance,
    (Int.castAddHom _).toMultiplicative, fun h => hn (toAdd_eq_zero.mp ?_)⟩
  have h : ((n.toAdd : ℤ) : ZMod (n.toAdd.natAbs + 1)) = 0 := h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact Int.eq_zero_of_abs_lt_dvd h (by rw [Int.abs_eq_natAbs]; omega)

example : Group.ResiduallyFinite (MulAut (Multiplicative ℤ)) := MulAut.residuallyFinite

example : Group.ResiduallyFinite (MulAut (FreeGroup (Fin 2))) := MulAut.residuallyFinite

-- The first theorem is false without finite generation.
example : ¬ ∀ (G : Type) [Group G] [Group.ResiduallyFinite G],
    Group.ResiduallyFinite (MulAut G) := by
  intro h
  obtain ⟨G, _, _, hG⟩ := Group.exists_residuallyFinite_not_residuallyFinite_mulAut
  exact hG (h G)
