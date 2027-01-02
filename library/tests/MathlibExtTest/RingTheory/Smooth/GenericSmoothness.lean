/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Smooth.GenericSmoothness
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.FiniteType

/-!
# Tests for generic smoothness in characteristic zero

The closed immersion of the origin into the affine line is not smooth, but it becomes smooth after
inverting a nonzero polynomial. The theorem gives such a polynomial.
-/

@[expose] public section

open Polynomial

namespace MathlibExt.RingTheory

universe u

example {k : Type u} [Field k] [CharZero k] :
    letI : Algebra k[X] k := (evalRingHom 0).toAlgebra
    ∃ s : k[X], s ≠ 0 ∧ Algebra.Smooth k[X] (Localization.Away (algebraMap k[X] k s)) := by
  let : Algebra k[X] k := (evalRingHom 0).toAlgebra
  have : IsScalarTower k k[X] k := .of_algebraMap_eq fun c ↦ (eval_C (x := (0 : k)) (a := c)).symm
  have : Algebra.FiniteType k[X] k :=
    .of_surjective (Algebra.ofId k[X] k) fun c ↦ ⟨C c, eval_C⟩
  have : Algebra.Smooth k k := ⟨inferInstance, inferInstance⟩
  exact exists_smooth_localizationAway_algebraMap (k := k)

end MathlibExt.RingTheory
