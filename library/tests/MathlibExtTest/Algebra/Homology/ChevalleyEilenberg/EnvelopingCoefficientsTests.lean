/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.RightCoefficients
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic

/-!
# Signed right enveloping coefficients over `ZMod 6`

The elementary matrices in the two directions detect the order of right multiplication. The
negative Lie action on the opposite regular module gives the same signed matrix value.
-/

noncomputable section

open CategoryTheory ChevalleyEilenberg

namespace MathlibExtTest.EnvelopingCoefficients

private abbrev R := ZMod 6
private instance : Fact (1 < 6) := ⟨by decide⟩
private abbrev Mat := Matrix (Fin 2) (Fin 2) R
private instance : LieRing Mat := LieRing.ofAssociativeRing
private instance : LieAlgebra R Mat := LieAlgebra.ofAssociativeAlgebra
private abbrev U := UniversalEnvelopingAlgebra R Mat
private def x : Mat := !![0, 1; 0, 0]
private def y : Mat := !![0, 0; 1, 0]
private def eval : U →ₐ[R] Mat :=
  UniversalEnvelopingAlgebra.lift R (LieHom.id : Mat →ₗ⁅R⁆ Mat)
private lemma eval_ι (a : Mat) : eval (UniversalEnvelopingAlgebra.ι R a) = a :=
  UniversalEnvelopingAlgebra.lift_ι_apply R (LieHom.id : Mat →ₗ⁅R⁆ Mat) a

example : (2 : R) * 3 = 0 ∧ (2 : R) ≠ 0 ∧ (3 : R) ≠ 0 := by decide
example : eval ((rightRegularLieRingModule R Mat).bracket x
    (UniversalEnvelopingAlgebra.ι R y)) = -(y * x) := by
  change eval (-(UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x)) = _
  rw [map_neg, map_mul, eval_ι, eval_ι]

example : UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x ≠
    UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y := by
  intro h
  have hc := congrArg (fun a : U => eval a) h
  rw [map_mul, eval_ι, eval_ι, map_mul, eval_ι, eval_ι] at hc
  exact (by decide : y * x ≠ x * y) hc

example :
    eval (MulOpposite.unop
      ((rightCoefficientLieRingModule R Mat (ModuleCat.of Uᵐᵒᵖ Uᵐᵒᵖ)).bracket x
        (MulOpposite.op (UniversalEnvelopingAlgebra.ι R y)))) = -(y * x) := by
  rw [rightCoefficientLieRingModule_bracket_op, MulOpposite.unop_op]
  change eval (-(UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x)) = _
  rw [map_neg, map_mul, eval_ι, eval_ι]

end MathlibExtTest.EnvelopingCoefficients
