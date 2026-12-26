/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.ResolvedNativeCotangentForms
import Mathlib.Tactic.Linter.Lint

open CategoryTheory Opposite
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
open scoped Simplicial KaehlerDifferential

universe u

variable {k : Type u} [CommRing k]

-- In simplicial degree zero there is one shuffle, with sign one.
private theorem formScalarShuffle_zero_zero {B : SAlg k} (F : SimplicialDRModel B)
    (b : B.obj (op ⦋0⦌)) (w : ⋀[B.obj (op ⦋0⦌)]^1 (Ω[B.obj (op ⦋0⦌)⁄k])) :
    formScalarShuffle F 0 0 b w = b • w := by
  let s₀ : Shuffle 0 0 := ⟨∅, rfl⟩
  have h (s : Shuffle 0 0) : s = s₀ :=
    Subtype.ext (Finset.eq_empty_of_forall_notMem fun i => i.elim0)
  have h' (f : ⦋0⦌ ⟶ ⦋0⦌) : f = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  have e₁ : (B.map (leftProjection s₀).op).hom b = b := by
    rw [h' (leftProjection s₀), op_id, B.map_id]
    rfl
  have e₂ : formPull F (rightProjection s₀).op w = w := by
    unfold formPull
    rw [h' (rightProjection s₀), op_id, (F.forms 1).map_id]
    exact Iso.inv_hom_id_apply (F.termIso 1 (op ⦋0⦌)) w
  have e₃ : (-1 : k) ^ inversions s₀ = 1 := by
    rw [show inversions s₀ = 0 from rfl, pow_zero]
  refine (Finset.sum_eq_single s₀ (fun s _ hs => absurd (h s) hs)
    fun hs => absurd (Finset.mem_univ _) hs).trans ?_
  refine (congrArg (· • _) e₃).trans ((one_smul _ _).trans ?_)
  exact (congrArg (· • _) e₁).trans (congrArg (b • ·) e₂)

variable [Algebra ℚ k] (Q : AlgebraReplacementFunctor k) (N : ShuffleAlgebraFunctor k)
    (D : AffineDRSystem Q) (A : SAlg k)

-- In simplicial degree zero a function acts by multiplying the form.
example : let C := resolved_native_cotangent_forms k Q N D A
    ∀ (a : (N.functor.obj (Q.functor.obj A)).X.X (-((0 : ℕ) : ℤ)))
      (z : (value _ PUnit.unit C.module.obj).X (-((0 : ℕ) : ℤ))),
      formCoefficient (D.forms A) 1 0 (C.value.hom.f _
        (moduleAction C.module.obj (op PUnit.unit) a (by omega) z)) =
        coefficient (Q.functor.obj A) 0 ((N.model (Q.functor.obj A)).complexIso.hom.f _ a) •
          (show ⋀[(Q.functor.obj A).obj (op ⦋0⦌)]^1 (Ω[(Q.functor.obj A).obj (op ⦋0⦌)⁄k]) from
            formCoefficient (D.forms A) 1 0 (C.value.hom.f _ z)) := fun a z =>
  ((resolved_native_cotangent_forms k Q N D A).action 0 0 a z).trans
    (formScalarShuffle_zero_zero _ _ _)

-- The module lifts against surjective quasi-isomorphisms of DG modules.
example {M P : RightModule k (coefficientCategory N (Q.functor.obj A))} (p : M ⟶ P)
    (hp : IsModuleTrivialFibration p)
    (f : (resolved_native_cotangent_forms k Q N D A).module.obj ⟶ P) : ∃ g, g ≫ p = f :=
  (resolved_native_cotangent_forms k Q N D A).module.property M P p hp f

#print axioms resolved_native_cotangent_forms

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.ResolvedNativeCotangentForms
