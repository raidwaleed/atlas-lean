/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

import MathlibExt.Algebra.Homology.MixedComplex.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Functor.OfSequence
meta import Mathlib.Tactic.NormNum

/-!
# Integer parameter maps of mixed complexes

The two-term integer mixed complex has zero differential and B given by
multiplication by two from degree zero to degree one. Its successive
parameter maps are twice the identity. Assembly and evaluation retain
that scalar, and the scalar-three parameter transformation differs from
the identity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace MixedComplexParameterAssemblyTests

/-- The original category of integer modules. -/
private abbrev C := ModuleCat.{0} ℤ

/-- The actual integer rank-one object. -/
private def integerObject : C := ModuleCat.of ℤ ℤ

/-- The original scalar-two endomorphism. -/
private def scalarTwo : integerObject ⟶ integerObject := (2 : ℕ) • 𝟙 integerObject

/-- The value on one detects the nonzero original scalar-two map. -/
private lemma scalarTwo_ne_zero : scalarTwo ≠ 0 := by
  intro h
  let one : integerObject := by
    change ℤ
    exact (1 : ℤ)
  have hh := congrArg (fun f : integerObject ⟶ integerObject => f.hom one) h
  change (2 : ℕ) • (1 : ℤ) = 0 at hh
  norm_num [two_nsmul] at hh

/-- Only degrees zero and one contain the original rank-one object. -/
private def pairObject : ℕ → C
  | 0 => integerObject
  | 1 => integerObject
  | _ => 0

/-- The original chain complex has zero b-differential. -/
private def pairComplex : ChainComplex C ℕ where
  X := pairObject
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The actual mixed operator is scalar two in degree zero and zero elsewhere. -/
private def pairOperator : ∀ n, pairComplex.X n ⟶ pairComplex.X (n + 1)
  | 0 => scalarTwo
  | _ + 1 => 0

/-- The original maps give a mixed complex with its two endpoint equations. -/
private def mixed : MixedComplex C where
  underlying := pairComplex
  B := pairOperator
  B_sq n := by
    change pairOperator n ≫ (0 : pairComplex.X (n + 1) ⟶ pairComplex.X (n + 1 + 1)) = 0
    exact CategoryTheory.Limits.comp_zero
  B_b_zero := by
    change scalarTwo ≫ (0 : integerObject ⟶ integerObject) = 0
    exact CategoryTheory.Limits.comp_zero
  anticomm n := by
    change pairOperator (n + 1) ≫ (0 : pairComplex.X (n + 2) ⟶ pairComplex.X (n + 1)) +
      (0 : pairComplex.X (n + 1) ⟶ pairComplex.X n) ≫ pairOperator n = 0
    rw [CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp, zero_add]

/-- The actual nonzero scalar-two mixed map of the original integer two-term complex. -/
private def doubleMixed : mixed ⟶ mixed := (2 : ℕ) • 𝟙 mixed

/-- Its original degree-zero map is the scalar-two integer map. -/
private lemma doubleMixed_f_zero : doubleMixed.underlying.f 0 = scalarTwo := rfl

/-- The original mixed parameter step is nonzero. -/
private lemma doubleMixed_ne_zero : doubleMixed ≠ 0 := by
  intro h
  have h₀ := congrArg (fun g => g.underlying.f 0) h
  change scalarTwo = 0 at h₀
  exact scalarTwo_ne_zero h₀

/-- The native parameter functor uses the same actual scalar-two map at every step. -/
private def parameters : ℕ ⥤ MixedComplex C :=
  Functor.ofSequence (X := fun _ : ℕ => mixed) (fun _ => doubleMixed)

/-- The original successor parameter arrow. -/
private abbrev stepArrow (j : ℕ) : j ⟶ j + 1 := homOfLE (Nat.le_add_right j 1)

/-- Every native successor step retains the actual integer mixed map. -/
private lemma parameters_step (j : ℕ) : parameters.map (stepArrow j) = doubleMixed :=
  Functor.ofSequence_map_homOfLE_succ _ j

/-- Every successor parameter step is nonzero before coefficients. -/
private lemma parameters_step_ne_zero (j : ℕ) : parameters.map (stepArrow j) ≠ 0 := by
  rw [parameters_step]
  exact doubleMixed_ne_zero

/-- Every original parameter object has its actual nonzero scalar-two mixed operator. -/
private lemma parameters_B_zero_ne_zero (j : ℕ) : (parameters.obj j).B 0 ≠ 0 := by
  change scalarTwo ≠ 0
  exact scalarTwo_ne_zero

/-- The actual mixed complex of integer parameter functors. -/
private def assembled : MixedComplex (ℕ ⥤ C) := MixedComplex.ofFunctor parameters

/-- The assembled degree-zero parameter map is the original scalar-two map. -/
private lemma assembled_step_f_zero (j : ℕ) :
    (assembled.underlying.X 0).map (stepArrow j) = scalarTwo := by
  change (parameters.map (stepArrow j)).underlying.f 0 = scalarTwo
  rw [parameters_step]
  exact doubleMixed_f_zero

/-- The actual scalar-three transformation of the integer parameter diagram. -/
private def tripleParameters : parameters ⟶ parameters := (3 : ℕ) • 𝟙 parameters

/-- The original transformation is distinguished from the identity by its scalar-two part. -/
private lemma tripleParameters_ne_identity : tripleParameters ≠ 𝟙 parameters := by
  intro h
  have h₀ := congrArg (fun α => α.app 0) h
  change (3 : ℕ) • (𝟙 mixed) = 𝟙 mixed at h₀
  have hs : (3 : ℕ) • (𝟙 mixed) = doubleMixed + 𝟙 mixed := by
    simpa only [doubleMixed, one_nsmul] using add_nsmul (𝟙 mixed) (2 : ℕ) (1 : ℕ)
  have hd : doubleMixed + 𝟙 mixed = 0 + 𝟙 mixed := by
    simpa only [zero_add] using hs.symm.trans h₀
  exact doubleMixed_ne_zero (add_right_cancel hd)

example (j : ℕ) : (assembled.asFunctor.map (stepArrow j)).underlying.f 0 = scalarTwo := by
  exact (MixedComplex.asFunctor_map_f assembled (stepArrow j) 0).trans (assembled_step_f_zero j)

end MixedComplexParameterAssemblyTests
