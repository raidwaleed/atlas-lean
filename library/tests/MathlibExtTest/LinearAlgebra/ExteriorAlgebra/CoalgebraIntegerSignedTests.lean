/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.ExteriorPower.UnshuffleCoproduct
public import MathlibExt.LinearAlgebra.ExteriorAlgebra.CoalgebraGraded
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

/-!
# Integral signs, primitive generators and graded exterior coproducts

Let `M = ℤ²`, with generators `x,y` in its exterior algebra. The word
`w = x*y` has coproduct `w ⊗ 1 + x ⊗ y - y ⊗ x + 1 ⊗ w`.
The two degree-one coordinate functionals detect the mixed coefficients
as `1` and `-1`, so `w` and its coproduct are nonzero and `w` is not primitive.
The generators are nonzero primitive elements.

Ordinary tensor interchange does not fix this coproduct over the integers.
Koszul interchange supplies the negative sign on bidegree `(1,1)` and does
fix it. The `(1,1)` unshuffle component has the same nonzero coordinates,
and the categorical degree-two coproduct realizes this signed tensor.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ExteriorCoalgebraIntegerSignedTests

private abbrev M := Fin 2 → ℤ
private abbrev E := ExteriorAlgebra ℤ M
private abbrev basisVector (j : Fin 2) : M := Pi.single j (1 : ℤ)
private abbrev generator (j : Fin 2) : E := ExteriorAlgebra.ι ℤ (basisVector j)
private abbrev x : E := generator 0
private abbrev y : E := generator 1
private abbrev w : E := x * y
private abbrev wedgeWord : ⋀[ℤ]^2 M := exteriorPower.ιMulti ℤ 2 basisVector

private def degreeOneCoordinate (i : Fin 2) : E →ₗ[ℤ] ℤ :=
  (LinearMap.proj i : M →ₗ[ℤ] ℤ).comp
    ((exteriorPower.oneEquiv ℤ M).toLinearMap.comp (exteriorPower.projection ℤ M 1))

private def tensorCoordinate (i j : Fin 2) : E ⊗[ℤ] E →ₗ[ℤ] ℤ :=
  TensorProduct.lift ((degreeOneCoordinate i).smulRight (degreeOneCoordinate j))

private lemma projection_generator (j : Fin 2) :
    exteriorPower.projection ℤ M 1 (generator j) =
      exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => basisVector j) := by
  have h : generator j = ExteriorAlgebra.ιMulti ℤ 1 (fun _ : Fin 1 => basisVector j) := by
    simp only [generator, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rw [h, exteriorPower.projection_ιMulti_self]

private lemma coordinate_generator (i j : Fin 2) :
    degreeOneCoordinate i (generator j) = if j = i then 1 else 0 := by
  simp [degreeOneCoordinate, projection_generator, exteriorPower.oneEquiv_ιMulti, basisVector]
  change (Pi.single j (1 : ℤ) : Fin 2 → ℤ) i = if j = i then 1 else 0
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne (Ne.symm h), ite_eq_right h]

private lemma coordinate_one (i : Fin 2) : degreeOneCoordinate i (1 : E) = 0 := by
  have hp : exteriorPower.projection ℤ M 1 (1 : E) = 0 := by
    simpa only [ExteriorAlgebra.ιMulti_zero_apply] using
      exteriorPower.projection_ιMulti_ne ℤ M 1 0 (by decide) (fun i : Fin 0 => i.elim0)
  simp [degreeOneCoordinate, hp]

private lemma lift_smulRight_tmul {U V : Type*}
    [AddCommGroup U] [Module ℤ U] [AddCommGroup V] [Module ℤ V]
    (f : U →ₗ[ℤ] ℤ) (g : V →ₗ[ℤ] ℤ) (a : U) (b : V) :
    TensorProduct.lift (f.smulRight g) (a ⊗ₜ[ℤ] b) = f a * g b := by
  rw [TensorProduct.lift.tmul] <;>
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]

private lemma tensorCoordinate_tmul (i j : Fin 2) (a b : E) :
    tensorCoordinate i j (a ⊗ₜ[ℤ] b) = degreeOneCoordinate i a * degreeOneCoordinate j b :=
  lift_smulRight_tmul (degreeOneCoordinate i) (degreeOneCoordinate j) a b

private lemma wedgeWord_coe : (wedgeWord : E) = w := by
  simp [wedgeWord, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, Matrix.vecTail, w, x, y, generator]

private lemma coproduct_word : ExteriorAlgebra.coproduct ℤ M w =
    w ⊗ₜ[ℤ] (1 : E) + x ⊗ₜ[ℤ] y - y ⊗ₜ[ℤ] x + (1 : E) ⊗ₜ[ℤ] w := by
  simp only [w, x, y, generator, ExteriorAlgebra.coproduct_ι_mul,
    ExteriorAlgebra.coproduct_ι, map_add, ExteriorAlgebra.signedInsertion_tmul,
    mul_one, map_one, CliffordAlgebra.involute_ι, TensorProduct.neg_tmul]
  abel

private lemma coproduct_coordinate_xy :
    tensorCoordinate 0 1 (ExteriorAlgebra.coproduct ℤ M w) = 1 := by
  rw [coproduct_word]
  simp [tensorCoordinate_tmul, coordinate_one, x, y, coordinate_generator]

private lemma coproduct_coordinate_yx :
    tensorCoordinate 1 0 (ExteriorAlgebra.coproduct ℤ M w) = -1 := by
  rw [coproduct_word]
  simp [tensorCoordinate_tmul, coordinate_one, x, y, coordinate_generator]

private lemma w_ne_zero : w ≠ 0 := by
  intro h
  have hc := coproduct_coordinate_xy
  rw [h, map_zero, map_zero] at hc
  exact zero_ne_one hc

private lemma w_not_primitive : ¬ Coalgebra.IsSkewPrimitiveElem ℤ (1 : E) (1 : E) w := by
  intro h
  have hc := h.comul_eq_tmul_add_tmul
  change ExteriorAlgebra.coproduct ℤ M w = (1 : E) ⊗ₜ[ℤ] w + w ⊗ₜ[ℤ] (1 : E) at hc
  have hz := congrArg (tensorCoordinate 0 1) hc
  rw [coproduct_coordinate_xy, map_add, tensorCoordinate_tmul, tensorCoordinate_tmul,
    coordinate_one, coordinate_one, zero_mul, mul_zero, zero_add] at hz
  exact one_ne_zero hz

private lemma ordinary_swap_coordinate :
    tensorCoordinate 0 1
      (TensorProduct.comm ℤ E E (ExteriorAlgebra.coproduct ℤ M w)) = -1 := by
  rw [coproduct_word]
  simp [tensorCoordinate_tmul, coordinate_one, x, y, coordinate_generator]

private def bidegreeCoordinate (i j : Fin 2) :
    (⋀[ℤ]^1 M) ⊗[ℤ] (⋀[ℤ]^1 M) →ₗ[ℤ] ℤ :=
  TensorProduct.lift
    (((LinearMap.proj i : M →ₗ[ℤ] ℤ).comp (exteriorPower.oneEquiv ℤ M).toLinearMap).smulRight
      ((LinearMap.proj j : M →ₗ[ℤ] ℤ).comp (exteriorPower.oneEquiv ℤ M).toLinearMap))

private lemma bidegreeCoordinate_projected (i j : Fin 2) (t : E ⊗[ℤ] E) :
    bidegreeCoordinate i j
      (TensorProduct.map (exteriorPower.projection ℤ M 1) (exteriorPower.projection ℤ M 1) t) =
        tensorCoordinate i j t := by
  refine TensorProduct.inductionOn t ?_ ?_
  · intro a b
    rw [TensorProduct.map_tmul, tensorCoordinate_tmul]
    let f : (⋀[ℤ]^1 M) →ₗ[ℤ] ℤ :=
      (LinearMap.proj i : M →ₗ[ℤ] ℤ).comp (exteriorPower.oneEquiv ℤ M).toLinearMap
    let g : (⋀[ℤ]^1 M) →ₗ[ℤ] ℤ :=
      (LinearMap.proj j : M →ₗ[ℤ] ℤ).comp (exteriorPower.oneEquiv ℤ M).toLinearMap
    exact lift_smulRight_tmul f g
      (exteriorPower.projection ℤ M 1 a) (exteriorPower.projection ℤ M 1 b)
  · intro a b ha hb
    simp only [map_add, ha, hb]

private lemma unshuffle_coordinate (i j : Fin 2) :
    bidegreeCoordinate i j (exteriorPower.unshuffle ℤ M 1 1 wedgeWord) =
      tensorCoordinate i j (ExteriorAlgebra.coproduct ℤ M w) := by
  have h := LinearMap.congr_fun (exteriorPower.projectedCoproduct_eq_unshuffle ℤ M 1 1) wedgeWord
  change TensorProduct.map (exteriorPower.projection ℤ M 1) (exteriorPower.projection ℤ M 1)
    (ExteriorAlgebra.coproduct ℤ M (wedgeWord : E)) =
      exteriorPower.unshuffle ℤ M 1 1 wedgeWord at h
  rw [← h, wedgeWord_coe]
  exact bidegreeCoordinate_projected i j _

private abbrev gradedWord : ExteriorAlgebra.tensorDegree ℤ M 2 :=
  (ExteriorAlgebra.gradedCoproduct ℤ M 2).hom wedgeWord

private lemma hom_comp_value {X Y Z : ModuleCat ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) {k : X ⟶ Z} (h : f ≫ g = k) (z : X) :
    g.hom (f.hom z) = k.hom z :=
  (ModuleCat.comp_apply f g z).symm.trans (congrArg (fun p : X ⟶ Z => p.hom z) h)

private lemma gradedWord_realize :
    (ExteriorAlgebra.tensorDegreeRealize ℤ M 2).hom gradedWord =
      ExteriorAlgebra.coproduct ℤ M w := by
  let raw : (⋀[ℤ]^2 M) →ₗ[ℤ] (E ⊗[ℤ] E) :=
    (ExteriorAlgebra.coproduct ℤ M).comp (⋀[ℤ]^2 M).subtype
  have h : (ExteriorAlgebra.tensorDegreeRealize ℤ M 2).hom gradedWord =
      (ModuleCat.ofHom raw).hom wedgeWord :=
    hom_comp_value (ExteriorAlgebra.gradedCoproduct ℤ M 2)
      (ExteriorAlgebra.tensorDegreeRealize ℤ M 2)
      (ExteriorAlgebra.gradedCoproduct_realize ℤ M 2) wedgeWord
  have hRaw : (ModuleCat.ofHom raw).hom wedgeWord = raw wedgeWord :=
    congrArg (fun f : (⋀[ℤ]^2 M) →ₗ[ℤ] (E ⊗[ℤ] E) => f wedgeWord)
      (ModuleCat.hom_ofHom raw)
  have hValue : raw wedgeWord = ExteriorAlgebra.coproduct ℤ M (wedgeWord : E) := rfl
  exact h.trans (hRaw.trans (hValue.trans
    (congrArg (fun e : E => ExteriorAlgebra.coproduct ℤ M e) wedgeWord_coe)))

/-- Both mixed coproduct signs are visible before passing to any quotient. -/
example : ExteriorAlgebra.coproduct ℤ M w =
    w ⊗ₜ[ℤ] (1 : E) + x ⊗ₜ[ℤ] y - y ⊗ₜ[ℤ] x + (1 : E) ⊗ₜ[ℤ] w := coproduct_word

/-- The ordered mixed coefficient is one. -/
example : tensorCoordinate 0 1 (ExteriorAlgebra.coproduct ℤ M w) = 1 := coproduct_coordinate_xy

/-- The reversed mixed coefficient is negative one. -/
example : tensorCoordinate 1 0 (ExteriorAlgebra.coproduct ℤ M w) = -1 := coproduct_coordinate_yx

/-- The two-vector wedge is nonzero over the integers. -/
example : w ≠ 0 := w_ne_zero

/-- The generator x is nonzero, detected by its first coordinate. -/
example : x ≠ 0 := by
  intro h
  have hc : degreeOneCoordinate 0 x = 1 := by simp [x, coordinate_generator]
  rw [h, map_zero] at hc
  exact zero_ne_one hc

/-- The nonzero generator x is primitive for the ordinary coalgebra. -/
example : Coalgebra.IsSkewPrimitiveElem ℤ (1 : E) (1 : E) x :=
  ExteriorAlgebra.ι_isPrimitive ℤ M (basisVector 0)

/-- The nonzero two-vector wedge is not primitive. -/
example : ¬ Coalgebra.IsSkewPrimitiveElem ℤ (1 : E) (1 : E) w := w_not_primitive

/-- Ordinary interchange reverses the ordered mixed coefficient. -/
example : tensorCoordinate 0 1
    (TensorProduct.comm ℤ E E (ExteriorAlgebra.coproduct ℤ M w)) = -1 := ordinary_swap_coordinate

/-- Ordinary cocommutativity fails on this integral degree-two word. -/
example : TensorProduct.comm ℤ E E (ExteriorAlgebra.coproduct ℤ M w) ≠
    ExteriorAlgebra.coproduct ℤ M w := by
  intro h
  have hc := congrArg (tensorCoordinate 0 1) h
  rw [ordinary_swap_coordinate, coproduct_coordinate_xy] at hc
  norm_num at hc

/-- Koszul interchange has a minus sign on the tensor of the two degree-one generators. -/
example : ExteriorAlgebra.koszulSwap ℤ M (x ⊗ₜ[ℤ] y) = -(y ⊗ₜ[ℤ] x) := by
  let a : ⋀[ℤ]^1 M := exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => basisVector 0)
  let b : ⋀[ℤ]^1 M := exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => basisVector 1)
  have h := ExteriorAlgebra.koszulSwap_tmul ℤ M 1 1 a b
  simpa [a, b, x, y, generator, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply] using h

/-- The signed interchange fixes the actual coproduct. -/
example : ExteriorAlgebra.koszulSwap ℤ M (ExteriorAlgebra.coproduct ℤ M w) =
    ExteriorAlgebra.coproduct ℤ M w := ExteriorAlgebra.koszulSwap_coproduct ℤ M w

/-- The bidegree-(1,1) unshuffle has ordered coordinate one. -/
example : bidegreeCoordinate 0 1 (exteriorPower.unshuffle ℤ M 1 1 wedgeWord) = 1 :=
  (unshuffle_coordinate 0 1).trans coproduct_coordinate_xy

/-- Its reversed coordinate is negative one. -/
example : bidegreeCoordinate 1 0 (exteriorPower.unshuffle ℤ M 1 1 wedgeWord) = -1 :=
  (unshuffle_coordinate 1 0).trans coproduct_coordinate_yx

/-- The unshuffle map has a nonzero value on this degree-two wedge. -/
example : exteriorPower.unshuffle ℤ M 1 1 wedgeWord ≠ 0 := by
  intro h
  have hc := (unshuffle_coordinate 0 1).trans coproduct_coordinate_xy
  rw [h, map_zero] at hc
  exact zero_ne_one hc

/-- The categorical degree-two coproduct realizes the same signed ordinary tensor. -/
example : (ExteriorAlgebra.tensorDegreeRealize ℤ M 2).hom gradedWord =
    ExteriorAlgebra.coproduct ℤ M w := gradedWord_realize

/-- The categorical degree-two coproduct is nonzero. -/
example : gradedWord ≠ 0 := by
  intro h
  have hc := congrArg (tensorCoordinate 0 1) gradedWord_realize
  rw [coproduct_coordinate_xy, h, map_zero, map_zero] at hc
  exact zero_ne_one hc

/-- The signed graded interchange preserves the nonzero ordered coproduct coordinate. -/
example : tensorCoordinate 0 1
    ((ExteriorAlgebra.tensorDegreeRealize ℤ M 2).hom
      ((ExteriorAlgebra.gradedKoszulSwap ℤ M 2).hom gradedWord)) = 1 := by
  have hs : (ExteriorAlgebra.gradedKoszulSwap ℤ M 2).hom gradedWord = gradedWord :=
    hom_comp_value (ExteriorAlgebra.gradedCoproduct ℤ M 2) (ExteriorAlgebra.gradedKoszulSwap ℤ M 2)
      (ExteriorAlgebra.gradedCoproduct_cocommutative ℤ M 2) wedgeWord
  rw [hs, gradedWord_realize]
  exact coproduct_coordinate_xy

/-- The graded left counit recovers the nonzero integral two-vector wedge. -/
example : (⋀[ℤ]^2 M).subtype
    ((ExteriorAlgebra.gradedLeftCounitEvaluation ℤ M 2).hom gradedWord) = w := by
  have hs : (ExteriorAlgebra.gradedLeftCounitEvaluation ℤ M 2).hom gradedWord = wedgeWord :=
    (hom_comp_value (ExteriorAlgebra.gradedCoproduct ℤ M 2)
      (ExteriorAlgebra.gradedLeftCounitEvaluation ℤ M 2)
      (ExteriorAlgebra.gradedCoproduct_leftCounit ℤ M 2) wedgeWord).trans
      (ModuleCat.id_apply (ExteriorAlgebra.gradedExterior ℤ M 2) wedgeWord)
  exact (congrArg (fun z : ⋀[ℤ]^2 M => (⋀[ℤ]^2 M).subtype z) hs).trans wedgeWord_coe

/-- The graded counit annihilates the nonzero degree-two exterior word. -/
example : (ExteriorAlgebra.gradedCounit ℤ M 2).hom wedgeWord = 0 := by
  rw [ExteriorAlgebra.gradedCounit_ne ℤ M 2 (by decide)]
  rfl

end ExteriorCoalgebraIntegerSignedTests
