/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.Resolution
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Regular enveloping coefficients in characteristic six

For the matrix Lie algebra over ZMod6, the regular coefficient boundary has
positive right-product value: the generators e01 and e10 give e10*e01, whose
(1,1) entry is one. The opposite product has that entry zero. The same
constructed complex supplies projective nonzero terms, square-zero boundary
and the scalar augmentation of its projective resolution.
-/

noncomputable section
open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct
namespace MathlibExtTest.EnvelopingResolution
private abbrev R := ZMod 6
private instance : Fact (1 < 6) := ⟨by decide⟩
private abbrev Mat := Matrix (Fin 2) (Fin 2) R
private instance : LieRing Mat := LieRing.ofAssociativeRing
private instance : LieAlgebra R Mat := LieAlgebra.ofAssociativeAlgebra
private instance : Module.Free R Mat := Module.Free.of_equiv (Matrix.ofLinearEquiv R)
private abbrev U := UniversalEnvelopingAlgebra R Mat
private abbrev K := envelopingComplex R Mat
private abbrev Q := envelopingProjectiveResolution R Mat
private def x : Mat := !![0, 1; 0, 0]
private def y : Mat := !![0, 0; 1, 0]
private def eval : U →ₐ[R] Mat :=
  UniversalEnvelopingAlgebra.lift R (LieHom.id : Mat →ₗ⁅R⁆ Mat)
private lemma eval_ι (a : Mat) : eval (UniversalEnvelopingAlgebra.ι R a) = a :=
  UniversalEnvelopingAlgebra.lift_ι_apply R (LieHom.id : Mat →ₗ⁅R⁆ Mat) a
private def zeroWord : ⋀[R]^0 Mat := exteriorPower.ιMulti R 0 Fin.elim0
private def z1 : K.X 1 :=
  exteriorPower.ιMulti R 1 (fun _ => x) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R y
private def z2 : K.X 2 := exteriorPower.ιMulti R 2 ![x, y] ⊗ₜ[R] (1 : U)
private def readZero (z : K.X 0) : Mat := eval (envelopingZeroEquiv R Mat z)
private lemma zeroWordValue : exteriorPower.zeroEquiv R Mat zeroWord = 1 := by
  simp [zeroWord]
private lemma readZero_tmul (a : U) : readZero (zeroWord ⊗ₜ[R] a) = eval a := by
  unfold readZero
  rw [envelopingZeroEquiv_tmul, zeroWordValue, one_smul]
private lemma readZero_zero : readZero 0 = 0 := by
  unfold readZero
  rw [map_zero, map_zero]
private lemma firstBoundary : (K.d 1 0).hom z1 =
    zeroWord ⊗ₜ[R] (UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x) :=
  envelopingComplex_d_one R Mat x (UniversalEnvelopingAlgebra.ι R y)
private lemma firstValue : readZero ((K.d 1 0).hom z1) = y * x := by
  rw [firstBoundary, readZero_tmul, map_mul, eval_ι, eval_ι]
private lemma firstEntry : readZero ((K.d 1 0).hom z1) 1 1 = (1 : R) := by
  rw [firstValue]
  decide
private lemma z1_nonzero : z1 ≠ 0 := by
  intro h
  have hz := congrArg (fun z : K.X 1 => readZero ((K.d 1 0).hom z) 1 1) h
  have h0 : readZero ((K.d 1 0).hom (0 : K.X 1)) 1 1 = 0 := by
    rw [LinearMap.map_zero, readZero_zero]
    rfl
  exact one_ne_zero (firstEntry.symm.trans (hz.trans h0))
example : readZero ((K.d 1 0).hom z1) 1 1 = (1 : R) := firstEntry
example : Module.Projective U (K.X 1) ∧ ∃ z : K.X 1, z ≠ 0 :=
  ⟨inferInstance, ⟨z1, z1_nonzero⟩⟩
/-- The existing degree-two wedge retains both right-action terms and the bracket term. -/
example : (K.d 2 1).hom z2 =
    exteriorPower.ιMulti R 1 (fun _ => y) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x -
      exteriorPower.ιMulti R 1 (fun _ => x) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R y -
      exteriorPower.ιMulti R 1 (fun _ => ⁅x, y⁆) ⊗ₜ[R] (1 : U) := by
  have htwo : ExteriorAlgebra.ιMulti R 2 ![x, y] =
      ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y := by
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    simp only [Matrix.cons_val_zero, Matrix.tail_cons]
  have hone : ExteriorAlgebra.ιMulti R 1 (fun _ => ⁅x, y⁆) =
      ExteriorAlgebra.ι R ⁅x, y⁆ := by
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  have hbracket : bracketBoundary R Mat 1 ![x, y] =
      -exteriorPower.ιMulti R 1 (fun _ => ⁅x, y⁆) := by
    rw [← ChevalleyEilenberg.differential_apply_ιMulti R Mat 1 ![x, y]]
    apply Subtype.ext
    rw [differential_coe]
    change boundary R Mat (ExteriorAlgebra.ιMulti R 2 ![x, y]) =
      -ExteriorAlgebra.ιMulti R 1 (fun _ => ⁅x, y⁆)
    rw [htwo, hone, boundary_ι_mul_ι]
  have hdeleteZero : ![x, y] ∘ (0 : Fin 2).succAbove = (fun _ : Fin 1 => y) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hdeleteOne : ![x, y] ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => x) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hsignZero : (-1 : R) ^ ((0 : Fin 2).val + 1) = -1 := by decide
  have hsignOne : (-1 : R) ^ ((1 : Fin 2).val + 1) = 1 := by decide
  letI : LieRingModule Mat (regularCoefficients R Mat) :=
    (regularCoefficients R Mat).lieRingModule
  letI : LieModule R Mat (regularCoefficients R Mat) :=
    (regularCoefficients R Mat).lieModule
  change coefficientDifferential R Mat (regularCoefficients R Mat) 1
    (exteriorPower.ιMulti R 2 ![x, y] ⊗ₜ[R] (1 : U)) = _
  rw [coefficientDifferential_apply_ιMulti_tmul, hbracket, Fin.sum_univ_two,
    hdeleteZero, hdeleteOne, hsignZero, hsignOne]
  have hAction (t : Mat) :
      ⁅t, (1 : regularCoefficients R Mat)⁆ = -UniversalEnvelopingAlgebra.ι R t := by
    change -(1 * UniversalEnvelopingAlgebra.ι R t) = _
    exact congrArg (fun u : U => -u) (one_mul (UniversalEnvelopingAlgebra.ι R t))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hAction,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  let rightX : (⋀[R]^1 Mat) ⊗[R] U :=
    exteriorPower.ιMulti R 1 (fun _ => y) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x
  let rightY : (⋀[R]^1 Mat) ⊗[R] U :=
    exteriorPower.ιMulti R 1 (fun _ => x) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R y
  let bracketTerm : (⋀[R]^1 Mat) ⊗[R] U :=
    exteriorPower.ιMulti R 1 (fun _ => ⁅x, y⁆) ⊗ₜ[R] (1 : U)
  change -bracketTerm + ((-1 : R) • (-rightX) + (1 : R) • (-rightY)) =
    rightX - rightY - bracketTerm
  rw [neg_one_smul R (-rightX), one_smul R (-rightY)]
  change -bracketTerm + (-(-rightX) + -rightY) = rightX - rightY - bracketTerm
  abel
example : K.d 2 1 ≫ K.d 1 0 = 0 := K.d_comp_d 2 1 0
example : (K.d 1 0).hom ((K.d 2 1).hom z2) = 0 := by
  have h := congrArg (fun f => f.hom z2) (K.d_comp_d 2 1 0)
  exact h
example : Q.π.f 0 (zeroWord ⊗ₜ[R] (algebraMap R U 2)) = ULift.up (2 : R) := by
  let p : K.X 0 := zeroWord ⊗ₜ[R] (algebraMap R U 2)
  have hz : envelopingZeroEquiv R Mat p = algebraMap R U 2 := by
    calc
      _ = (exteriorPower.zeroEquiv R Mat zeroWord) • (algebraMap R U 2) :=
        envelopingZeroEquiv_tmul R Mat zeroWord (algebraMap R U 2)
      _ = _ := by rw [zeroWordValue, one_smul]
  have ha : envelopingAugmentationComponent R Mat p = ULift.up (2 : R) := by
    calc
      _ = ULift.up (UniversalEnvelopingAlgebra.augmentation R Mat
          (envelopingZeroEquiv R Mat p)) := envelopingAugmentationComponent_apply R Mat p
      _ = _ := by
        apply ULift.ext
        change UniversalEnvelopingAlgebra.augmentation R Mat
          (envelopingZeroEquiv R Mat p) = 2
        rw [hz]
        exact (UniversalEnvelopingAlgebra.augmentation R Mat).commutes 2
  have hp := congrArg
    (fun f : K.X 0 ⟶ envelopingTrivialObject R Mat => f.hom p)
    (envelopingAugmentation_f_zero R Mat)
  change Q.π.f 0 p = envelopingAugmentationComponent R Mat p at hp
  exact hp.trans ha
end MathlibExtTest.EnvelopingResolution
