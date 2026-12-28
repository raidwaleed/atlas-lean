/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.Existence
public import MathlibExt.Algebra.Homology.CartanEilenberg.TensorAbutment
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Integer tensor comparison for a Cartan–Eilenberg resolution

The tensor comparison is tested on the pure tensor of two with the lift of
three supplied by the degree-zero term augmentation. The integer components
are flat, so the actual tensor comparison is a quasi-isomorphism with the
stated homology map.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CartanEilenbergResolution
open scoped TensorProduct

namespace MathlibExtTest.CartanEilenbergTensorComparison

private abbrev E := ModuleCat.{0} ℤ
private abbrev N : E := ModuleCat.of ℤ ℤ
private abbrev L : ChainComplex E ℕ :=
  ChainComplex.of (fun _ => N) (fun _ => 0) (by intro n; simp)

private def P : CartanEilenbergResolution L := CartanEilenbergResolution.of L

private def liftThree : (P.termResolution 0).complex.X 0 :=
  ((ModuleCat.epi_iff_surjective ((P.termResolution 0).π.f 0)).mp
    (by infer_instance) (3 : ℤ)).choose

private def tensorCell : ((kunnethCEBicomplex L P).X 0).X 0 :=
  (HomologicalComplex.ιTensorObj L (P.bicomplex.X 0) 0 0 0 (by simp)).hom
    (TensorProduct.tmul ℤ (2 : ℤ) liftThree)

private def tensorTotalGenerator : ((kunnethCEBicomplex L P).total (ComplexShape.down ℕ)).X 0 :=
  ((kunnethCEBicomplex L P).ιTotal (ComplexShape.down ℕ) 0 0 0 (Nat.zero_add 0)).hom tensorCell

private theorem degreewise_flat (n : ℕ) : Module.Flat ℤ (L.X n) :=
  inferInstanceAs (Module.Flat ℤ ℤ)

example :
    ((tensorCartanEilenbergToTensor L P).f 0).hom tensorTotalGenerator =
      ((tensorHom (𝟙 L) P.termColumnZeroAugmentation).f 0).hom tensorCell :=
  ConcreteCategory.congr_hom (tensorCartanEilenbergToTensor_ιTotal L P 0) tensorCell

example : QuasiIso (tensorCartanEilenbergToTensor L P) :=
  quasiIso_tensorCartanEilenbergToTensor_of_degreewise_flat L P degreewise_flat

example :
    (tensorCartanEilenbergAbutmentIso L P degreewise_flat 0).hom =
      homologyMap (tensorCartanEilenbergToTensor L P) 0 :=
  tensorCartanEilenbergAbutmentIso_hom L P degreewise_flat 0

end MathlibExtTest.CartanEilenbergTensorComparison
