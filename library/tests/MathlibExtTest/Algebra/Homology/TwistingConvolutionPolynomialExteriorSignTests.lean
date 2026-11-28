/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.TwistingConvolutionTransport
import MathlibExt.CategoryTheory.DGSource.DGCochainCategory
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Odd convolution on polynomial exterior forms

The complex of forms has terms `ℤ[y]`, `ℤ[y] x ⊕ ℤ[y] z`, and `ℤ[y] xz`.
Its differential sends `p` to `p' z` and `a x + b z` to `-a' xz`.
Left multiplication by `x`, `y`, `z`, and `xz` gives a faithful regular
realization of `ℤ[y] ⊗ Λ(x,z)` in the canonical enriched endomorphism DGA.
The native enriched composition supplies the Koszul interchange sign.

The unit-source cochains `f=x` and `g=y` satisfy `δf=0`, `δg=z`, and
`f⋆δg=xz≠0`. The actual convolution Leibniz law has readout `δ(xy)=-xz`.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex
open scoped TensorProduct

namespace MathlibExtTest.TwistingConvolutionPolynomialExteriorSign

private abbrev M := ModuleCat.{0} ℤ
private abbrev H := CochainComplex M ℤ
private abbrev P := Polynomial ℤ
private abbrev I : H := 𝟙_ H

local instance : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance

private def level (i : ℤ) : M :=
  if i = 0 then ModuleCat.of ℤ P else
    if i = 1 then ModuleCat.of ℤ (P × P) else
      if i = 2 then ModuleCat.of ℤ P else (HasZeroObject.zero (C := M)).choose

private def dZero : ModuleCat.of ℤ P ⟶ ModuleCat.of ℤ (P × P) :=
  ModuleCat.ofHom ((0 : P →ₗ[ℤ] P).prod Polynomial.derivative)
private def dOne : ModuleCat.of ℤ (P × P) ⟶ ModuleCat.of ℤ P :=
  ModuleCat.ofHom (-Polynomial.derivative.comp (LinearMap.fst ℤ P P))

private def differential (i : ℤ) : level i ⟶ level (i + 1) := by
  by_cases h0 : i = 0
  · subst i
    exact dZero
  · by_cases h1 : i = 1
    · subst i
      exact dOne
    · exact 0

private abbrev V : H := CochainComplex.of level differential (by
  intro i
  by_cases h0 : i = 0
  · subst i
    change dZero ≫ dOne = 0
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change -Polynomial.derivative (0 : P) = 0
    simp
  · by_cases h1 : i = 1
    · subst i
      change dOne ≫ (0 : ModuleCat.of ℤ P ⟶ level 3) = 0
      exact comp_zero
    · simp [differential, h0, h1])

private lemma d_zero : V.d 0 1 = dZero := by
  simpa [differential] using CochainComplex.of_d level differential (0 : ℤ)
private lemma d_one : V.d 1 2 = dOne := by
  simpa [differential] using CochainComplex.of_d level differential (1 : ℤ)
private lemma level_isZero (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    IsZero (V.X i) := by
  change IsZero (level i)
  simpa only [level, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] using
    (HasZeroObject.zero (C := M)).choose_spec

private def xZero : V.X 0 ⟶ V.X 1 :=
  ModuleCat.ofHom ((LinearMap.id : P →ₗ[ℤ] P).prod 0)
private def xOne : V.X 1 ⟶ V.X 2 := ModuleCat.ofHom (LinearMap.snd ℤ P P)
private def zZero : V.X 0 ⟶ V.X 1 :=
  ModuleCat.ofHom ((0 : P →ₗ[ℤ] P).prod LinearMap.id)
private def zOne : V.X 1 ⟶ V.X 2 := ModuleCat.ofHom (-LinearMap.fst ℤ P P)

private def x : HomComplex.Cochain V V 1 :=
  HomComplex.Cochain.single (p := 0) (q := 1) xZero 1 +
    HomComplex.Cochain.single (p := 1) (q := 2) xOne 1
private def z : HomComplex.Cochain V V 1 :=
  HomComplex.Cochain.single (p := 0) (q := 1) zZero 1 +
    HomComplex.Cochain.single (p := 1) (q := 2) zOne 1
private def xz : HomComplex.Cochain V V 2 :=
  HomComplex.Cochain.single (p := 0) (q := 2) (𝟙 (ModuleCat.of ℤ P)) 2

private def multiplyBy (p : P) : P →ₗ[ℤ] P :=
  ({ toFun := fun q => p * q
     map_zero' := mul_zero _
     map_add' := mul_add _ } : P →+ P).toIntLinearMap
private def regularZeroComponent (p : P) (i : ℤ) : V.X i ⟶ V.X i := by
  by_cases h0 : i = 0
  · subst i
    exact ModuleCat.ofHom (multiplyBy p)
  · by_cases h1 : i = 1
    · subst i
      exact ModuleCat.ofHom ((multiplyBy p).prodMap (multiplyBy p))
    · by_cases h2 : i = 2
      · subst i
        exact ModuleCat.ofHom (multiplyBy p)
      · exact 0
private def regularZero (p : P) : HomComplex.Cochain V V 0 :=
  HomComplex.Cochain.ofHoms (regularZeroComponent p)
private def regularOne (a b : P) : HomComplex.Cochain V V 1 :=
  HomComplex.Cochain.single (p := 0) (q := 1)
      (ModuleCat.ofHom ((multiplyBy a).prod (multiplyBy b))) 1 +
    HomComplex.Cochain.single (p := 1) (q := 2)
      (ModuleCat.ofHom ((multiplyBy a).comp (LinearMap.snd ℤ P P) -
        (multiplyBy b).comp (LinearMap.fst ℤ P P))) 1
private def regularTwo (c : P) : HomComplex.Cochain V V 2 :=
  HomComplex.Cochain.single (p := 0) (q := 2) (ModuleCat.ofHom (multiplyBy c)) 2

private lemma regularZero_unit (p : P) : (regularZero p).v 0 0 (by decide) (1 : P) = p := by
  change ((regularZero p).v 0 0 (add_zero 0)).hom (1 : P) = p
  rw [regularZero, HomComplex.Cochain.ofHoms_v]
  change p * (1 : P) = p
  exact mul_one p
private lemma regularOne_unit (a b : P) : (regularOne a b).v 0 1 (by decide) (1 : P) = (a, b) := by
  change ((regularOne a b).v 0 1 (zero_add 1)).hom (1 : P) = (a, b)
  simp [regularOne, HomComplex.Cochain.single, multiplyBy]
  change (a * (1 : P), b * (1 : P)) = (a, b)
  simp only [mul_one]
private lemma regularTwo_unit (c : P) : (regularTwo c).v 0 2 (by decide) (1 : P) = c := by
  change ((regularTwo c).v 0 2 (zero_add 2)).hom (1 : P) = c
  rw [regularTwo, HomComplex.Cochain.single_v]
  change c * (1 : P) = c
  exact mul_one c

private lemma regularZero_injective : Function.Injective regularZero := by
  intro p q h
  have hv := ConcreteCategory.congr_hom (HomComplex.Cochain.congr_v h 0 0 (by decide)) (1 : P)
  exact (regularZero_unit p).symm.trans (hv.trans (regularZero_unit q))
private lemma regularOne_injective :
    Function.Injective (fun ab : P × P => regularOne ab.1 ab.2) := by
  intro ab cd h
  have hv := ConcreteCategory.congr_hom (HomComplex.Cochain.congr_v h 0 1 (by decide)) (1 : P)
  exact (regularOne_unit ab.1 ab.2).symm.trans (hv.trans (regularOne_unit cd.1 cd.2))
private lemma regularTwo_injective : Function.Injective regularTwo := by
  intro c d h
  have hv := ConcreteCategory.congr_hom (HomComplex.Cochain.congr_v h 0 2 (by decide)) (1 : P)
  exact (regularTwo_unit c).symm.trans (hv.trans (regularTwo_unit d))

private lemma regularOne_product (a b c d : P) :
    MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V) (p := 1) (q := 1) (n := 2)
      (regularOne a b) (regularOne c d) rfl =
      regularTwo (a * d - b * c) := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 2 := by omega
    subst j
    change (MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V)
      (p := 1) (q := 1) (n := 2) (regularOne a b) (regularOne c d) rfl :
        HomComplex.Cochain V V 2).v 0 2 (zero_add 2) =
      (regularTwo (a * d - b * c)).v 0 2 (zero_add 2)
    rw [MathlibExt.DGSource.dgComp_v ℤ (K := V) (L := V) (M := V)
      (a := 1) (b := 1) (c := 2) (regularOne a b) (regularOne c d) rfl 0 1 2 rfl rfl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [regularOne, regularTwo, HomComplex.Cochain.single, multiplyBy,
      ModuleCat.hom_comp, LinearMap.comp_apply, Int.negOnePow_one, Units.neg_smul]
    let q : P := p
    change -(c * (b * q) - d * (a * q)) = (a * d - b * c) * q
    ring
  · by_cases h1 : i = 1
    · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
      exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private def timesY : P →ₗ[ℤ] P :=
  ({ toFun := fun p => Polynomial.X * p
     map_zero' := mul_zero _
     map_add' := mul_add _ } : P →+ P).toIntLinearMap
private def yComponent (i : ℤ) : V.X i ⟶ V.X i := by
  by_cases h0 : i = 0
  · subst i
    exact ModuleCat.ofHom timesY
  · by_cases h1 : i = 1
    · subst i
      exact ModuleCat.ofHom (timesY.prodMap timesY)
    · by_cases h2 : i = 2
      · subst i
        exact ModuleCat.ofHom timesY
      · exact 0
private def y : HomComplex.Cochain V V 0 := HomComplex.Cochain.ofHoms yComponent

private lemma dx : HomComplex.δ 1 2 x = 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 2 := by omega
    subst j
    change (HomComplex.δ 1 2 x).v 0 2 (zero_add 2) =
      (0 : HomComplex.Cochain V V 2).v 0 2 (zero_add 2)
    rw [HomComplex.δ_v 1 2 rfl x 0 2 (zero_add 2) 1 1 rfl rfl, d_zero, d_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    have hSign : (2 : ℤ).negOnePow = 1 := Int.negOnePow_even 2 ⟨1, rfl⟩
    simp [x, HomComplex.Cochain.single, xZero, xOne, dZero, dOne, hSign]
    change -Polynomial.derivative (p : P) + Polynomial.derivative (p : P) = 0
    exact neg_add_cancel _
  · by_cases h1 : i = 1
    · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
      exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private lemma dz : HomComplex.δ 1 2 z = 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 2 := by omega
    subst j
    change (HomComplex.δ 1 2 z).v 0 2 (zero_add 2) =
      (0 : HomComplex.Cochain V V 2).v 0 2 (zero_add 2)
    rw [HomComplex.δ_v 1 2 rfl z 0 2 (zero_add 2) 1 1 rfl rfl, d_zero, d_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    have hSign : (2 : ℤ).negOnePow = 1 := Int.negOnePow_even 2 ⟨1, rfl⟩
    simp [z, HomComplex.Cochain.single, zZero, zOne, dZero, dOne, hSign]
    change -Polynomial.derivative (0 : P) + -(0 : P) = 0
    simp
  · by_cases h1 : i = 1
    · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
      exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private lemma dy : HomComplex.δ 0 1 y = z := by
  have hy (i : ℤ) : y.v i i (add_zero i) = yComponent i :=
    HomComplex.Cochain.ofHoms_v yComponent i
  have hz₀ : z.v 0 1 (zero_add 1) = zZero := by
    have hZero : (HomComplex.Cochain.single (p := 1) (q := 2) zOne 1).v
        0 1 (zero_add 1) = 0 :=
      HomComplex.Cochain.single_v_eq_zero (K := V) (L := V) zOne 1 0 1 (zero_add 1) (by decide)
    rw [z, HomComplex.Cochain.add_v, HomComplex.Cochain.single_v, hZero, add_zero]
  have hz₁ : z.v 1 2 rfl = zOne := by
    have hZero : (HomComplex.Cochain.single (p := 0) (q := 1) zZero 1).v 1 2 rfl = 0 :=
      HomComplex.Cochain.single_v_eq_zero (K := V) (L := V) zZero 1 1 2 rfl (by decide)
    rw [z, HomComplex.Cochain.add_v, hZero, HomComplex.Cochain.single_v, zero_add]
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 1 := by omega
    subst j
    change (HomComplex.δ 0 1 y).v 0 1 (zero_add 1) = z.v 0 1 (zero_add 1)
    rw [HomComplex.δ_v 0 1 rfl y 0 1 (zero_add 1) 0 1 rfl rfl, d_zero, hy 0, hy 1, hz₀]
    simp only [Int.negOnePow_one, Units.neg_smul, one_smul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    let q : P := p
    let X : P := Polynomial.X
    change ((0 : P), Polynomial.derivative (X * q)) +
      -(X * (0 : P), X * Polynomial.derivative q) = (0, q)
    apply Prod.ext
    · change (0 : P) + -(X * (0 : P)) = 0
      simp only [mul_zero, neg_zero, add_zero]
    · change Polynomial.derivative (X * q) + -(X * Polynomial.derivative q) = q
      dsimp only [X]
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
      ring
  · by_cases h1 : i = 1
    · subst i
      have hj : j = 2 := by omega
      subst j
      change (HomComplex.δ 0 1 y).v 1 2 rfl = z.v 1 2 rfl
      rw [HomComplex.δ_v 0 1 rfl y 1 2 rfl 1 2 rfl rfl, d_one, hy 1, hy 2, hz₁]
      simp only [Int.negOnePow_one, Units.neg_smul, one_smul]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      let q : P × P := p
      let X : P := Polynomial.X
      change -Polynomial.derivative (X * q.1) +
        -(X * (-Polynomial.derivative q.1)) = -q.1
      dsimp only [X]
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
      ring
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private abbrev A : H := MathlibExt.DGSource.dgHomComplex ℤ V V
private instance : MonObj A where
  one := eId H V
  mul := eComp H V V V
  one_mul := by
    apply (cancel_epi (λ_ A).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id] using e_id_comp H V V
  mul_one := by
    apply (cancel_epi (ρ_ A).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id] using e_comp_id H V V
  mul_assoc := (e_assoc' H V V V V).symm
private instance : ComonObj I := ComonObj.instTensorUnit H

private lemma product_x_z :
    MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V) (p := 1) (q := 1) (n := 2)
      x z rfl = xz := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 2 := by omega
    subst j
    change (MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V)
      (p := 1) (q := 1) (n := 2) x z rfl : HomComplex.Cochain V V 2).v 0 2 (zero_add 2) =
      xz.v 0 2 (zero_add 2)
    rw [MathlibExt.DGSource.dgComp_v ℤ (K := V) (L := V) (M := V)
      (a := 1) (b := 1) (c := 2) x z rfl 0 1 2 rfl rfl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [x, z, xz, HomComplex.Cochain.single, xZero, zOne, ModuleCat.hom_comp,
      LinearMap.comp_apply, Int.negOnePow_one, Units.neg_smul]
    change -(-(p : P)) = p
    exact neg_neg _
  · by_cases h1 : i = 1
    · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
      exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private abbrev unitCoordinate : I.X 0 ≅ ModuleCat.of ℤ ℤ :=
  singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)
private def pointMap {n : ℤ} (a : A.X n) : I.X 0 ⟶ A.X n :=
  unitCoordinate.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (A.X n) a)
private def point {n : ℤ} (a : A.X n) : HomComplex.Cochain I A n :=
  HomComplex.Cochain.single (p := 0) (q := n) (pointMap a) n
private def probe (n : ℤ) : HomComplex.Cochain I A n →ₗ[ℤ] A.X n :=
  ({ toFun := fun f => (f.v 0 n (zero_add n)).hom (unitCoordinate.inv.hom (1 : ℤ))
     map_zero' := by simp
     map_add' := by intro f g; simp [HomComplex.Cochain.add_v] } :
    HomComplex.Cochain I A n →+ A.X n).toIntLinearMap
private lemma probe_apply {n : ℤ} (f : HomComplex.Cochain I A n) :
    probe n f = (f.v 0 n (zero_add n)).hom (unitCoordinate.inv.hom (1 : ℤ)) := rfl

private lemma probe_point {n : ℤ} (a : A.X n) : probe n (point a) = a := by
  rw [probe_apply, point, HomComplex.Cochain.single_v, pointMap]
  have h := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ))
    unitCoordinate.inv_hom_id
  have hOne : unitCoordinate.hom.hom (unitCoordinate.inv.hom (1 : ℤ)) = (1 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h
  exact (congrArg (fun t : ℤ => LinearMap.toSpanSingleton ℤ (A.X n) a t) hOne).trans
    (LinearMap.toSpanSingleton_apply_one ℤ (A.X n) a)

private lemma probe_injective (n : ℤ) : Function.Injective (probe n) := by
  intro f g h
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases hi : i = 0
  · subst i
    have hAt : f.v 0 n (zero_add n) = g.v 0 n (zero_add n) := by
      apply (cancel_epi unitCoordinate.inv).1
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (f.v 0 n (zero_add n)).hom (unitCoordinate.inv.hom (1 : ℤ)) =
        (g.v 0 n (zero_add n)).hom (unitCoordinate.inv.hom (1 : ℤ))
      simpa only [probe_apply] using h
    have hIndex (k : ℤ) (hk : n = k) :
        f.v 0 k ((zero_add n).trans hk) = g.v 0 k ((zero_add n).trans hk) := by
      cases hk
      exact hAt
    exact hIndex j ((zero_add n).symm.trans hij)
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ M) i hi).eq_of_src _ _

private lemma probe_delta {n : ℤ} (f : HomComplex.Cochain I A n) :
    probe (n + 1) (HomComplex.δ n (n + 1) f) =
      MathlibExt.DGSource.dgDifferential ℤ (X := V) (Y := V) n (probe n f) := by
  rw [probe_apply (HomComplex.δ n (n + 1) f), probe_apply f,
    HomComplex.δ_v n (n + 1) rfl f 0 (n + 1) (zero_add _) n 1 (by omega) rfl]
  have hUnit : I.d 0 1 = 0 :=
    HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 (𝟙_ M) 0 1
  simp only [hUnit, zero_comp, smul_zero, add_zero, ModuleCat.hom_comp,
    LinearMap.comp_apply]

private lemma unit_comul_value :
    (ComonObj.comul (X := I)).f 0 (unitCoordinate.inv.hom (1 : ℤ)) =
      (ιTensorObj I I 0 0 0 rfl).hom
        (unitCoordinate.inv.hom (1 : ℤ) ⊗ₜ[ℤ] unitCoordinate.inv.hom (1 : ℤ)) := by
  rw [show ComonObj.comul (X := I) = (λ_ I).inv from rfl,
    HomologicalComplex.leftUnitor_inv_f, HomologicalComplex.leftUnitor'_inv]
  rfl

private lemma probe_conv {p q : ℤ} (f : HomComplex.Cochain I A p)
    (g : HomComplex.Cochain I A q) :
    probe (p + q) (conv f g) =
      MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V)
        (p := p) (q := q) (n := p + q) (probe p f) (probe q g) rfl := by
  have hTensor : ιTensorObj I I 0 0 0 rfl ≫
      (HomComplex.Cochain.tensor f g).v 0 (p + q) (zero_add _) =
    (f.v 0 p (zero_add p) ⊗ₘ g.v 0 q (zero_add q)) ≫ ιTensorObj A A p q (p + q) rfl := by
    rw [HomComplex.Cochain.tensor_v, HomologicalComplex.ι_mapBifunctorDesc]
    simp only [mul_zero, Int.negOnePow_zero, one_smul]
    have hIndex (i j : ℤ) (hi : 0 + p = i) (hj : 0 + q = j) :
        (f.v 0 i hi ⊗ₘ g.v 0 j hj) ≫ ιTensorObj A A i j (p + q) (by omega) =
          (f.v 0 p (zero_add p) ⊗ₘ g.v 0 q (zero_add q)) ≫
            ιTensorObj A A p q (p + q) rfl := by
      obtain rfl : i = p := by omega
      obtain rfl : j = q := by omega
      rfl
    exact hIndex (0 + p) (0 + q) rfl rfl
  have hv := ConcreteCategory.congr_hom hTensor
    (unitCoordinate.inv.hom (1 : ℤ) ⊗ₜ[ℤ] unitCoordinate.inv.hom (1 : ℤ))
  change ((HomComplex.Cochain.tensor f g).v 0 (p + q) (zero_add _)).hom
      ((ιTensorObj I I 0 0 0 rfl).hom
        (unitCoordinate.inv.hom (1 : ℤ) ⊗ₜ[ℤ] unitCoordinate.inv.hom (1 : ℤ))) =
    (ιTensorObj A A p q (p + q) rfl).hom (probe p f ⊗ₜ[ℤ] probe q g) at hv
  rw [probe_apply]
  unfold conv
  simp only [HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  change (MonObj.mul (X := A)).f (p + q)
    (((HomComplex.Cochain.tensor f g).v 0 (p + q) (zero_add _)).hom
      ((ComonObj.comul (X := I)).f 0 (unitCoordinate.inv.hom (1 : ℤ)))) = _
  rw [unit_comul_value, hv]
  let a : MathlibExt.DGSource.DGHom ℤ p V V := probe p f
  let b : MathlibExt.DGSource.DGHom ℤ q V V := probe q g
  let w : (A ⊗ A).X (p + q) := (ιTensorObj A A p q (p + q) rfl).hom (a ⊗ₜ[ℤ] b)
  have hMul : ((MonObj.mul (X := A)).f (p + q)).hom w =
      ((eComp H V V V).f (p + q)).hom w := rfl
  have hEval : ((eComp H V V V).f (p + q)).hom w =
      MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V)
        (p := p) (q := q) (n := p + q) a b rfl := by
    simpa only [w, MathlibExt.DGSource.dgCompMap_def, ModuleCat.hom_comp,
      LinearMap.comp_apply] using
      MathlibExt.DGSource.dgCompMap_tmul ℤ (X := V) (Y := V) (Z := V)
        (p := p) (q := q) (n := p + q) rfl a b
  exact hMul.trans hEval

private lemma probe_conv_degree_two (f g : HomComplex.Cochain I A 1) :
    probe 2 (conv f g) = MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V)
      (p := 1) (q := 1) (n := 2) (probe 1 f) (probe 1 g) rfl :=
  probe_conv f g

private abbrev f : HomComplex.Cochain I A 1 := point x
private abbrev g : HomComplex.Cochain I A 0 := point y
private lemma delta_f : HomComplex.δ 1 2 f = 0 := by
  apply probe_injective 2
  have hp : probe 2 (HomComplex.δ 1 2 f) =
      MathlibExt.DGSource.dgDifferential ℤ (X := V) (Y := V) 1 (probe 1 f) :=
    probe_delta f
  rw [hp, probe_point, MathlibExt.DGSource.dgDifferential_linearHomComplex]
  change HomComplex.δ 1 2 x = probe 2 0
  rw [dx, map_zero]
private lemma delta_g : HomComplex.δ 0 1 g = point z := by
  apply probe_injective 1
  have hp : probe 1 (HomComplex.δ 0 1 g) =
      MathlibExt.DGSource.dgDifferential ℤ (X := V) (Y := V) 0 (probe 0 g) :=
    probe_delta g
  rw [hp, probe_point, MathlibExt.DGSource.dgDifferential_linearHomComplex]
  change HomComplex.δ 0 1 y = probe 1 (point z)
  rw [dy, probe_point]

private def topRead : A.X 2 →ₗ[ℤ] ℤ :=
  let e : MathlibExt.DGSource.DGHom ℤ 2 V V →+ V.X 2 :=
    (MathlibExt.DGSource.cochainEval ℤ (K := V) (L := V) (n := 0) (1 : P) 2 2 rfl).toAddMonoidHom
  let coeff : V.X 2 →+ ℤ := (Polynomial.lcoeff ℤ 0).toAddMonoidHom
  (coeff.comp e).toIntLinearMap
private lemma topRead_xz : topRead xz = 1 := by
  let t : V.X 0 := (1 : P)
  let u : MathlibExt.DGSource.DGHom ℤ 2 V V := xz
  let e := MathlibExt.DGSource.cochainEval ℤ (K := V) (L := V) (n := 0) t 2 2 rfl
  have hEval : e u = (xz.v 0 2 rfl).hom t :=
    MathlibExt.DGSource.cochainEval_apply ℤ (K := V) (L := V) (n := 0) t 2 2 rfl u
  let id : V.X 0 ⟶ V.X 2 := 𝟙 (ModuleCat.of ℤ P)
  have hComponent : xz.v 0 2 rfl = id :=
    HomComplex.Cochain.single_v (K := V) (L := V) id 2 rfl
  have hValue : (xz.v 0 2 rfl).hom t = (1 : P) :=
    congrArg (fun f : V.X 0 ⟶ V.X 2 => f.hom t) hComponent
  have hCoeff : Polynomial.lcoeff ℤ 0 (1 : P) = (1 : ℤ) := by
    change AddMonoidAlgebra.coeff (1 : P) (0 : ℕ) = 1
    exact AddMonoidAlgebra.coeff_one_zero
  change Polynomial.lcoeff ℤ 0 (e u) = 1
  exact (congrArg (fun q : P => Polynomial.lcoeff ℤ 0 q) (hEval.trans hValue)).trans hCoeff

private abbrev degreeTwo (u : HomComplex.Cochain I A (1 + 1 : ℤ)) :
    HomComplex.Cochain I A (2 : ℤ) :=
  @cast (HomComplex.Cochain I A (1 + 1 : ℤ)) (HomComplex.Cochain I A (2 : ℤ)) rfl u

private lemma odd_product_read : topRead (probe 2 (conv f (HomComplex.δ 0 1 g))) = 1 := by
  rw [delta_g, probe_conv_degree_two, probe_point, probe_point, product_x_z, topRead_xz]

example : HomComplex.δ 1 2 f = 0 := delta_f
example : HomComplex.δ 0 1 g = point z := delta_g
example : topRead (probe 2 (conv f (HomComplex.δ 0 1 g))) = 1 := odd_product_read

private lemma signed_readback : topRead (probe 2 (HomComplex.δ 1 2 (conv f g))) = -1 := by
  let left : HomComplex.Cochain I A (2 : ℤ) := conv (HomComplex.δ 1 2 f) g
  have h : HomComplex.δ 1 2 (conv f g) =
      left + (1 : ℤ).negOnePow • degreeTwo (conv f (HomComplex.δ 0 1 g)) :=
    CochainComplex.conv_leibniz f g
  have hLeft : left = 0 := by
    change conv (HomComplex.δ 1 2 f) g = 0
    rw [delta_f, CochainComplex.conv_zero_left]
  rw [hLeft, zero_add, Int.negOnePow_one, Units.neg_smul, one_smul] at h
  rw [h, map_neg, map_neg]
  exact congrArg Neg.neg odd_product_read

example : topRead (probe 2 (HomComplex.δ 1 2 (conv f g))) = -1 := signed_readback
example : HomComplex.δ 1 2 (conv f g) ≠ 0 := by
  intro h
  have hv := signed_readback
  rw [h, map_zero, map_zero] at hv
  norm_num at hv
example : HomComplex.δ 1 2 (conv f g) ≠ conv f (HomComplex.δ 0 1 g) := by
  intro h
  have hv := signed_readback
  rw [h, odd_product_read] at hv
  norm_num at hv


/-!
## Transport of the nonzero odd curvature

The same polynomial exterior cochain τ=x⋆y has square zero and curvature
with coefficient -1. Actual coefficient complex maps multiply by2 and3;
their transport composes to multiplication by6 and retains the signed
differential. Scalar2 is a plain complex map: the convolution of two
transported cochains reads4, while transporting their convolution reads2.
-/

open HomComplex.Cochain

private abbrev tau : HomComplex.Cochain I A 1 := conv f g
private def scaleMap (a : ℤ) : A ⟶ A := a • 𝟙 A
private def mapped {n : ℤ} (a : ℤ) (h : HomComplex.Cochain I A n) :=
  sourceTargetMap (𝟙 I) (scaleMap a) h

private lemma product_x_y :
    MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V) (p := 1) (q := 0) (n := 1)
      x y rfl = regularOne Polynomial.X 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 1 := by omega
    subst j
    change (MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V)
      (p := 1) (q := 0) (n := 1) x y rfl : HomComplex.Cochain V V 1).v 0 1 rfl =
      (regularOne Polynomial.X 0).v 0 1 rfl
    rw [MathlibExt.DGSource.dgComp_v ℤ (K := V) (L := V) (M := V)
      (a := 1) (b := 0) (c := 1) x y rfl 0 1 1 rfl rfl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [x, y, xZero, yComponent, regularOne, HomComplex.Cochain.single, timesY, multiplyBy]
    let q : P := p
    let X : P := Polynomial.X
    change (X * q, X * (0 : P)) = (X * q, 0)
    simp
  · by_cases h1 : i = 1
    · subst i
      have hj : j = 2 := by omega
      subst j
      change (MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V)
        (p := 1) (q := 0) (n := 1) x y rfl : HomComplex.Cochain V V 1).v 1 2 rfl =
        (regularOne Polynomial.X 0).v 1 2 rfl
      rw [MathlibExt.DGSource.dgComp_v ℤ (K := V) (L := V) (M := V)
        (a := 1) (b := 0) (c := 1) x y rfl 1 2 2 rfl rfl]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      simp [x, y, xOne, yComponent, regularOne, HomComplex.Cochain.single, timesY, multiplyBy]
      change Polynomial.X * (p : P × P).2 = Polynomial.X * (p : P × P).2 - 0
      exact (sub_zero _).symm
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private lemma probe_tau : probe 1 tau = regularOne Polynomial.X 0 := by
  have hp : probe 1 tau = MathlibExt.DGSource.dgComp ℤ (X := V) (Y := V) (Z := V)
      (p := 1) (q := 0) (n := 1) (probe 1 f) (probe 0 g) rfl := probe_conv f g
  rw [hp, probe_point, probe_point, product_x_y]

private lemma tau_square : conv tau tau = 0 := by
  apply probe_injective 2
  rw [probe_conv_degree_two, probe_tau, regularOne_product, map_zero]
  have hCoeff : Polynomial.X * (0 : P) - 0 * Polynomial.X = 0 := by simp
  rw [hCoeff]
  let fZero : V.X 0 ⟶ V.X 2 := ModuleCat.ofHom (multiplyBy (0 : P))
  have hZero : fZero = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    let q : P := p
    change (0 : P) * q = 0
    exact zero_mul q
  exact (congrArg (fun f : V.X 0 ⟶ V.X 2 =>
    HomComplex.Cochain.single (K := V) (L := V) (p := 0) (q := 2) f 2) hZero).trans
      (HomComplex.Cochain.single_zero V V 0 2 2)

private lemma curvature_read :
    topRead (probe 2 (HomComplex.δ 1 2 tau + degreeTwo (conv tau tau))) = -1 := by
  have hSquare : degreeTwo (conv tau tau) = 0 := tau_square
  rw [hSquare, add_zero]
  exact signed_readback

private lemma mapped_scalar {n : ℤ} (a : ℤ) (h : HomComplex.Cochain I A n) :
    mapped a h = a • h := by
  apply HomComplex.Cochain.ext
  intro i j hij
  simp only [mapped, sourceTargetMap_v, scaleMap, HomologicalComplex.id_f,
    HomologicalComplex.zsmul_f_apply, Category.id_comp, Preadditive.comp_zsmul,
    Category.comp_id, HomComplex.Cochain.smul_v]

private lemma scaleMap_comp : scaleMap 2 ≫ scaleMap 3 = scaleMap 6 := by
  simp only [scaleMap, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, smul_smul, show (3 : ℤ) * 2 = 6 by decide]

private lemma mapped_comp {n : ℤ} (h : HomComplex.Cochain I A n) :
    mapped 3 (mapped 2 h) = mapped 6 h := by
  have hc := congrArg (fun k : HomComplex.Cochain I A n →+ HomComplex.Cochain I A n => k h)
    (sourceTargetMap_comp (n := n) (𝟙 I) (scaleMap 2) (𝟙 I) (scaleMap 3))
  simpa only [mapped, AddMonoidHom.comp_apply, Category.id_comp, scaleMap_comp] using hc

private lemma mapped_delta_read (a : ℤ) :
    topRead (probe 2 (HomComplex.δ 1 2 (mapped a tau))) = -a := by
  change topRead (probe 2 (HomComplex.δ 1 2 (sourceTargetMap (𝟙 I) (scaleMap a) tau))) = _
  rw [← sourceTargetMap_δ]
  change topRead (probe 2 (mapped a (HomComplex.δ 1 2 tau))) = _
  rw [mapped_scalar, map_zsmul, map_zsmul, signed_readback]
  simp

private lemma mapped_two_square : conv (mapped 2 tau) (mapped 2 tau) = 0 := by
  simp only [mapped_scalar, two_smul ℤ, conv_add_left, conv_add_right, tau_square, add_zero]

private lemma negative_square : conv (-tau) (-tau) = 0 := by
  have hl : conv (-tau) tau = 0 := by
    have h := conv_add_left tau (-tau) tau
    simpa only [add_neg_cancel, conv_zero_left, tau_square, zero_add] using h.symm
  have h := conv_add_right (-tau) tau (-tau)
  simpa only [add_neg_cancel, conv_zero_right, hl, zero_add] using h.symm

private lemma mapped_product_read :
    topRead (probe 2 (mapped 2 (conv f (HomComplex.δ 0 1 g)))) = 2 := by
  norm_num only [mapped_scalar, map_zsmul, odd_product_read, zsmul_eq_mul, mul_one]

private lemma product_mapped_read :
    topRead (probe 2 (conv (mapped 2 f) (mapped 2 (HomComplex.δ 0 1 g)))) = 4 := by
  simp only [mapped_scalar, two_smul ℤ, conv_add_left, conv_add_right, map_add]
  norm_num [odd_product_read]

example : topRead (probe 2 (HomComplex.δ 1 2 tau + degreeTwo (conv tau tau))) = -1 := curvature_read

example : HomComplex.δ 1 2 tau + degreeTwo (conv tau tau) ≠ 0 := by
  intro h
  have hv := curvature_read
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

example : topRead (probe 2 (HomComplex.δ 1 2 (mapped 2 tau) +
    degreeTwo (conv (mapped 2 tau) (mapped 2 tau)))) = -2 := by
  have hSquare : degreeTwo (conv (mapped 2 tau) (mapped 2 tau)) = 0 := mapped_two_square
  rw [hSquare, add_zero]
  exact mapped_delta_read 2

example : topRead (probe 2 (HomComplex.δ 1 2 (mapped 3 (mapped 2 tau)))) = -6 := by
  rw [mapped_comp]
  exact mapped_delta_read 6

example : topRead (probe 2 (HomComplex.δ 1 2 (mapped (-1) tau) +
    degreeTwo (conv (mapped (-1) tau) (mapped (-1) tau)))) = 1 := by
  have hs : conv (mapped (-1) tau) (mapped (-1) tau) = 0 := by
    simpa only [mapped_scalar, neg_smul, one_smul] using negative_square
  have hSquare : degreeTwo (conv (mapped (-1) tau) (mapped (-1) tau)) = 0 := hs
  norm_num only [hSquare, add_zero, mapped_delta_read]

example : mapped 1 tau = tau := by simp only [mapped_scalar, one_smul]
example : mapped 0 tau = 0 := by simp only [mapped_scalar, zero_smul]
example : topRead (probe 2 (mapped 2 (conv f (HomComplex.δ 0 1 g)))) = 2 := mapped_product_read
example : topRead (probe 2 (conv (mapped 2 f) (mapped 2 (HomComplex.δ 0 1 g)))) = 4 :=
  product_mapped_read

example : conv (mapped 2 f) (mapped 2 (HomComplex.δ 0 1 g)) ≠
    mapped 2 (conv f (HomComplex.δ 0 1 g)) := by
  intro h
  have hv := congrArg (fun q => topRead (probe 2 q)) h
  rw [product_mapped_read, mapped_product_read] at hv
  norm_num at hv

end MathlibExtTest.TwistingConvolutionPolynomialExteriorSign
