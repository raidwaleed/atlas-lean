/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ZeroDifferentialPrimitives
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Abel

/-!
# A genuinely nonflat primitive in structural zero-differential homology

The ground ring is `ℤ × ℤ`. The torsion module `ZMod 6` is acted on through the first
ring coordinate, and the coalgebra carrier is `(ℤ × ℤ) × ZMod 6`. Its unit is `(1,0)`;
the counit selects the ring coordinate, and the torsion summand is primitive.
The regular ground scalar `(6,6)` kills the nonzero primitive, proving that the whole
coalgebra module is nonflat. No regularity of `6` in `ZMod 6` is asserted.

The source primitive is constructed with the actual kernel lift and native cycle
projection, before applying the homology comparison. The degree-zero coproduct, unit,
and coefficient maps are given as raw data, with no comparison or Künneth certificate.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct ComonObj ZeroObject

namespace MathlibExtTest.ZeroDifferentialNonflatPrimitive

private abbrev R := ℤ × ℤ
private abbrev M := ZMod 6
private abbrev residue : R →+* M := (Int.castRingHom M).comp (RingHom.fst ℤ ℤ)
private instance : Module R M := Module.compHom M residue
private abbrev A := R × M
private abbrev MC := ModuleCat.{0} R
private abbrev AO := ModuleCat.of R A
private abbrev RO := ModuleCat.of R R
private abbrev c := ComplexShape.down ℕ
private abbrev Gr := GradedObject ℕ MC
private abbrev Z := HomologicalComplex.ZeroDifferential.Complexes MC c

private instance rightTensorFinite (X : MC) : PreservesFiniteColimits (tensorRight X) := by
  let adj := (ihom.adjunction X).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight X)
  let _ : PreservesColimits (tensorRight X) := adj.leftAdjoint_preservesColimits
  infer_instance

private abbrev unitVector : A := ((1 : R), (0 : M))
private abbrev primitiveVector : A := ((0 : R), (1 : M))
private abbrev unitLinear := LinearMap.inl R R M
private abbrev torsionLinear := LinearMap.inr R R M
private abbrev counitLinear := LinearMap.fst R R M
private abbrev torsionProjection := (LinearMap.inr R R M).comp (LinearMap.snd R R M)

private def coproductLinear : A →ₗ[R] A ⊗[R] A :=
  (TensorProduct.mk R A A).flip unitVector +
    (TensorProduct.mk R A A unitVector).comp torsionProjection

private lemma coproduct_apply (a : A) : coproductLinear a =
    a ⊗ₜ[R] unitVector + unitVector ⊗ₜ[R] ((0 : R), a.2) := rfl

private lemma coproduct_unit : coproductLinear unitVector = unitVector ⊗ₜ[R] unitVector := by
  rw [coproduct_apply]
  change unitVector ⊗ₜ[R] unitVector + unitVector ⊗ₜ[R] (0 : A) = _
  rw [TensorProduct.tmul_zero, add_zero]

private lemma coproduct_torsion (m : M) : coproductLinear ((0 : R), m) =
    ((0 : R), m) ⊗ₜ[R] unitVector + unitVector ⊗ₜ[R] ((0 : R), m) :=
  coproduct_apply _

private lemma ring_unit_tensor (r : R) : r ⊗ₜ[R] unitVector =
    (1 : R) ⊗ₜ[R] (r, (0 : M)) := by
  have h : r • unitVector = (r, (0 : M)) := by
    change (r * 1, r • (0 : M)) = _
    rw [mul_one, smul_zero]
  have hr : r • (1 : R) = r := mul_one r
  have hTensor : (r • (1 : R)) ⊗ₜ[R] unitVector = (1 : R) ⊗ₜ[R] (r • unitVector) :=
    TensorProduct.smul_tmul r (1 : R) unitVector
  exact (congrArg (fun x : R => x ⊗ₜ[R] unitVector) hr).symm.trans
    (hTensor.trans (congrArg (fun x : A => (1 : R) ⊗ₜ[R] x) h))

private instance rawComonoid : ComonObj AO where
  counit := ModuleCat.ofHom counitLinear
  comul := ModuleCat.ofHom coproductLinear
  counit_comul := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨r, m⟩
    change (TensorProduct.map counitLinear (LinearMap.id : A →ₗ[R] A))
      (coproductLinear (r, m)) = (TensorProduct.lid R A).symm (r, m)
    rw [coproduct_apply, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
    change r ⊗ₜ[R] unitVector + (1 : R) ⊗ₜ[R] ((0 : R), m) =
      (1 : R) ⊗ₜ[R] (r, m)
    rw [ring_unit_tensor, ← TensorProduct.tmul_add]
    exact congrArg (fun a : A => (1 : R) ⊗ₜ[R] a) (Prod.ext (add_zero r) (zero_add m))
  comul_counit := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (TensorProduct.map (LinearMap.id : A →ₗ[R] A) counitLinear)
      (coproductLinear a) = (TensorProduct.rid R A).symm a
    rw [coproduct_apply, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
    change a ⊗ₜ[R] (1 : R) + unitVector ⊗ₜ[R] (0 : R) = a ⊗ₜ[R] (1 : R)
    rw [TensorProduct.tmul_zero, add_zero]
  comul_assoc := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    let x : A := a
    let t : A := ((0 : R), x.2)
    have hx : coproductLinear x = x ⊗ₜ[R] unitVector + unitVector ⊗ₜ[R] t :=
      coproduct_apply x
    have ht : coproductLinear t = t ⊗ₜ[R] unitVector + unitVector ⊗ₜ[R] t :=
      coproduct_torsion x.2
    change (TensorProduct.map (LinearMap.id : A →ₗ[R] A) coproductLinear)
      (coproductLinear x) =
        (TensorProduct.assoc R A A A)
          ((TensorProduct.map coproductLinear (LinearMap.id : A →ₗ[R] A))
            (coproductLinear x))
    simp only [hx, ht, coproduct_unit, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.assoc_tmul, add_assoc]

private lemma primitive_nonzero : primitiveVector ≠ 0 := by
  intro h
  have hs : (1 : M) = 0 := congrArg (fun a : A => a.2) h
  exact (by decide : (1 : M) ≠ 0) hs

private abbrev six : R := ((6 : ℤ), (6 : ℤ))

private lemma six_regular : IsRegular six := by
  have hi : Function.Injective (fun r : R => six * r) := by
    intro r s h
    apply Prod.ext
    · exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (congrArg Prod.fst h)
    · exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (congrArg Prod.snd h)
  refine ⟨hi, ?_⟩
  change Function.Injective (fun r : R => r * six)
  intro r s hrs
  apply hi
  calc
    six * r = r * six := mul_comm _ _
    _ = s * six := hrs
    _ = six * s := mul_comm _ _

private lemma six_primitive : six • primitiveVector = 0 := by
  apply Prod.ext
  · change six * (0 : R) = 0
    exact mul_zero six
  · change ((6 : M) * (1 : M)) = 0
    rw [mul_one]
    exact ZMod.natCast_self 6

example : ¬ Module.Flat R A := by
  intro h
  let _ : Module.Flat R A := h
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := A) six_regular
  have hz : six • primitiveVector = six • (0 : A) :=
    six_primitive.trans (smul_zero six).symm
  exact primitive_nonzero (hi hz)

example : coproductLinear primitiveVector =
    primitiveVector ⊗ₜ[R] unitVector + unitVector ⊗ₜ[R] primitiveVector := coproduct_torsion 1

private abbrev B : Gr := fun n => if n = 0 then AO else 0
private abbrev eUnit := GradedObject.Monoidal.tensorUnit₀ (I := ℕ) (C := MC)
private abbrev rawΔ : AO ⟶ AO ⊗ AO := ModuleCat.ofHom coproductLinear
private abbrev rawε : AO ⟶ 𝟙_ MC := ModuleCat.ofHom counitLinear
private abbrev rawη : 𝟙_ MC ⟶ AO := ModuleCat.ofHom unitLinear

private def gradedΔ : B ⟶ B ⊗ B := fun n => by
  by_cases h : n = 0
  · subst n
    exact rawΔ ≫ GradedObject.Monoidal.ιTensorObj B B 0 0 0 rfl
  · exact 0

private def gradedε : B ⟶ 𝟙_ Gr := fun n => by
  by_cases h : n = 0
  · subst n
    exact rawε ≫ eUnit.inv
  · exact 0

private def gradedη : 𝟙_ Gr ⟶ B := fun n => by
  by_cases h : n = 0
  · subst n
    exact eUnit.hom ≫ rawη
  · exact 0

private lemma B_zero (n : ℕ) (h : n ≠ 0) : IsZero (B n) := by
  simpa only [B, ite_eq_right h] using (isZero_zero MC)

private instance gradedComonoid : ComonObj B where
  counit := gradedε
  comul := gradedΔ
  counit_comul := by
    funext n
    by_cases h : n = 0
    · subst n
      change (rawΔ ≫ GradedObject.Monoidal.ιTensorObj B B 0 0 0 rfl) ≫
        GradedObject.Monoidal.tensorHom gradedε (𝟙 B) 0 = (λ_ B).inv 0
      rw [Category.assoc, GradedObject.Monoidal.ι_tensorHom]
      change rawΔ ≫ ((rawε ≫ eUnit.inv) ⊗ₘ 𝟙 AO) ≫
        GradedObject.Monoidal.ιTensorObj (𝟙_ Gr) B 0 0 0 rfl = _
      rw [tensorHom_id, comp_whiskerRight]
      calc
        _ = (rawΔ ≫ rawε ▷ AO) ≫ eUnit.inv ▷ AO ≫
            GradedObject.Monoidal.ιTensorObj (𝟙_ Gr) B 0 0 0 rfl := by
          simp only [Category.assoc]
        _ = (λ_ AO).inv ≫ eUnit.inv ▷ AO ≫
            GradedObject.Monoidal.ιTensorObj (𝟙_ Gr) B 0 0 0 rfl := by
          have hRaw : rawΔ ≫ rawε ▷ AO = (λ_ AO).inv := ComonObj.counit_comul AO
          exact congrArg (fun f => f ≫ eUnit.inv ▷ AO ≫
            GradedObject.Monoidal.ιTensorObj (𝟙_ Gr) B 0 0 0 rfl) hRaw
        _ = (λ_ B).inv 0 := (GradedObject.Monoidal.leftUnitor_inv_apply B 0).symm
    · exact (B_zero n h).eq_of_src _ _
  comul_counit := by
    funext n
    by_cases h : n = 0
    · subst n
      change (rawΔ ≫ GradedObject.Monoidal.ιTensorObj B B 0 0 0 rfl) ≫
        GradedObject.Monoidal.tensorHom (𝟙 B) gradedε 0 = (ρ_ B).inv 0
      rw [Category.assoc, GradedObject.Monoidal.ι_tensorHom]
      change rawΔ ≫ (𝟙 AO ⊗ₘ (rawε ≫ eUnit.inv)) ≫
        GradedObject.Monoidal.ιTensorObj B (𝟙_ Gr) 0 0 0 rfl = _
      rw [id_tensorHom, whiskerLeft_comp]
      calc
        _ = (rawΔ ≫ AO ◁ rawε) ≫ AO ◁ eUnit.inv ≫
            GradedObject.Monoidal.ιTensorObj B (𝟙_ Gr) 0 0 0 rfl := by
          simp only [Category.assoc]
        _ = (ρ_ AO).inv ≫ AO ◁ eUnit.inv ≫
            GradedObject.Monoidal.ιTensorObj B (𝟙_ Gr) 0 0 0 rfl := by
          have hRaw : rawΔ ≫ AO ◁ rawε = (ρ_ AO).inv := ComonObj.comul_counit AO
          exact congrArg (fun f => f ≫ AO ◁ eUnit.inv ≫
            GradedObject.Monoidal.ιTensorObj B (𝟙_ Gr) 0 0 0 rfl) hRaw
        _ = (ρ_ B).inv 0 := (GradedObject.Monoidal.rightUnitor_inv_apply B 0).symm
    · exact (B_zero n h).eq_of_src _ _
  comul_assoc := by
    funext n
    by_cases h : n = 0
    · subst n
      let i : AO ⊗ AO ⟶ (B ⊗ B) 0 :=
        GradedObject.Monoidal.ιTensorObj B B 0 0 0 rfl
      let iR : AO ⊗ (B ⊗ B) 0 ⟶ (B ⊗ (B ⊗ B)) 0 :=
        GradedObject.Monoidal.ιTensorObj B (B ⊗ B) 0 0 0 rfl
      let iL : (B ⊗ B) 0 ⊗ AO ⟶ ((B ⊗ B) ⊗ B) 0 :=
        GradedObject.Monoidal.ιTensorObj (B ⊗ B) B 0 0 0 rfl
      let a : ((B ⊗ B) ⊗ B) 0 ⟶ (B ⊗ (B ⊗ B)) 0 := (α_ B B B).hom 0
      let l : (B ⊗ B) 0 ⟶ (B ⊗ (B ⊗ B)) 0 :=
        GradedObject.Monoidal.tensorHom (𝟙 B) gradedΔ 0
      let r : (B ⊗ B) 0 ⟶ ((B ⊗ B) ⊗ B) 0 :=
        GradedObject.Monoidal.tensorHom gradedΔ (𝟙 B) 0
      have hAssoc : i ▷ AO ≫ iL ≫ a = (α_ AO AO AO).hom ≫ AO ◁ i ≫ iR := by
        have h := GradedObject.Monoidal.ιTensorObj₃'_associator_hom
          (X₁ := B) (X₂ := B) (X₃ := B) 0 0 0 0 rfl
        rw [GradedObject.Monoidal.ιTensorObj₃'_eq B B B 0 0 0 0 rfl 0 rfl,
          GradedObject.Monoidal.ιTensorObj₃_eq B B B 0 0 0 0 rfl 0 rfl] at h
        have h' : ((i ▷ AO) ≫ iL) ≫ a =
            (α_ AO AO AO).hom ≫ ((AO ◁ i) ≫ iR) := h
        exact (Category.assoc (i ▷ AO) iL a).symm.trans h'
      have hL : i ≫ l = (𝟙 AO ⊗ₘ (rawΔ ≫ i)) ≫ iR :=
        GradedObject.Monoidal.ι_tensorHom (𝟙 B) gradedΔ 0 0 0 rfl
      have hR : i ≫ r = ((rawΔ ≫ i) ⊗ₘ 𝟙 AO) ≫ iL :=
        GradedObject.Monoidal.ι_tensorHom gradedΔ (𝟙 B) 0 0 0 rfl
      have hLeft : (rawΔ ≫ i) ≫ l = (rawΔ ≫ AO ◁ rawΔ) ≫ AO ◁ i ≫ iR := by
        rw [Category.assoc, hL]
        simp only [id_tensorHom, whiskerLeft_comp, Category.assoc]
      have hRight : (rawΔ ≫ i) ≫ r ≫ a = rawΔ ≫ rawΔ ▷ AO ≫ (i ▷ AO ≫ iL ≫ a) := by
        rw [Category.assoc, ← Category.assoc i r a, hR]
        simp only [tensorHom_id, comp_whiskerRight, Category.assoc]
      have hRaw : rawΔ ≫ AO ◁ rawΔ = rawΔ ≫ rawΔ ▷ AO ≫ (α_ AO AO AO).hom :=
        ComonObj.comul_assoc AO
      change (rawΔ ≫ i) ≫ l = (rawΔ ≫ i) ≫ r ≫ a
      calc
        _ = (rawΔ ≫ AO ◁ rawΔ) ≫ AO ◁ i ≫ iR := hLeft
        _ = (rawΔ ≫ rawΔ ▷ AO ≫ (α_ AO AO AO).hom) ≫ AO ◁ i ≫ iR :=
          congrArg (fun f => f ≫ AO ◁ i ≫ iR) hRaw
        _ = rawΔ ≫ rawΔ ▷ AO ≫ ((α_ AO AO AO).hom ≫ AO ◁ i ≫ iR) := by
          simp only [Category.assoc]
        _ = rawΔ ≫ rawΔ ▷ AO ≫ (i ▷ AO ≫ iL ≫ a) :=
          congrArg (fun f => rawΔ ≫ rawΔ ▷ AO ≫ f) hAssoc.symm
        _ = _ := hRight.symm
    · exact (B_zero n h).eq_of_src _ _

private abbrev primitiveSpan : 𝟙_ MC ⟶ AO :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R A primitiveVector)

private def gradedPrimitive : 𝟙_ Gr ⟶ B := fun n => by
  by_cases h : n = 0
  · subst n
    exact eUnit.hom ≫ primitiveSpan
  · exact 0

private lemma raw_primitive : primitiveSpan ≫ ComonObj.primitiveEquation AO rawη = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  let a : R := r
  change coproductLinear (a • primitiveVector) -
    ((a • primitiveVector) ⊗ₜ[R] unitVector + unitVector ⊗ₜ[R] (a • primitiveVector)) = 0
  have h : ((0 : R), (a • primitiveVector).2) = a • primitiveVector := by
    apply Prod.ext
    · change (0 : R) = a * 0
      rw [mul_zero]
    · rfl
  rw [coproduct_apply, h, sub_self]

private lemma graded_primitive_equation_zero :
    ComonObj.primitiveEquation B gradedη 0 =
      ComonObj.primitiveEquation AO rawη ≫
        GradedObject.Monoidal.ιTensorObj B B 0 0 0 rfl := by
  let i : AO ⊗ AO ⟶ (B ⊗ B) 0 := GradedObject.Monoidal.ιTensorObj B B 0 0 0 rfl
  let r : AO ⟶ (B ⊗ 𝟙_ Gr) 0 := (ρ_ B).inv 0
  let l : AO ⟶ (𝟙_ Gr ⊗ B) 0 := (λ_ B).inv 0
  let mr : (B ⊗ 𝟙_ Gr) 0 ⟶ (B ⊗ B) 0 :=
    GradedObject.Monoidal.tensorHom (𝟙 B) gradedη 0
  let ml : (𝟙_ Gr ⊗ B) 0 ⟶ (B ⊗ B) 0 :=
    GradedObject.Monoidal.tensorHom gradedη (𝟙 B) 0
  have hR : r ≫ mr = ((ρ_ AO).inv ≫ (𝟙 AO ⊗ₘ rawη)) ≫ i := by
    let j : AO ⊗ (𝟙_ Gr) 0 ⟶ (B ⊗ 𝟙_ Gr) 0 :=
      GradedObject.Monoidal.ιTensorObj B (𝟙_ Gr) 0 0 0 rfl
    have hu : r = (ρ_ AO).inv ≫ AO ◁ eUnit.inv ≫ j :=
      GradedObject.Monoidal.rightUnitor_inv_apply B 0
    have hm : j ≫ mr = (𝟙 AO ⊗ₘ (eUnit.hom ≫ rawη)) ≫ i :=
      GradedObject.Monoidal.ι_tensorHom (𝟙 B) gradedη 0 0 0 rfl
    have hCancel : (AO ◁ eUnit.inv) ≫ AO ◁ eUnit.hom = 𝟙 (AO ⊗ 𝟙_ MC) := by
      rw [← whiskerLeft_comp, eUnit.inv_hom_id, whiskerLeft_id]
    calc
      _ = ((ρ_ AO).inv ≫ AO ◁ eUnit.inv ≫ j) ≫ mr := congrArg (fun f => f ≫ mr) hu
      _ = (ρ_ AO).inv ≫ AO ◁ eUnit.inv ≫ (j ≫ mr) := by simp only [Category.assoc]
      _ = (ρ_ AO).inv ≫ AO ◁ eUnit.inv ≫ (𝟙 AO ⊗ₘ (eUnit.hom ≫ rawη)) ≫ i :=
        congrArg (fun f => (ρ_ AO).inv ≫ AO ◁ eUnit.inv ≫ f) hm
      _ = _ := by
        rw [id_tensorHom, id_tensorHom, whiskerLeft_comp]
        calc
          _ = (ρ_ AO).inv ≫ ((AO ◁ eUnit.inv ≫ AO ◁ eUnit.hom) ≫ AO ◁ rawη) ≫ i := by
            simp only [Category.assoc]
          _ = _ := by rw [hCancel, Category.id_comp, Category.assoc]
  have hL : l ≫ ml = ((λ_ AO).inv ≫ (rawη ⊗ₘ 𝟙 AO)) ≫ i := by
    let j : (𝟙_ Gr) 0 ⊗ AO ⟶ (𝟙_ Gr ⊗ B) 0 :=
      GradedObject.Monoidal.ιTensorObj (𝟙_ Gr) B 0 0 0 rfl
    have hu : l = (λ_ AO).inv ≫ eUnit.inv ▷ AO ≫ j :=
      GradedObject.Monoidal.leftUnitor_inv_apply B 0
    have hm : j ≫ ml = ((eUnit.hom ≫ rawη) ⊗ₘ 𝟙 AO) ≫ i :=
      GradedObject.Monoidal.ι_tensorHom gradedη (𝟙 B) 0 0 0 rfl
    have hCancel : eUnit.inv ▷ AO ≫ eUnit.hom ▷ AO = 𝟙 (𝟙_ MC ⊗ AO) := by
      rw [← comp_whiskerRight, eUnit.inv_hom_id, id_whiskerRight]
    calc
      _ = ((λ_ AO).inv ≫ eUnit.inv ▷ AO ≫ j) ≫ ml := congrArg (fun f => f ≫ ml) hu
      _ = (λ_ AO).inv ≫ eUnit.inv ▷ AO ≫ (j ≫ ml) := by simp only [Category.assoc]
      _ = (λ_ AO).inv ≫ eUnit.inv ▷ AO ≫ ((eUnit.hom ≫ rawη) ⊗ₘ 𝟙 AO) ≫ i :=
        congrArg (fun f => (λ_ AO).inv ≫ eUnit.inv ▷ AO ≫ f) hm
      _ = _ := by
        rw [tensorHom_id, tensorHom_id, comp_whiskerRight]
        calc
          _ = (λ_ AO).inv ≫ ((eUnit.inv ▷ AO ≫ eUnit.hom ▷ AO) ≫ rawη ▷ AO) ≫ i := by
            simp only [Category.assoc]
          _ = _ := by rw [hCancel, Category.id_comp, Category.assoc]
  have hRaw : ComonObj.primitiveEquation AO rawη =
      rawΔ - (((ρ_ AO).inv ≫ (𝟙 AO ⊗ₘ rawη)) + ((λ_ AO).inv ≫ (rawη ⊗ₘ 𝟙 AO))) := rfl
  change (rawΔ ≫ i) - (r ≫ mr + l ≫ ml) = ComonObj.primitiveEquation AO rawη ≫ i
  rw [hR, hL, hRaw, Preadditive.sub_comp, Preadditive.add_comp]

private lemma graded_primitive : gradedPrimitive ≫ ComonObj.primitiveEquation B gradedη = 0 := by
  funext n
  by_cases h : n = 0
  · subst n
    change (eUnit.hom ≫ primitiveSpan) ≫ ComonObj.primitiveEquation B gradedη 0 = 0
    rw [graded_primitive_equation_zero]
    calc
      _ = eUnit.hom ≫ (primitiveSpan ≫ ComonObj.primitiveEquation AO rawη) ≫
          GradedObject.Monoidal.ιTensorObj B B 0 0 0 rfl := by simp only [Category.assoc]
      _ = 0 := by rw [raw_primitive, Limits.zero_comp, Limits.comp_zero]
  · exact (GradedObject.Monoidal.isInitialTensorUnitApply n h).isZero.eq_of_src _ _

private abbrev FR := HomologicalComplex.ZeroDifferential.fromGraded MC c
private abbrev FH := HomologicalComplex.ZeroDifferential.homologyFunctor MC c

private instance : FR.Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    rfl

private instance : FH.Additive where
  map_add := by
    intro X Y f g
    funext n
    change HomologicalComplex.homologyMap (f.hom + g.hom) n =
      HomologicalComplex.homologyMap f.hom n + HomologicalComplex.homologyMap g.hom n
    exact HomologicalComplex.homologyMap_add f.hom g.hom n

private instance : HasEqualizers Z := by
  let _ : HasEqualizers Gr := Preadditive.hasEqualizers_of_hasKernels
  exact Adjunction.hasLimitsOfShape_of_equivalence
    (HomologicalComplex.ZeroDifferential.gradedEquivalence MC c).inverse

private instance : HasKernels Z := by infer_instance

private abbrev ZK := FR.obj B
private abbrev D := FR.obj (𝟙_ Gr)
private instance sourceComonoid : ComonObj ZK := Functor.obj.instComonObj B FR
private abbrev ηZ := ComonObj.primitivePoint FR gradedη
private abbrev ψZ : D ⟶ ZK := FR.map gradedPrimitive
private abbrev eqZ := ComonObj.primitiveEquation ZK ηZ

private lemma source_primitive : ψZ ≫ eqZ = 0 := by
  let f : ZK ⟶ FR.obj (B ⊗ B) := FR.map (ComonObj.primitiveEquation B gradedη)
  let t : FR.obj (B ⊗ B) ⟶ ZK ⊗ ZK := Functor.OplaxMonoidal.δ FR B B
  have hE : f ≫ t = eqZ := ComonObj.primitiveEquation_transport FR B gradedη
  have hM : ψZ ≫ f = 0 :=
    (Functor.map_comp FR gradedPrimitive (ComonObj.primitiveEquation B gradedη)).symm.trans
      ((congrArg (fun g => FR.map g) graded_primitive).trans
        (Functor.map_zero FR (𝟙_ Gr) (B ⊗ B)))
  calc
    _ = ψZ ≫ (f ≫ t) := congrArg (fun g => ψZ ≫ g) hE.symm
    _ = (ψZ ≫ f) ≫ t := (Category.assoc ψZ f t).symm
    _ = 0 := (congrArg (fun g => g ≫ t) hM).trans Limits.zero_comp

private abbrev PK := HomologicalComplex.HomologyCoalgebra.ZeroDifferential.primitiveComplex ZK ηZ
private abbrev sourceInclude : PK ⟶ ZK := kernel.ι eqZ
private abbrev sourceLift : D ⟶ PK := kernel.lift eqZ ψZ source_primitive
private def unitInput : D.obj.X 0 := eUnit.inv.hom (1 : R)
private def kernelRaw : PK.obj.X 0 := (sourceLift.hom.f 0).hom unitInput

private lemma kernel_raw_value : (sourceInclude.hom.f 0).hom kernelRaw = primitiveVector := by
  have h := congrArg (fun f : D ⟶ ZK => f.hom.f 0) (kernel.lift_ι eqZ ψZ source_primitive)
  have hp := ConcreteCategory.congr_hom h unitInput
  change (sourceInclude.hom.f 0).hom kernelRaw =
    primitiveSpan.hom (eUnit.hom.hom unitInput) at hp
  have hu : eUnit.hom.hom unitInput = (1 : R) := ModuleCat.hom_inv_apply eUnit (1 : R)
  rw [hu] at hp
  exact hp.trans (one_smul R primitiveVector)

private lemma kernel_raw_cycle : (PK.obj.sc 0).g kernelRaw = 0 := by
  change (PK.obj.d 0 (c.next 0)).hom kernelRaw = 0
  rw [PK.property 0 (c.next 0), ModuleCat.hom_zero, LinearMap.zero_apply]

private def kernelCycle : PK.obj.cycles 0 := (PK.obj.sc 0).cyclesMk kernelRaw kernel_raw_cycle
private def kernelClass : PK.obj.homology 0 := (PK.obj.homologyπ 0).hom kernelCycle

private abbrev HB := FH.obj ZK
private instance homologyComonoid : ComonObj HB := Functor.obj.instComonObj ZK FH
private abbrev ηH := ComonObj.primitivePoint FH ηZ
private abbrev targetEquation := ComonObj.primitiveEquation HB ηH
private abbrev HP := HomologicalComplex.HomologyCoalgebra.ZeroDifferential.primitiveHomology ZK ηZ
private abbrev targetInclude : HP ⟶ HB := kernel.ι targetEquation
private abbrev comparison :=
  HomologicalComplex.HomologyCoalgebra.ZeroDifferential.primitiveHomologyComparison ZK ηZ
private def comparedPrimitive : HP 0 := comparison 0 kernelClass
private abbrev degreeIso : HB 0 ≅ AO := ZK.obj.zeroDifferentialHomologyIso 0 ZK.property
private def primitiveDetector : HP 0 ⟶ AO := targetInclude 0 ≫ degreeIso.hom

private lemma comparison_value : primitiveDetector.hom comparedPrimitive = primitiveVector := by
  let cmp : PK.obj.homology 0 ⟶ HP 0 := comparison 0
  let inc : HP 0 ⟶ ZK.obj.homology 0 := targetInclude 0
  let e : ZK.obj.homology 0 ⟶ AO := degreeIso.hom
  let hm : PK.obj.homology 0 ⟶ ZK.obj.homology 0 :=
    HomologicalComplex.homologyMap sourceInclude.hom 0
  let cm : PK.obj.cycles 0 ⟶ ZK.obj.cycles 0 :=
    HomologicalComplex.cyclesMap sourceInclude.hom 0
  let j : PK.obj.X 0 ⟶ AO := sourceInclude.hom.f 0
  have h :=
    HomologicalComplex.HomologyCoalgebra.ZeroDifferential.primitiveHomologyComparison_ι ZK ηZ
  have h0 : cmp ≫ inc = hm := congrArg (fun f : FH.obj PK ⟶ HB => f 0) h
  have hn : PK.obj.homologyπ 0 ≫ hm = cm ≫ ZK.obj.homologyπ 0 :=
    HomologicalComplex.homologyπ_naturality sourceInclude.hom 0
  have he : ZK.obj.homologyπ 0 ≫ e = ZK.obj.iCycles 0 :=
    HomologicalComplex.ZeroDifferential.projection_homologyIso ZK.property 0
  let p : PK.obj.cycles 0 ⟶ PK.obj.homology 0 := PK.obj.homologyπ 0
  let q : ZK.obj.cycles 0 ⟶ ZK.obj.homology 0 := ZK.obj.homologyπ 0
  let z : ZK.obj.cycles 0 ⟶ AO := ZK.obj.iCycles 0
  have hComparison : p ≫ cmp ≫ inc ≫ e = p ≫ hm ≫ e :=
    Eq.trans (congrArg (fun f : PK.obj.homology 0 ⟶ AO => p ≫ f)
        (Category.assoc cmp inc e).symm)
      (congrArg (fun f : PK.obj.homology 0 ⟶ ZK.obj.homology 0 => p ≫ f ≫ e) h0)
  have hNaturality : p ≫ hm ≫ e = cm ≫ q ≫ e :=
    Eq.trans (Category.assoc p hm e).symm
      (Eq.trans (congrArg (fun f : PK.obj.cycles 0 ⟶ ZK.obj.homology 0 => f ≫ e) hn)
        (Category.assoc cm q e))
  have hTarget : cm ≫ q ≫ e = cm ≫ z :=
    congrArg (fun f : ZK.obj.cycles 0 ⟶ AO => cm ≫ f) he
  have hSource : cm ≫ z = PK.obj.iCycles 0 ≫ j :=
    HomologicalComplex.cyclesMap_i sourceInclude.hom 0
  have hπ : p ≫ cmp ≫ inc ≫ e = PK.obj.iCycles 0 ≫ j :=
    Eq.trans hComparison (Eq.trans hNaturality (Eq.trans hTarget hSource))
  have hp := ConcreteCategory.congr_hom hπ kernelCycle
  change primitiveDetector.hom comparedPrimitive =
    j.hom ((PK.obj.iCycles 0).hom kernelCycle) at hp
  have hi : (PK.obj.iCycles 0).hom kernelCycle = kernelRaw :=
    ShortComplex.i_cyclesMk (PK.obj.sc 0) kernelRaw kernel_raw_cycle
  exact hp.trans ((congrArg j.hom hi).trans kernel_raw_value)

example : primitiveDetector.hom comparedPrimitive = primitiveVector := comparison_value

example : comparedPrimitive ≠ 0 := by
  intro h
  have hv := comparison_value
  rw [h, map_zero] at hv
  exact primitive_nonzero hv.symm

private def primitiveHomologyPoint : HB 0 := targetInclude 0 comparedPrimitive

example : degreeIso.hom.hom primitiveHomologyPoint = primitiveVector := comparison_value

private def coproductDetector : (HB ⊗ HB) 0 ⟶ AO :=
  (ε[HB] ▷ HB) 0 ≫ (λ_ HB).hom 0 ≫ degreeIso.hom

example : coproductDetector.hom (Δ[HB] 0 primitiveHomologyPoint) = primitiveVector := by
  have h := congrArg (fun f : HB ⟶ HB => f 0)
    ((ComonObj.counit_comul HB) =≫ (λ_ HB).hom)
  simp only [Category.assoc, Iso.inv_hom_id] at h
  have hp := ConcreteCategory.congr_hom h primitiveHomologyPoint
  change (λ_ HB).hom 0 ((ε[HB] ▷ HB) 0 (Δ[HB] 0 primitiveHomologyPoint)) =
    primitiveHomologyPoint at hp
  exact (congrArg degreeIso.hom.hom hp).trans comparison_value

private def torsionScale (n : M) : M →ₗ[R] M where
  toFun m := n * m
  map_add' := mul_add n
  map_smul' r m := mul_left_comm n (residue r) m

private def coefficientLinear (n : M) : A →ₗ[R] A where
  toFun a := (a.1, n * a.2)
  map_add' a b := by
    apply Prod.ext
    · rfl
    · exact mul_add n a.2 b.2
  map_smul' r a := by
    apply Prod.ext
    · rfl
    · exact mul_left_comm n (residue r) a.2

private lemma coefficient_unit (n : M) : coefficientLinear n unitVector = unitVector := by
  change ((1 : R), n * 0) = ((1 : R), (0 : M))
  rw [mul_zero]

private instance rawCoefficientComon (n : M) :
    IsComonHom (ModuleCat.ofHom (coefficientLinear n)) where
  hom_counit := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  hom_comul := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change coproductLinear (coefficientLinear n a) =
      (TensorProduct.map (coefficientLinear n) (coefficientLinear n)) (coproductLinear a)
    rw [coproduct_apply, coproduct_apply, map_add, TensorProduct.map_tmul,
      TensorProduct.map_tmul, coefficient_unit]
    rfl

private def gradedCoefficient (n : M) : B ⟶ B := fun i => by
  by_cases h : i = 0
  · subst i
    exact ModuleCat.ofHom (coefficientLinear n)
  · exact 𝟙 _

private instance gradedCoefficientComon (n : M) : IsComonHom (gradedCoefficient n) where
  hom_counit := by
    funext i
    by_cases h : i = 0
    · subst i
      let f : AO ⟶ AO := ModuleCat.ofHom (coefficientLinear n)
      have hRaw : f ≫ rawε = rawε := IsComonHom.hom_counit f
      change f ≫ rawε ≫ eUnit.inv = rawε ≫ eUnit.inv
      exact (Category.assoc f rawε eUnit.inv).symm.trans
        (congrArg (fun g => g ≫ eUnit.inv) hRaw)
    · exact (B_zero i h).eq_of_src _ _
  hom_comul := by
    funext i
    by_cases h : i = 0
    · subst i
      let f : AO ⟶ AO := ModuleCat.ofHom (coefficientLinear n)
      let j : AO ⊗ AO ⟶ (B ⊗ B) 0 := GradedObject.Monoidal.ιTensorObj B B 0 0 0 rfl
      let m : (B ⊗ B) 0 ⟶ (B ⊗ B) 0 :=
        GradedObject.Monoidal.tensorHom (gradedCoefficient n) (gradedCoefficient n) 0
      have hRaw : f ≫ rawΔ = rawΔ ≫ (f ⊗ₘ f) := IsComonHom.hom_comul f
      have hMap : j ≫ m = (f ⊗ₘ f) ≫ j :=
        GradedObject.Monoidal.ι_tensorHom (gradedCoefficient n) (gradedCoefficient n) 0 0 0 rfl
      change (f ≫ rawΔ) ≫ j = rawΔ ≫ j ≫ m
      exact (congrArg (fun g => g ≫ j) hRaw).trans
        ((Category.assoc rawΔ (f ⊗ₘ f) j).trans (congrArg (fun g => rawΔ ≫ g) hMap.symm))
    · exact (B_zero i h).eq_of_src _ _

private abbrev coefficient (n : M) : ZK ⟶ ZK := FR.map (gradedCoefficient n)

private instance coefficientComon (n : M) : IsComonHom (coefficient n) := by infer_instance

private lemma coefficient_primitive (n : M) :
    ((coefficient n).hom.f 0).hom primitiveVector = ((0 : R), n) := by
  change ((0 : R), n * (1 : M)) = ((0 : R), n)
  rw [mul_one]

private lemma coefficient_degree_readout (n : M) (x : HB 0) :
    degreeIso.hom.hom ((FH.map (coefficient n) 0).hom x) =
      ((coefficient n).hom.f 0).hom (degreeIso.hom.hom x) := by
  let m : HB 0 ⟶ HB 0 := FH.map (coefficient n) 0
  let f : AO ⟶ AO := (coefficient n).hom.f 0
  have h : m ≫ degreeIso.hom = degreeIso.hom ≫ f :=
    HomologicalComplex.zeroDifferentialHomologyIso_naturality
      (coefficient n).hom 0 ZK.property ZK.property
  have hp := ConcreteCategory.congr_hom h x
  change degreeIso.hom.hom (m.hom x) = f.hom (degreeIso.hom.hom x) at hp
  exact hp

private lemma coefficient_homology_value (n : M) : degreeIso.hom.hom
    ((FH.map (coefficient n) 0).hom primitiveHomologyPoint) = ((0 : R), n) := by
  let f : AO ⟶ AO := (coefficient n).hom.f 0
  have h : degreeIso.hom.hom primitiveHomologyPoint = primitiveVector := comparison_value
  exact (coefficient_degree_readout n primitiveHomologyPoint).trans
    ((congrArg f.hom h).trans (coefficient_primitive n))

example : (FH.map (coefficient (2 : M)) 0).hom primitiveHomologyPoint ≠ 0 := by
  intro h
  have hZero : degreeIso.hom.hom ((FH.map (coefficient (2 : M)) 0).hom
      primitiveHomologyPoint) = (0 : A) :=
    (congrArg (fun x : HB 0 => degreeIso.hom.hom x) h).trans degreeIso.hom.hom.map_zero
  have hs : (0 : M) = (2 : M) :=
    congrArg (fun a : A => a.2) (hZero.symm.trans (coefficient_homology_value (2 : M)))
  exact (by decide : (0 : M) ≠ (2 : M)) hs

example : (FH.map (coefficient (3 : M)) 0).hom
    ((FH.map (coefficient (2 : M)) 0).hom primitiveHomologyPoint) = 0 := by
  apply (ModuleCat.mono_iff_injective degreeIso.hom).mp inferInstance
  let f : AO ⟶ AO := (coefficient (3 : M)).hom.f 0
  have hz : f.hom ((0 : R), (2 : M)) = (0 : A) := by
    change ((0 : R), (3 : M) * 2) = (0 : A)
    exact Prod.ext rfl (by decide : (3 : M) * 2 = (0 : M))
  have h := coefficient_degree_readout (3 : M)
    ((FH.map (coefficient (2 : M)) 0).hom primitiveHomologyPoint)
  exact h.trans ((congrArg f.hom (coefficient_homology_value (2 : M))).trans
    (hz.trans degreeIso.hom.hom.map_zero.symm))

private lemma unit_cycle : (ZK.obj.sc 0).g unitVector = 0 := by
  let x : ZK.obj.X 0 := unitVector
  let d : ZK.obj.X 0 ⟶ ZK.obj.X (c.next 0) := ZK.obj.d 0 (c.next 0)
  have hd : d = 0 := ZK.property 0 (c.next 0)
  have hz : (0 : ZK.obj.X 0 ⟶ ZK.obj.X (c.next 0)).hom x = 0 := by
    rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  change d.hom x = 0
  exact (congrArg (fun f => ModuleCat.Hom.hom f x) hd).trans hz

private def unitClass : HB 0 := (ZK.obj.homologyπ 0).hom
  ((ZK.obj.sc 0).cyclesMk unitVector unit_cycle)

private lemma unit_class_value : degreeIso.hom.hom unitClass = unitVector := by
  let x : ZK.obj.X 0 := unitVector
  let z : ZK.obj.cycles 0 := (ZK.obj.sc 0).cyclesMk x unit_cycle
  let e : ZK.obj.homology 0 ⟶ ZK.obj.X 0 := degreeIso.hom
  have hπ : ZK.obj.homologyπ 0 ≫ e = ZK.obj.iCycles 0 :=
    HomologicalComplex.ZeroDifferential.projection_homologyIso ZK.property 0
  have hi : (ZK.obj.iCycles 0).hom z = x :=
    ShortComplex.i_cyclesMk (ZK.obj.sc 0) x unit_cycle
  have hp := ConcreteCategory.congr_hom hπ z
  change degreeIso.hom.hom unitClass = (ZK.obj.iCycles 0).hom z at hp
  exact hp.trans hi

example : counitLinear (degreeIso.hom.hom unitClass) = (1 : R) := by
  exact congrArg counitLinear unit_class_value

example : degreeIso.hom.hom ((FH.map (coefficient (2 : M)) 0).hom unitClass) = unitVector := by
  let f : AO ⟶ AO := (coefficient (2 : M)).hom.f 0
  have h : f.hom unitVector = unitVector := coefficient_unit (2 : M)
  exact (coefficient_degree_readout (2 : M) unitClass).trans
    ((congrArg f.hom unit_class_value).trans h)

end MathlibExtTest.ZeroDifferentialNonflatPrimitive
