/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCoefficientCopower
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCochainAdjunction

/-!
# Transport of copowers through a linear left adjoint

Mapping the legs termwise gives the copower of the mapped complex. Descent and uniqueness
are checked by the adjunction on homogeneous cochains, so no boundedness conditions are needed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open CochainComplex CochainComplex.HomComplex

universe u v w

variable {k : Type v} [CommRing k] {A : Type u} {B : Type w}
    [Category.{v} A] [Category.{v} B] [Preadditive A] [Preadditive B] [Linear k A] [Linear k B]
    {F : A ⥤ B} [F.Additive] [F.Linear k] {G : B ⥤ A} [G.Additive] (adj : F ⊣ G)
    {X Z : CochainComplex A ℤ} {Y : CochainComplex B ℤ} {P : Cochains k}
    (L : Copower P X Z)

/- The adjunction on cochains commutes with scalars. -/
theorem equiv_smul {p : ℤ} (r : k) (a : Cochain (applied F X) Y p) :
    equiv adj X Y p (r • a) = r • equiv adj X Y p a := by
  have e := equiv_pre adj (r • Cochain.ofHom (𝟙 X)) a (zero_add p)
  have h : (r • Cochain.ofHom (𝟙 X)).map F = r • Cochain.ofHom (𝟙 (applied F X)) := by
    refine Cochain.ext _ _ fun i j he => ?_
    obtain rfl : j = i := by omega
    rw [Cochain.map_v, Cochain.smul_v, Cochain.smul_v, Cochain.ofHom_v, Cochain.ofHom_v,
      Functor.map_smul, HomologicalComplex.id_f, HomologicalComplex.id_f,
        CategoryTheory.Functor.map_id]
    rfl
  rw [h, Cochain.smul_comp, Cochain.id_comp, Cochain.smul_comp, Cochain.id_comp] at e
  exact e

/- The adjunction on the Hom complexes, as a linear map. -/
def mateLinear (X : CochainComplex A ℤ) (Y : CochainComplex B ℤ) (n : ℤ) :
    DGHom k n (applied F X) Y →ₗ[k] DGHom k n X (applied G Y) where
  toFun := equiv adj X Y n
  map_add' _ _ := map_add (equiv adj X Y n) _ _
  map_smul' r a := equiv_smul adj r a

private theorem mate_pre {p n : ℤ} (a : DGHom k p X Z) (b : DGHom k n (applied F Z) Y) :
    mateLinear adj X Y (p + n) (dgComp k (X := applied F X) (Y := applied F Z) (p := p)
      ((a : Cochain X Z p).map F) b rfl) = dgComp k a (mateLinear adj Z Y n b) rfl := by
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, map_zsmul_unit]
  exact congrArg (fun z => (p * n).negOnePow • z) (equiv_pre adj a b rfl)

/- The structure maps of a copower, after applying `F`. -/
def mappedLeg (F : A ⥤ B) [F.Additive] [F.Linear k] (p : ℤ) :
    P.X p →ₗ[k] DGHom k p (applied F X) (applied F Z) where
  toFun x := (L.leg p x : Cochain X Z p).map F
  map_add' x y := by rw [map_add, Cochain.map_add]
  map_smul' r x := by
    rw [map_smul, RingHom.id_apply]
    refine Cochain.ext _ _ fun i j e => ?_
    rw [Cochain.map_v, Cochain.smul_v, Cochain.smul_v, Cochain.map_v, Functor.map_smul]

/- A left adjoint functor takes copowers to copowers. -/
def map (adj : F ⊣ G) : Copower P (applied F X) (applied F Z) where
  leg := L.mappedLeg F
  comm p x := by
    have h := L.comm p x
    rw [dgDifferential_linearHomComplex] at h ⊢
    exact (δ_map p (p + 1) (L.leg p x) F).trans (congrArg (fun z : Cochain X Z _ => z.map F) h)
  desc {Y n} g := by
    let h (p : ℤ) := (mateLinear (k := k) adj X Y (p + n)).comp (g p)
    obtain ⟨a, ha⟩ := L.desc h
    obtain ⟨b, hb⟩ := (equiv adj Z Y n).surjective a
    have he : mateLinear (k := k) adj Z Y n b = a := hb
    refine ⟨b, fun p x => (equiv adj X Y (p + n)).injective ?_⟩
    refine (mate_pre adj (L.leg p x) b).trans ?_
    rw [he, ha]
    rfl
  ext {Y n f g} h := by
    apply (equiv adj Z Y n).injective
    apply L.ext
    intro p x
    exact (mate_pre adj (L.leg p x) f).symm.trans
      ((congrArg (mateLinear (k := k) adj X Y _) (h p x)).trans (mate_pre adj (L.leg p x) g))

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower
