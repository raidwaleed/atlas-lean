/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FixedSingle
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGInjectiveDetection

/-!
# Computing a right adjoint using an adapted class of test objects

Suppose a family detects maps, and maps in the homotopy category from their left adjoint
images into a complex compute derived maps. The right adjoint then preserves the comparison
from this complex to a K-injective resolution. The argument applies to unbounded resolutions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open CochainComplex HomologicalComplex

universe u v

variable {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
    {V W : CochainComplex A ℤ}

section Tests

variable [HasDerivedCategory A] (X : A) (s : V ⟶ W)
    [QuasiIso s] [W.IsKInjective] (h : Computes (test X) V)

include h in
private theorem cone_null (j : ℤ) (f : (single A (.up ℤ) j).obj X ⟶ mappingCone s) :
    Nonempty (Homotopy f 0) := by
  let G := HomotopyCategory.quotient A (.up ℤ)
  let e := ((HomotopyCategory.singleFunctors A).shiftIso j 0 j (by omega)).app X
  have hz := third_zero (mappingCone.triangleh s)
    (HomotopyCategory.mappingCone_triangleh_distinguished s) (test X) (computes_iff X s h) j
    (e.inv ≫ (G.map f)⟦j⟧')
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  rw [Functor.map_zero]
  apply (CategoryTheory.shiftFunctor (HomotopyCategory A (.up ℤ)) j).map_injective
  rw [Functor.map_zero, ← cancel_epi e.inv, comp_zero]
  exact hz

include h in
private theorem boundary (j : ℤ) (a : X ⟶ (mappingCone s).X j)
    (ha : a ≫ (mappingCone s).d j (j + 1) = 0) :
    ∃ b : X ⟶ (mappingCone s).X (j - 1), b ≫ (mappingCone s).d (j - 1) j = a := by
  let t := mkHomFromSingle a (by intro k hk; change j + 1 = k at hk; subst k; exact ha)
  obtain ⟨p⟩ := cone_null X s h j t
  have eq := p.comm j
  unfold t at eq
  rw [mkHomFromSingle_f, dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j+1) from rfl), single_obj_d,
    zero_comp, zero_add, prevD_eq _ (show (ComplexShape.up ℤ).Rel (j-1) j from by simp),
    HomologicalComplex.zero_f_apply, add_zero] at eq
  refine ⟨(singleObjXSelf (.up ℤ) j X).inv ≫ p.hom j (j-1), ?_⟩
  rw [Category.assoc, ← eq, Iso.inv_hom_id_assoc]

end Tests

variable {I : Type*} (U : I → B)

/- Maps that agree on all maps from the `U i` are equal. -/
def Detects : Prop := ∀ ⦃M N : B⦄ (a b : M ⟶ N),
  (∀ i, ∀ t : U i ⟶ M, t ≫ a = t ≫ b) → a = b

private theorem acyclic (h : Detects U) (K : CochainComplex B ℤ)
    (hk : ∀ i j, ∀ a : U i ⟶ K.X j, a ≫ K.d j (j+1) = 0 →
      ∃ b : U i ⟶ K.X (j-1), b ≫ K.d (j-1) j = a) : K.Acyclic := by
  intro j
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_epi (K.homologyπ j), Category.comp_id, comp_zero]
  apply h
  intro i t
  obtain ⟨b, hb⟩ := hk i j (t ≫ K.iCycles j) (by rw [Category.assoc, iCycles_d, comp_zero])
  have he : t = b ≫ K.toCycles (j-1) j := by
    rw [← cancel_mono (K.iCycles j), Category.assoc, toCycles_i, hb]
  rw [he, Category.assoc, toCycles_comp_homologyπ, comp_zero, comp_zero]

variable {F : B ⥤ A} {G : A ⥤ B} [G.Additive] (adj : F ⊣ G)

include adj in
private theorem map_acyclic [HasDerivedCategory A] (h : Detects U)
    (s : V ⟶ W) [QuasiIso s] [W.IsKInjective]
    (hx : ∀ i, Computes (test (F.obj (U i))) V) :
    ((G.mapHomologicalComplex (.up ℤ)).obj (mappingCone s)).Acyclic := by
  refine acyclic U h _ ?_
  intro i j a ha
  let e (n : ℤ) := adj.homEquiv (U i) ((mappingCone s).X n)
  have hz : ((e j).symm a) ≫ (mappingCone s).d j (j+1) = 0 := by
    apply (e (j+1)).injective
    unfold e
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_apply,
      Functor.map_zero, comp_zero]
    exact ha
  obtain ⟨b, hb⟩ := boundary _ s (hx i) j _ hz
  refine ⟨e (j - 1) b, ?_⟩
  change adj.homEquiv _ _ b ≫ G.map ((mappingCone s).d _ _) = a
  rw [← Adjunction.homEquiv_naturality_right, hb]
  exact (e j).apply_symm_apply _

include adj in
/- If `V` computes maps from the tests, `G` keeps the quasi-isomorphism `s : V ⟶ W`. -/
theorem map_quasiIso [HasDerivedCategory A] (h : Detects U)
    (s : V ⟶ W) [QuasiIso s] [W.IsKInjective]
    (hx : ∀ i, Computes (test (F.obj (U i))) V) :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map s) := by
  apply (MathlibExt.RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone _).mpr
  have ha := map_acyclic U adj h s hx
  let e := mappingCone.mapHomologicalComplexIso s G
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (ha i).isZero_homology.of_iso ((homologyFunctor _ _ i).mapIso e).symm

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison
