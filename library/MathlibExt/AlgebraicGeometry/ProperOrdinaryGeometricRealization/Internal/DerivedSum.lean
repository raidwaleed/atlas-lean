/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DerivedSumExact
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import MathlibExt.Algebra.Homology.HomotopyCategory.RawCochainCoproduct

/-!
# Direct sums in the derived category

Provided sums preserve quasi-isomorphisms, the localization carries the direct sum of complexes
to a coproduct. A family of fractions can use the sum of its denominators. For uniqueness one
can refine each summand by a quasi-isomorphism to make a chosen numerator null-homotopic there,
then combine the homotopies degree by degree.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum

open _root_.CategoryTheory _root_.CategoryTheory.Limits HomologicalComplex DerivedCategory
open CochainComplex.HomComplex

universe u v w t

variable {A : Type u} [Category.{v} A] [Abelian A] {I : Type t}
    [HasColimitsOfShape (Discrete I) A] {V : I → CochainComplex A ℤ}
    {K Y : CochainComplex A ℤ}

/- Null-homotopies on the summands give a null-homotopy on the coproduct. -/
def sumHomotopy (a : (∐ V : CochainComplex A ℤ) ⟶ Y)
    (h : ∀ i, Homotopy (Sigma.ι V i ≫ a) 0) : Homotopy a 0 :=
  (Cochain.equivHomotopy a 0).symm ⟨Cochain.coproductDesc V (-1) fun i =>
    Cochain.ofHomotopy (h i), by
      rw [Cochain.coproductDesc_δ, Cochain.ofHom_zero, add_zero]
      refine Cochain.coproductDesc_unique V 0 _ _ fun i => ?_
      rw [δ_ofHomotopy, Cochain.ofHom_zero, sub_zero, Cochain.ofHom_comp]⟩

variable [HasDerivedCategory.{w} A]

private theorem refine_zero (f : K ⟶ Y) (h : Q.map f = 0) :
    ∃ (L : CochainComplex A ℤ) (s : L ⟶ K), QuasiIso s ∧ Nonempty (Homotopy (s ≫ f) 0) := by
  let G := HomotopyCategory.quotient A (.up ℤ)
  have h' : Qh.map (G.map f) = Qh.map (0 : G.obj K ⟶ G.obj Y) := by
    rw [Functor.map_zero, ← cancel_mono ((quotientCompQhIso A).hom.app Y), zero_comp,
      quotientCompQhIso_hom_naturality, h, comp_zero]
  obtain ⟨L, s, hs, he⟩ := (MorphismProperty.map_eq_iff_precomp Qh
    (HomotopyCategory.quasiIso A (.up ℤ)) _ _).1 h'
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
  obtain ⟨s, rfl⟩ := G.map_surjective s
  refine ⟨L, s, (HomotopyCategory.quotient_map_mem_quasiIso_iff s).mp hs,
    ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  rw [Functor.map_comp, he, comp_zero, Functor.map_zero]

variable (h : ExactSums A I) (V) (Z : DerivedCategory A)

include h in
/- Under `ExactSums A I`, a derived map out of a coproduct is zero if it is so on each summand. -/
theorem joint_zero (f : Q.obj (∐ V) ⟶ Z) (hf : ∀ i, Q.map (Sigma.ι V i) ≫ f = 0) : f = 0 := by
  let e := Q.objObjPreimageIso Z
  rw [← cancel_mono e.inv, zero_comp]
  obtain ⟨Y', g, s, hs, eq⟩ := left_fac (f ≫ e.inv)
  rw [eq]
  have hg (i : I) : Q.map (Sigma.ι V i ≫ g) = 0 := by
    rw [Q.map_comp, ← cancel_mono (inv (Q.map s)), Category.assoc, ← eq,
      ← Category.assoc, hf, zero_comp, zero_comp]
  choose W t ht he using fun i => refine_zero _ (hg i)
  have ht' := h t ht
  have hn : Homotopy (Limits.Sigma.map t ≫ g) 0 := sumHomotopy _ fun i => by
    rw [Sigma.ι_map_assoc]
    exact (he i).some
  rw [← cancel_epi (Q.map (Limits.Sigma.map t)), ← Category.assoc, ← Q.map_comp,
    Q_map_eq_of_homotopy A hn, Q.map_zero, zero_comp, comp_zero]

include h in
/- Under `ExactSums A I`, derived maps from the `V i` extend to one from their coproduct. -/
theorem descend (a : ∀ i, Q.obj (V i) ⟶ Z) :
    ∃ f : Q.obj (∐ V) ⟶ Z, ∀ i, Q.map (Sigma.ι V i) ≫ f = a i := by
  let e := Q.objObjPreimageIso Z
  choose W s hs f hf using fun i => right_fac (a i ≫ e.inv)
  have ht := h s (fun i => (isIso_Q_map_iff_quasiIso A _).mp (hs i))
  refine ⟨(inv (Q.map (Limits.Sigma.map s)) ≫ Q.map (Sigma.desc f)) ≫ e.hom, fun i => ?_⟩
  rw [← cancel_mono e.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← cancel_epi (Q.map (s i)), ← Category.assoc, ← Q.map_comp, ← Sigma.ι_map,
    Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, Sigma.ι_comp_desc,
    hf, IsIso.hom_inv_id_assoc]

/- The coproduct of complexes is a coproduct in the derived category. -/
def isColimit (h : ExactSums A I) (V : I → CochainComplex A ℤ) :
    IsColimit (Cofan.mk (Q.obj (∐ V)) (fun i => Q.map (Sigma.ι V i))) := by
  refine Cofan.IsColimit.mk _ (fun s => (descend V h s.pt s.inj).choose)
    (fun s i => (descend V h s.pt s.inj).choose_spec i) ?_
  intro s m hm
  apply sub_eq_zero.mp
  apply joint_zero V h s.pt
  intro i
  rw [Preadditive.comp_sub, (descend V h s.pt s.inj).choose_spec, ← hm i]
  exact sub_self _

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum
