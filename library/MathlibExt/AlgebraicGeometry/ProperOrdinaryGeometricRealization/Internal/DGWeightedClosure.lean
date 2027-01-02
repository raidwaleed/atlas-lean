/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGDerivedClosure

/-!
# Weighted colimits lie in the localizing subcategory of the tests

The weight is projective relative to representables. Cellular induction therefore applies to
membership in a triangulated subcategory closed under direct sums and retracts. This argument
does not assume compactness of a test, nor a comparison of maps between the tests.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleAdjoint
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum

universe v u w t
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q (CochainComplex A ℤ)}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {r : I → W} {T : I → CochainComplex A ℤ} (D : Tests H Y r T)
    (P : ObjectProperty (DerivedCategory A))

/- The condition that the weighted colimit lies in `P`, in the derived category. -/
def inSubcategory : Condition D := fun ⦃_ Z⦄ _ => P (DerivedCategory.Q.obj Z)

variable [HasColimitsOfSize.{t, t} A] (sums : ∀ J : Type t, ExactSums A J)

include sums in
private theorem stable_subcategory [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [P.IsStableUnderRetracts] [∀ J : Type t, P.IsClosedUnderColimitsOfShape (Discrete J)] :
    Stable D (inSubcategory D P) where
  shift := by
    intro M N X Z n m e K L h S
    refine prop_shift P (k := k) (n := n) (m := m) (e := e) ?_ h
    exact ⟨L.pushH K _ S.hom, K.pushH L _ S.inv,
      by rw [L.pushH_comp, S.hom_inv, L.pushH_id],
      by rw [K.pushH_comp, S.inv_hom, K.pushH_id]⟩
  sum := by
    intro J F M V Z _ R L K _ _ _ hL
    obtain ⟨e, -⟩ := sum_iso (R.pushSum L K)
    exact P.prop_of_iso (DerivedCategory.Q.mapIso e)
      (P.prop_of_isColimit (DerivedSum.isColimit (sums J) V) fun j => hL j.as)
  cone B L V K hL hV := prop_cone P (L.cone V K B) hL hV

variable {D} [∀ J : Type t, HasColimitsOfShape (Discrete J) (ModuleCat.{v} k)]
    (S : DenseTests H T) (hs : ∀ i, SmallTerms r (rep (r i)))

include S hs sums in
/- A weighted colimit over a `KProj` weight with small terms is built from the `T i`. -/
theorem testBuilt_weighted {M : RightModule k W} {Z : CochainComplex A ℤ} (K : Weighted D M Z)
    (h : SmallTerms r M) (hp : KProj (R := k) (Reps r) M) :
    TestBuilt (fun i => DerivedCategory.Q.obj (T i)) (DerivedCategory.Q.obj Z) := by
  intro P _ _ _ _ hP
  exact weighted_induction S hs hP (stable_subcategory D P sums) h hp K

omit [Linear k A] in
/- The objects `T i` are compact for sums of objects built from them. -/
def CompactOnBuilt (T : I → CochainComplex A ℤ) : Prop :=
  ∀ {J : Type t} (V : J → CochainComplex A ℤ) [HasCoproduct V],
    (∀ j, TestBuilt (fun i => DerivedCategory.Q.obj (T i)) (DerivedCategory.Q.obj (V j))) →
    ∀ (i : I) (n : ℤ) (x : DerivedCategory.Q.obj (T i) ⟶ (DerivedCategory.Q.obj (∐ V))⟦n⟧),
    ∃ (s : Finset J) (y : ∀ j, DerivedCategory.Q.obj (T i) ⟶ (DerivedCategory.Q.obj (V j))⟦n⟧),
      x = ∑ j ∈ s, y j ≫ (DerivedCategory.Q.map (Sigma.ι V j))⟦n⟧'

include S hs sums in
/- Compactness on objects built from the `T i` implies `CompactOnDiagrams D`. -/
theorem compact_of_built (h : CompactOnBuilt T) : CompactOnDiagrams D := by
  intro J V _ hv
  apply h V
  intro j
  obtain ⟨M, K, hM, hp, -⟩ := hv j
  exact testBuilt_weighted sums S hs K hM hp

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
