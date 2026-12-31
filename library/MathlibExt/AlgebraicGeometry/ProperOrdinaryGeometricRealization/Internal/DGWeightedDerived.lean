/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedColimit

/-!
# The derived morphisms from a test to a weighted colimit

The legs of the colimit, evaluated at closed elements of the weight, give morphisms in the
derived category. Postcomposition with the evaluation map is bijective on these morphisms
when the comparison is a pointwise quasi-isomorphism into the module of a K-injective complex.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.Pretriangulated
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open CochainComplex CochainComplex.HomComplex

universe v u w t
attribute [local instance] HasDerivedCategory.standard

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A] {X Y : CochainComplex A ℤ} {n : ℤ}

/- The morphism in the derived category given by a cocycle. -/
def derived (z : Cocycle X Y n) : DerivedCategory.Q.obj X ⟶ (DerivedCategory.Q.obj Y)⟦n⟧ :=
  DerivedCategory.Q.map (Cocycle.equivHomShift.symm z) ≫
    (DerivedCategory.Q.commShiftIso n).hom.app Y

/- The derived morphism of a composite with `f` is the composite with `f`. -/
theorem derived_postcomp {Z : CochainComplex A ℤ} (z : Cocycle X Y n) (f : Y ⟶ Z) :
    derived (z.postcomp f) = derived z ≫ (DerivedCategory.Q.map f)⟦n⟧' := by
  rw [derived, derived, Cocycle.equivHomShift_symm_postcomp, Functor.map_comp, Category.assoc,
    Category.assoc]
  congr 1
  exact (DerivedCategory.Q.commShiftIso n).hom.naturality f

private theorem derived_surjective [Y.IsKInjective]
    (φ : DerivedCategory.Q.obj X ⟶ (DerivedCategory.Q.obj Y)⟦n⟧) :
    ∃ z : Cocycle X Y n, derived z = φ := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient A (.up ℤ)).obj X) (Y⟦n⟧)).2
      ((DerivedCategory.quotientCompQhIso A).hom.app X ≫ φ ≫
        (DerivedCategory.Q.commShiftIso n).inv.app Y ≫
          (DerivedCategory.quotientCompQhIso A).inv.app (Y⟦n⟧))
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨Cocycle.equivHomShift g, ?_⟩
  have h : DerivedCategory.Q.map g = φ ≫ (DerivedCategory.Q.commShiftIso n).inv.app Y := by
    rw [← cancel_epi ((DerivedCategory.quotientCompQhIso A).hom.app X),
      ← cancel_mono ((DerivedCategory.quotientCompQhIso A).inv.app (Y⟦n⟧)), Category.assoc,
      Category.assoc, Category.assoc, ← hg]
    exact (congrArg (fun t => (DerivedCategory.quotientCompQhIso A).hom.app X ≫ t)
      ((DerivedCategory.quotientCompQhIso A).inv.naturality g)).trans (by
        rw [Iso.hom_inv_id_app_assoc]
        rfl)
  rw [derived, AddEquiv.symm_apply_apply, h]
  simp

private theorem derived_zero_of_boundary {m : ℤ} (h : m + 1 = n) (z : Cocycle X Y n)
    (w : Cochain X Y m) (hw : δ m n w = z.1) : derived z = 0 := by
  have h0 := (CohomologyClass.toHom_mk_eq_zero_iff z).2
    ((mem_coboundaries_iff z m h).2 ⟨w, hw⟩)
  rw [CohomologyClass.toHom_mk, HomotopyCategory.quotient_map_eq_zero_iff] at h0
  rw [derived, DerivedCategory.Q_map_eq_of_homotopy _ h0.some, Functor.map_zero, zero_comp]

private theorem boundary_of_derived_zero [Y.IsKInjective] {m : ℤ} (h : m + 1 = n)
    (z : Cocycle X Y n) (hz : derived z = 0) : ∃ w : Cochain X Y m, δ m n w = z.1 := by
  have h1 : DerivedCategory.Q.map (Cocycle.equivHomShift.symm z) = 0 := by
    rw [← cancel_mono ((DerivedCategory.Q.commShiftIso n).hom.app Y), zero_comp]
    exact hz
  rw [← mem_coboundaries_iff z m h, ← CohomologyClass.toHom_mk_eq_zero_iff,
    CohomologyClass.toHom_mk]
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ (Y⟦n⟧)).1
  have := (DerivedCategory.quotientCompQhIso A).hom.naturality (Cocycle.equivHomShift.symm z)
  rw [h1, comp_zero] at this
  rw [Functor.map_zero, ← cancel_mono ((DerivedCategory.quotientCompQhIso A).hom.app (Y⟦n⟧)),
    zero_comp]
  exact this

variable {k : Type v} [CommRing k] [Linear k A]

/- A closed morphism of degree `n`, as a cocycle. -/
def cocycle (z : DGHom k n X Y) (hz : dgDifferential k n z = 0) : Cocycle X Y n :=
  Cocycle.mk z (n + 1) rfl ((dgDifferential_linearHomComplex k n z).symm.trans hz)

private theorem derived_zero {z : DGHom k n X Y} {hz : dgDifferential k n z = 0}
    (h : DGExt.mk z hz = 0) : derived (cocycle z hz) = 0 := by
  obtain ⟨w, hw⟩ := (DGExt.mk_eq_zero_iff_exists (m := n - 1) (by omega)).1 h
  exact derived_zero_of_boundary (m := n - 1) (by omega) _ w
    ((CochainComplex.linearHomComplex_d_hom_apply k X Y _ _ w).symm.trans hw)

private theorem derived_eq {z z' : DGHom k n X Y} {hz : dgDifferential k n z = 0}
    {hz' : dgDifferential k n z' = 0} (h : DGExt.mk z hz = DGExt.mk z' hz') :
    derived (cocycle z hz) = derived (cocycle z' hz') := by
  have e : DGExt.mk (z - z') (by rw [map_sub, hz, hz', sub_zero]) = 0 := by
    simpa only [sub_eq_add_neg, DGExt.mk_neg, DGExt.mk_add] using (sub_eq_zero.2 h)
  have he := derived_zero e
  rw [show cocycle (z - z') _ = cocycle z hz - cocycle z' hz' by rfl, derived,
    map_sub, Functor.map_sub, Preadditive.sub_comp, sub_eq_zero] at he
  exact he

end Derived

section Triangles

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/- If `T.mor₁` is bijective on maps from `U` to shifts, maps from `U` to `T.obj₃⟦n⟧` vanish. -/
theorem third_zero (T : Triangle C) (hT : T ∈ distTriang C) (U : C)
    (h : ∀ n : ℤ, Function.Bijective (fun x : U ⟶ T.obj₁⟦n⟧ => x ≫ T.mor₁⟦n⟧'))
    (n : ℤ) (z : U ⟶ T.obj₃⟦n⟧) : z = 0 := by
  have hh := T.shift_distinguished hT n
  let S := T⟦n⟧
  have inj (x : U ⟶ S.obj₁⟦(1 : ℤ)⟧) (hx : x ≫ S.mor₁⟦(1 : ℤ)⟧' = 0) : x = 0 := by
    change x ≫ (n.negOnePow • T.mor₁⟦n⟧')⟦(1 : ℤ)⟧' = 0 at hx
    have h0 : x ≫ (T.mor₁⟦n⟧')⟦(1 : ℤ)⟧' = 0 := by
      rcases Int.units_eq_one_or n.negOnePow with hn | hn <;>
        simp only [hn, Units.neg_smul, one_smul, Functor.map_neg, Preadditive.comp_neg,
          neg_eq_zero] at hx <;> exact hx
    let e := shiftFunctorAdd C n (1 : ℤ)
    change U ⟶ (T.obj₁⟦n⟧)⟦(1 : ℤ)⟧ at x
    rw [← cancel_mono (e.inv.app T.obj₁)]
    apply (h (n + 1)).1
    change (x ≫ e.inv.app T.obj₁) ≫ T.mor₁⟦n + 1⟧' = _
    rw [Category.assoc, ← e.inv.naturality, ← Category.assoc]
    change (x ≫ (T.mor₁⟦n⟧')⟦(1 : ℤ)⟧') ≫ e.inv.app T.obj₂ = _
    simp only [h0, zero_comp]
  have hz : z ≫ S.mor₃ = 0 := inj _ (by rw [Category.assoc, comp_distTriang_mor_zero₃₁ S hh,
    comp_zero])
  obtain ⟨y, rfl⟩ := Triangle.coyoneda_exact₃ S hh z hz
  obtain ⟨a, ha⟩ := (h n).2 y
  have h' : ∃ b, y = b ≫ S.mor₁ := by
    change a ≫ T.mor₁⟦n⟧' = y at ha
    refine ⟨n.negOnePow • a, ?_⟩
    change y = _ ≫ (n.negOnePow • T.mor₁⟦n⟧')
    rcases Int.units_eq_one_or n.negOnePow with hn | hn <;>
      simp only [hn, Units.neg_smul, one_smul, Preadditive.neg_comp, Preadditive.comp_neg,
        neg_neg, ha]
  obtain ⟨b, rfl⟩ := h'
  rw [Category.assoc, comp_distTriang_mor_zero₁₂ S hh, comp_zero]

end Triangles

section Legs

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {C : Type t} [DGCategory k C] {X Y : C} {T Z : CochainComplex A ℤ}
    (b : ∀ n : ℤ, DGHom k n X Y →+ DGHom k n T Z)
    (db : ∀ n : ℤ, ∀ a, dgDifferential k n (b n a) = b (n + 1) (dgDifferential k n a))

/- A family of maps commuting with the differential sends closed morphisms to closed ones. -/
theorem bclosed {n : ℤ} (a : DGHom k n X Y) (ha : dgDifferential k n a = 0)
    (h : ∀ i : ℤ, ∀ z, dgDifferential k i (b i z) = b (i + 1) (dgDifferential k i z)) :
    dgDifferential k n (b n a) = 0 := by rw [h, ha, map_zero]

/- The maps `b n`, from cohomology classes to morphisms in the derived category. -/
def onDerived (n : ℤ) (x : DGExt k n X Y) :
    DerivedCategory.Q.obj T ⟶ (DerivedCategory.Q.obj Z)⟦n⟧ :=
  Quotient.liftOn' x (fun z => derived (cocycle (b n z.1) (bclosed b z.1 z.2 db))) (by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    rw [Submodule.quotientRel_def] at h
    refine derived_eq (DGExt.mk_eq_mk_iff.2 ?_)
    rw [← map_sub]
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨w, hw⟩ := (mem_boundaries_succ (f := f - g)).1 h
    exact mem_boundaries_succ.2 ⟨b m w, by rw [db, hw]⟩)

/- If the maps `b n` are bijective and `Z` is K-injective, `onDerived` is bijective. -/
theorem onDerived_bijective [Z.IsKInjective]
    (hb : ∀ n, Function.Bijective (b n)) (n : ℤ) : Function.Bijective (onDerived b db n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · intro x y e
    obtain ⟨a, ha, rfl⟩ := x.exists_rep
    obtain ⟨c, hc, rfl⟩ := y.exists_rep
    let f := cocycle _ (bclosed b a ha db)
    let g := cocycle _ (bclosed b c hc db)
    change derived f = derived g at e
    have hh : derived (f - g) = 0 := by
      rw [derived, map_sub, Functor.map_sub, Preadditive.sub_comp, sub_eq_zero]; exact e
    obtain ⟨v, hv⟩ := boundary_of_derived_zero rfl _ hh
    obtain ⟨w, rfl⟩ := (hb m).2 v
    refine DGExt.mk_eq_mk_iff.2 (mem_boundaries_succ.2 ⟨w, (hb _).1 ?_⟩)
    rw [← db, map_sub, dgDifferential_linearHomComplex]
    exact hv
  · intro φ
    obtain ⟨z, rfl⟩ := derived_surjective φ
    obtain ⟨a, ha⟩ := (hb (m + 1)).2 z.1
    have h : dgDifferential k (m + 1) a = 0 := by
      apply (hb _).1
      rw [← db, ha, map_zero, dgDifferential_linearHomComplex]
      exact z.δ_eq_zero _
    refine ⟨DGExt.mk a h, ?_⟩
    change derived (cocycle _ (bclosed b a h db)) = derived z
    exact congrArg derived (Subtype.ext ha)

end Legs

section Colimit

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {I : Type t} {W : DGCat k} {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q (CochainComplex A ℤ)}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {r : I → W} {T : I → CochainComplex A ℤ} {D : Tests H Y r T} {M : RightModule k W}
    {Z : CochainComplex A ℤ} (K : Weighted D M Z) {g : Q}
    (a : DGHom k 0 M (Y.obj g)) (ha : a ∈ dgCycles k M (Y.obj g))

/- The maps `K.leg i n`, as additive maps. -/
def legAdd (i : I) (n : ℤ) : DGHom k n (rep (r i)) M →+ DGHom k n (T i) Z :=
  AddMonoidHom.mk' (K.leg i n) (K.add_leg i n)

/- The map `K.leg i`, from cohomology classes to morphisms in the derived category. -/
def Weighted.legD (i : I) (n : ℤ) : DGExt k n (rep (r i)) M →
    (DerivedCategory.Q.obj (T i) ⟶ (DerivedCategory.Q.obj Z)⟦n⟧) :=
  onDerived (legAdd K i) (K.d_leg i) n

/- The chain map from the weighted colimit that evaluates `a`. -/
abbrev Weighted.map : Z ⟶ H.obj g :=
  (closedCochainCone (K.eval a) (K.eval_closed ((mem_dgCycles k).1 ha))).1

private theorem legD_map (i : I) (n : ℤ) (x : DGExt k n (rep (r i)) M) :
    K.legD i n x ≫ (DerivedCategory.Q.map (K.map a ha))⟦n⟧' =
      onDerived (fun l => (D.ev i g l).toAddMonoidHom) (fun _ => D.d_ev i g) n
        (x.comp (DGExt.mk a ((mem_dgCycles k).1 ha)) (add_zero n)) := by
  obtain ⟨z, hz, rfl⟩ := x.exists_rep
  let b := cocycle _ (bclosed (legAdd K i) z hz (K.d_leg i))
  change derived b ≫ (DerivedCategory.Q.map (K.map a ha))⟦n⟧' = _
  rw [← derived_postcomp, DGExt.mk_comp_mk]
  let t := dgComp k z a (add_zero n)
  have ht : dgDifferential k n t = 0 := DGExt.dgComp_closed hz ((mem_dgCycles k).1 ha) _
  let c := cocycle _ (bclosed (fun l => (D.ev i g l).toAddMonoidHom) t ht (fun _ => D.d_ev i g))
  change derived _ = derived c
  apply congrArg derived
  apply Subtype.ext
  rw [Cocycle.postcomp_coe]
  have he : (Cochain.ofHom (K.map a ha) : Cochain Z (H.obj g) 0) = K.eval a :=
    Cocycle.cochain_ofHom_homOf_eq_coe (Cocycle.mk (K.eval a) 1 (by omega)
      ((dgDifferential_linearHomComplex k 0 _).symm.trans (K.eval_closed ((mem_dgCycles k).1 ha))))
  rw [he]
  have e := K.leg_eval a i n n (add_zero n) z
  rw [dgComp_linearHomComplex k (K.leg i n z), mul_zero, Int.negOnePow_zero, one_smul] at e
  exact e

variable [hI : (H.obj g).IsKInjective]
    (hq : ∀ x, QuasiIso (moduleComponent
      ((DGFunctor.homEquivDGCycles k M (Y.obj g)).symm ⟨a, ha⟩) x))

include hq in
private theorem Weighted.bijective_legD_map (i : I) (n : ℤ) :
    Function.Bijective (fun x : DGExt k n (rep (r i)) M =>
      K.legD i n x ≫ (DerivedCategory.Q.map (K.map a ha))⟦n⟧') := by
  simp only [legD_map]
  have hbij (m : ℤ) : Function.Bijective (D.ev i g m).toAddMonoidHom :=
    (ConcreteCategory.isIso_iff_bijective ((D.val i g).hom.f m)).1 inferInstance
  exact (onDerived_bijective (fun l => (D.ev i g l).toAddMonoidHom) (fun _ => D.d_ev i g)
    hbij n).comp (bijective_comp_of_quasiIso a ha (hq (op (r i))) n)

include hq in
/- If the maps `K.legD i n` are surjective, maps from `T i` to the cone of `K.map` vanish. -/
theorem Weighted.cone_orthogonal (surj : ∀ i n, Function.Surjective (K.legD i n))
    (i : I) (n : ℤ) (z : DerivedCategory.Q.obj (T i) ⟶
      (DerivedCategory.Q.obj (mappingCone (K.map a ha)))⟦n⟧) : z = 0 := by
  apply third_zero _ (DerivedCategory.mappingCone_triangle_distinguished (K.map a ha)) _ _ n z
  intro m
  have h := K.bijective_legD_map a ha hq i m
  have he : Function.Bijective (K.legD i m) :=
    ⟨fun _ _ e => h.1 (congrArg (fun u => u ≫ (DerivedCategory.Q.map (K.map a ha))⟦m⟧') e),
      surj i m⟩
  exact (Function.Bijective.of_comp_iff
    (fun u => u ≫ (DerivedCategory.Q.map (K.map a ha))⟦m⟧') he).1 h

end Colimit

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
