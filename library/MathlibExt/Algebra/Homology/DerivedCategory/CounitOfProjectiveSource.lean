/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.Derived.CounitOfResolution
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import MathlibExt.Algebra.Homology.DerivedCategory.Opposite
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# A left derived functor on bounded above complexes with terms in a resolving class

Let `F : M ⥤ N` be an additive functor between abelian categories, and let `a : A ⥤ M` be an exact
functor with a right inverse from an abelian category with enough projectives. If `F` preserves
quasi-isomorphisms between bounded above complexes with terms in a class of objects that contains
the images under `a` of the projective objects, then the left derived functor of `F` on cochain
complexes is computed by `F` on bounded above complexes with terms in this class.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u₁ v₁ u₂ v₂ u₃ v₃ w w'

namespace CochainComplex

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

private theorem exists_projective_quasiIso [EnoughProjectives A] (K : CochainComplex A ℤ) (n : ℤ)
    [K.IsStrictlyLE n] :
    ∃ (P : CochainComplex A ℤ) (π : P ⟶ K),
      P.IsStrictlyLE n ∧ (∀ i, Projective (P.X i)) ∧ QuasiIso π := by
  let E := CochainComplex.opEquivalence A
  let L := E.functor.obj (op K)
  have : L.IsStrictlyGE (-n) := CochainComplex.isStrictlyGE_opEquivalence_obj A K n
  obtain ⟨I, i, hi, hI, _⟩ := Plus.modelCategoryQuillen.exists_quasiIso_injective L (-n)
  let P := unop (E.inverse.obj I)
  have hP : P.IsStrictlyLE n := CochainComplex.isStrictlyLE_opEquivalence_inverse_obj A I n
  have : QuasiIso (E.inverse.map i).unop :=
    DerivedCategory.Opposite.cochain_inverse_map_quasiIso A i hi
  let e : unop (E.inverse.obj L) ≅ K := (E.unitIso.app (op K)).unop
  refine ⟨P, (E.inverse.map i).unop ≫ e.hom, hP, fun j => ?_, inferInstance⟩
  change Projective (unop (I.X (-j)))
  infer_instance

private theorem isIso_Qh_map [HasDerivedCategory.{w} A] {K L : CochainComplex A ℤ} (s : K ⟶ L)
    [QuasiIso s] :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map s)) :=
  (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) s).2 inferInstance

private theorem quasiIso_of_isIso_Qh_map [HasDerivedCategory.{w} A] {K L : CochainComplex A ℤ}
    (s : K ⟶ L)
    (hs : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map s))) :
    QuasiIso s :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso (C := A) s).1
    ((NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) s).1 hs)

/-- Postcomposition with a quasi-isomorphism is a bijection on homotopy classes of maps from a
K-projective complex. -/
private theorem postcomp_bijective (P : CochainComplex A ℤ) [P.IsKProjective]
    {K L : CochainComplex A ℤ} (s : K ⟶ L) [QuasiIso s] :
    Function.Bijective (fun p : (HomotopyCategory.quotient A (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj K =>
        p ≫ (HomotopyCategory.quotient A _).map s) := by
  have h := IsKProjective.leftOrthogonal P
  rw [← ObjectProperty.isColocal_trW, ← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  exact h _ ((HomotopyCategory.quotient_map_mem_quasiIso_iff s).2
    (show QuasiIso s by infer_instance))

end CochainComplex

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [EnoughProjectives A]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] {N : Type u₃} [Category.{v₃} N] [Abelian N]

section resolution

variable (n : ℤ)

variable (r : M ⥤ A) [r.Additive]

/-- The image under `r` of the truncation of a cochain complex. -/
private noncomputable abbrev truncImage : CochainComplex M ℤ ⥤ CochainComplex A ℤ :=
  (ComplexShape.embeddingUpIntLE n).truncLEFunctor M ⋙ r.mapHomologicalComplex (.up ℤ)

private instance (K : CochainComplex M ℤ) : ((truncImage n r).obj K).IsStrictlyLE n := by
  change CochainComplex.IsStrictlyLE ((r.mapHomologicalComplex (.up ℤ)).obj (K.truncLE n)) n
  infer_instance

/-- A projective resolution of the image under `r` of the truncation of `K`. -/
private noncomputable def res (K : CochainComplex M ℤ) : CochainComplex A ℤ :=
  (CochainComplex.exists_projective_quasiIso ((truncImage n r).obj K) n).choose

/-- The augmentation of the projective resolution `res`. -/
private noncomputable def resπ (K : CochainComplex M ℤ) : res n r K ⟶ (truncImage n r).obj K :=
  (CochainComplex.exists_projective_quasiIso ((truncImage n r).obj K) n).choose_spec.choose

private instance (K : CochainComplex M ℤ) : (res n r K).IsStrictlyLE n :=
  (CochainComplex.exists_projective_quasiIso ((truncImage n r).obj K) n).choose_spec.choose_spec.1

private instance (K : CochainComplex M ℤ) (i : ℤ) : Projective ((res n r K).X i) :=
  (CochainComplex.exists_projective_quasiIso
    ((truncImage n r).obj K) n).choose_spec.choose_spec.2.1 i

private instance (K : CochainComplex M ℤ) : QuasiIso (resπ n r K) :=
  (CochainComplex.exists_projective_quasiIso ((truncImage n r).obj K) n).choose_spec.choose_spec.2.2

private instance (K : CochainComplex M ℤ) : (res n r K).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ n

private theorem resMap_exists {K L : CochainComplex M ℤ} (f : K ⟶ L) :
    ∃ p : (HomotopyCategory.quotient A (.up ℤ)).obj (res n r K) ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj (res n r L),
      p ≫ (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r L) =
        (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r K ≫ (truncImage n r).map f) :=
  (CochainComplex.postcomp_bijective (res n r K) (resπ n r L)).2 _

private theorem res_hom_ext {K L : CochainComplex M ℤ}
    {p p' : (HomotopyCategory.quotient A (.up ℤ)).obj (res n r K) ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj (res n r L)}
    (h : p ≫ (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r L) =
      p' ≫ (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r L)) : p = p' :=
  (CochainComplex.postcomp_bijective (res n r K) (resπ n r L)).1 h

/-- The projective resolution `res`, as a functor to the homotopy category. -/
private noncomputable def resFunctor : CochainComplex M ℤ ⥤ HomotopyCategory A (.up ℤ) where
  obj K := (HomotopyCategory.quotient A (.up ℤ)).obj (res n r K)
  map f := (resMap_exists n r f).choose
  map_id K := by
    apply res_hom_ext
    rw [(resMap_exists n r (𝟙 K)).choose_spec, Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp {K L P} f g := by
    apply res_hom_ext
    have hf := (resMap_exists n r f).choose_spec
    have hg := (resMap_exists n r g).choose_spec
    rw [(resMap_exists n r (f ≫ g)).choose_spec, Category.assoc, hg,
      Functor.map_comp _ (resπ n r L), reassoc_of% hf]
    simp only [Functor.map_comp, Category.assoc]
    rfl

/-- The augmentation of the projective resolution `resFunctor`. -/
private noncomputable def resNatTrans :
    resFunctor n r ⟶ truncImage n r ⋙ HomotopyCategory.quotient A (.up ℤ) where
  app K := (HomotopyCategory.quotient A (.up ℤ)).map (resπ n r K)
  naturality K L f := by
    refine ((resMap_exists n r f).choose_spec).trans ?_
    rw [Functor.map_comp]
    rfl

end resolution

open DerivedCategory

variable [HasDerivedCategory.{w} M] [HasDerivedCategory.{w'} N]

/-- Let `M` and `N` be abelian categories with derived categories, and `F : M ⥤ N` additive.
If `F` preserves quasi-isomorphisms from the integer-indexed cochain complex `K` to `L` in `M`,
then it sends any homotopy class from `K` to `L` inverted in the derived category of `M` to one
inverted in the derived category of `N`. -/
private theorem isIso_mapHomotopy_of_quasiIso (F : M ⥤ N) [hAdd : F.Additive]
    {K L : CochainComplex M ℤ}
    (hF : ∀ f : K ⟶ L, QuasiIso f → QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f))
    (g : (HomotopyCategory.quotient M (.up ℤ)).obj K ⟶ (HomotopyCategory.quotient M (.up ℤ)).obj L)
    (hg : IsIso (Qh.map g)) : IsIso (Qh.map ((F.mapHomotopyCategory (.up ℤ)).map g)) := by
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient M (.up ℤ)).map_surjective g
  have := hF f (CochainComplex.quasiIso_of_isIso_Qh_map f hg)
  exact CochainComplex.isIso_Qh_map ((F.mapHomologicalComplex (.up ℤ)).map f)

-- Let `F : M ⥤ N` be an additive functor between abelian categories, and let `LF` be a left derived
-- functor of the functor induced by `F` on cochain complexes, with counit `α`. Let `a : A ⥤ M` be
-- an exact functor from an abelian category with enough projectives, with an additive functor `r :
-- M ⥤ A` such that `r ⋙ a` is isomorphic to the identity. Let `good` be a property of objects of
-- `M` that holds for `a.obj P` with `P` projective, and assume that `F` preserves
-- quasi-isomorphisms between bounded above complexes with good terms. Then `α` is an isomorphism on
-- every bounded above complex with good terms.
public theorem isIso_leftDerivedCounit_of_projective_source
    (a : A ⥤ M) [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
    (r : M ⥤ A) [r.Additive] (c : r ⋙ a ≅ 𝟭 M) (F : M ⥤ N) [F.Additive]
    {LF : DerivedCategory M ⥤ DerivedCategory N}
    (α : Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q)
    [LF.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso M (.up ℤ))]
    (good : ObjectProperty M) (hgood : ∀ P : A, Projective P → good (a.obj P))
    (hF : ∀ ⦃K L : CochainComplex M ℤ⦄ (f : K ⟶ L) (n : ℤ) [K.IsStrictlyLE n] [L.IsStrictlyLE n],
      (∀ i, good (K.X i)) → (∀ i, good (L.X i)) → QuasiIso f →
        QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f))
    (R : CochainComplex M ℤ) (n : ℤ) [R.IsStrictlyLE n] (hR : ∀ i, good (R.X i)) :
    IsIso (α.app R) := by
  let q := HomotopyCategory.quotient M (.up ℤ)
  let Φ := F.mapHomotopyCategory (.up ℤ) ⋙ Qh
  let e : q ⋙ Qh ≅ Q := quotientCompQhIso M
  let e' : q ⋙ Φ ≅ F.mapHomologicalComplex (.up ℤ) ⋙ Q :=
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) (quotientCompQhIso N)
  obtain ⟨ε, hε⟩ : ∃ ε : Qh ⋙ LF ⟶ Φ, Functor.whiskerLeft q ε =
      Functor.whiskerRight e.hom LF ≫ α ≫ e'.inv :=
    ((Functor.whiskeringLeft _ _ (DerivedCategory N)).obj q).map_surjective _
  let S : CochainComplex M ℤ ⥤ HomotopyCategory M (.up ℤ) :=
    resFunctor n r ⋙ a.mapHomotopyCategory (.up ℤ)
  let aC := a.mapHomologicalComplex (.up ℤ)
  let τ := (ComplexShape.embeddingUpIntLE n).truncLEFunctor M
  let κ : r.mapHomologicalComplex (.up ℤ) ⋙ aC ≅ 𝟭 _ :=
    NatIso.mapHomologicalComplex c (.up ℤ) ≪≫ Functor.mapHomologicalComplexIdIso M (.up ℤ)
  let δ : S ⟶ τ ⋙ q :=
    Functor.whiskerRight (resNatTrans n r) (a.mapHomotopyCategory (.up ℤ)) ≫
      Functor.whiskerRight (Functor.whiskerLeft τ κ.hom) q
  let σ : S ⟶ q := δ ≫ Functor.whiskerRight ((ComplexShape.embeddingUpIntLE n).ιTruncLENatTrans M) q
  have hδ (K : CochainComplex M ℤ) : IsIso (Qh.map (δ.app K)) := by
    change IsIso (Qh.map (q.map (aC.map (resπ n r K)) ≫ q.map (κ.hom.app (τ.obj K))))
    rw [← q.map_comp]
    dsimp only [aC]
    exact CochainComplex.isIso_Qh_map _
  have hQ : (HomologicalComplex.quasiIso M (.up ℤ)).IsInvertedBy (S ⋙ Qh) := by
    intro K L f hf
    change QuasiIso f at hf
    have : QuasiIso (τ.map f) :=
      (CochainComplex.quasiIso_truncLEMap_iff f n).2 fun _ _ => inferInstance
    have : IsIso (Qh.map ((τ ⋙ q).map f)) := CochainComplex.isIso_Qh_map (τ.map f)
    have : IsIso (Qh.map (S.map f) ≫ Qh.map (δ.app L)) := by
      rw [← Functor.map_comp, δ.naturality, Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right (Qh.map (S.map f)) (Qh.map (δ.app L))
  have hS (K : CochainComplex M ℤ) (i : ℤ) : good ((aC.obj (res n r K)).X i) :=
    hgood _ inferInstance
  have hle (K : CochainComplex M ℤ) : CochainComplex.IsStrictlyLE (aC.obj (res n r K)) n := by
    dsimp only [aC]
    infer_instance
  have hΦ : (HomologicalComplex.quasiIso M (.up ℤ)).IsInvertedBy (S ⋙ Φ) :=
    fun K L f hf => isIso_mapHomotopy_of_quasiIso F (fun g => hF g n (hS K) (hS L))
      (S.map f) (hQ f hf)
  have h₁ : IsIso (Qh.map (σ.app R)) := by
    change IsIso (Qh.map (δ.app R ≫ q.map (R.ιTruncLE n)))
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' (hδ R) (CochainComplex.isIso_Qh_map (R.ιTruncLE n))
  have h₂ : IsIso (Φ.map (σ.app R)) :=
    isIso_mapHomotopy_of_quasiIso F (fun g => hF g n (hS R) hR) (σ.app R) h₁
  refine Functor.isIso_leftDerivedCounit_of_resolution
    (W := HomologicalComplex.quasiIso M (.up ℤ)) α e e' ε (fun K => ?_) σ hQ hΦ R
  have h : ε.app (q.obj K) = LF.map (e.hom.app K) ≫ α.app K ≫ e'.inv.app K := congr_app hε K
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  exact congrArg (LF.map (e.hom.app K) ≫ ·) (Category.comp_id (α.app K))

end CategoryTheory
