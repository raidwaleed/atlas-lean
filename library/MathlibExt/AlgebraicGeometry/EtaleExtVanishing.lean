/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import MathlibExt.Algebra.Homology.DerivedCategory.ExtEffaceable
public import MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
public import MathlibExt.AlgebraicGeometry.EtaleAmitsur
public import MathlibExt.AlgebraicGeometry.SmallEtaleLocallyConstant

/-!
# Vanishing of the higher étale cohomology of the structure sheaf on affine schemes

Let `O` be the structure sheaf of the small étale site of a scheme `Y`, and let `U` be an affine
scheme which is étale over `Y`. We show that the groups `Ext^i(h(U), O)` vanish for `i > 0`, where
`h(U)` is the sheaf of modules which represents the sections over `U`
(`AlgebraicGeometry.EtaleExtVanishing.ext_unit_eq_zero`).

The proof is by induction on `i`, for all `U` at once. A class dies on an affine étale cover
`U' ⟶ U`, because it is killed by an epimorphism onto `h(U)`. The Čech complex of this cover is a
resolution of `h(U)`, whose terms have no Ext groups in lower degrees by induction, and the
associated complex of sections of `O` is the Amitsur complex, which is exact by faithfully flat
descent.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe u

open CategoryTheory Limits Opposite
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

namespace CategoryTheory.AugmentedEndofunctor

/-- A natural family of additive maps from the groups of morphisms `G w ⟶ F` to a contravariant
functor with values in modules is compatible with the differentials of the complexes of iterates. -/
theorem map_diff_comp {W A : Type*} [Category* W] [Category* A] [Preadditive A] {k : Type u}
    [Ring k] (T : W ⥤ W) (p : T ⟶ 𝟭 W) (x : W) (n : ℕ) {G : W ⥤ A}
    {S : W ⥤ (ModuleCat.{u} k)ᵒᵖ} {F : A} (Φ : ∀ w, (G.obj w ⟶ F) →+ (S.obj w).unop)
    (hΦ : ∀ {w w' : W} (g : w ⟶ w') (z : G.obj w' ⟶ F),
      Φ w (G.map g ≫ z) = (S.map g).unop (Φ w' z)) (z : G.obj (iter T x n) ⟶ F) :
    Φ _ (diff T p x n G ≫ z) = (diff T p x n S).unop (Φ _ z) := by
  induction n generalizing G S with
  | zero => exact hΦ _ z
  | succ n ih =>
    have h := ih (G := T ⋙ G) (S := T ⋙ S) (fun w ↦ Φ (T.obj w)) (fun g z ↦ hΦ (T.map g) z) z
    rw [diff_succ, diff_succ, Preadditive.sub_comp, map_sub]
    exact congrArg₂ (· - ·) (hΦ _ z) h

end CategoryTheory.AugmentedEndofunctor

namespace AlgebraicGeometry.EtaleExtVanishing

variable {Y : Scheme.{u}}

/-! ### Affine refinements of étale covers -/

private theorem isAffine_affineEtale (R : Y.AffineEtale) :
    IsAffine ((Scheme.AffineEtale.Spec Y).obj R).left := by
  rw [Scheme.AffineEtale.Spec_obj_left]
  infer_instance

/-- An étale cover of an affine scheme has a finite refinement by affine schemes. -/
theorem exists_finite_affine_refinement (U : Y.Etale) [IsAffine U.left] {S : Sieve U}
    (hS : S ∈ Y.smallEtaleTopology U) :
    ∃ (ι : Type u) (_ : Finite ι) (W : ι → Y.Etale) (a : ∀ i, W i ⟶ U),
      (∀ i, IsAffine (W i).left) ∧ (∀ i, S (a i)) ∧ ⋃ i, Set.range (a i).left = .univ := by
  let I := { p : Σ W : Y.Etale, W ⟶ U // S p.2 ∧ IsAffine p.1.left }
  let T : Sieve U := Sieve.ofArrows (fun p : I ↦ p.1.1) (fun p ↦ p.1.2)
  have hT : T ∈ Y.smallEtaleTopology U := by
    refine Y.smallEtaleTopology.transitive hS T fun V a ha ↦ Y.smallEtaleTopology.superset_covering
      ?_ ((Scheme.AffineEtale.Spec Y).is_cover_of_isCoverDense _ V)
    rintro Z b ⟨⟨R, b₁, b₂, rfl⟩⟩
    have h : T (b₂ ≫ a) := Sieve.ofArrows_mk _ _
      (⟨⟨_, b₂ ≫ a⟩, S.downward_closed ha b₂, isAffine_affineEtale R⟩ : I)
    have h' := T.downward_closed h b₁
    rwa [← Category.assoc] at h'
  have hT' := (Scheme.ofArrows_mem_smallEtaleTopology_iff _).1 hT
  have h (x : U.left) : ∃ p : I, x ∈ Set.range p.1.2.left := by
    have : x ∈ ⋃ p : I, Set.range p.1.2.left := by rw [hT']; trivial
    exact Set.mem_iUnion.1 this
  choose p hp using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ Set.range (p x).1.2.left)
    fun x _ ↦ (p x).1.2.left.isOpenMap.isOpen_range.mem_nhds (hp x)
  refine ⟨t, inferInstance, fun x ↦ (p x).1.1, fun x ↦ (p x).1.2, fun x ↦ (p x).2.2,
    fun x ↦ (p x).2.1, Set.eq_univ_of_univ_subset fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hx⟩

/-! ### Disjoint unions -/

section Sigma

variable {ι : Type u} (W : ι → Y.Etale)

/-- The disjoint union of a family of schemes étale over `Y`. -/
noncomputable def sigmaEtale : Y.Etale :=
  have : Etale (Sigma.desc fun i ↦ (W i).hom) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun i ↦ (W i).prop
  Scheme.Etale.mk (Sigma.desc fun i ↦ (W i).hom)

/-- The inclusion of a component in a disjoint union. -/
noncomputable def sigmaEtaleι (i : ι) : W i ⟶ sigmaEtale W :=
  MorphismProperty.Over.homMk (Sigma.ι (fun i ↦ (W i).left) i) (Sigma.ι_comp_desc _ _)

private theorem sigmaEtaleι_left (i : ι) :
    (sigmaEtaleι W i).left = Sigma.ι (fun i ↦ (W i).left) i := rfl

private theorem ofArrows_sigmaEtaleι_mem :
    Sieve.ofArrows _ (sigmaEtaleι W) ∈ Y.smallEtaleTopology (sigmaEtale W) := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨i, y, hy⟩ := (sigmaOpenCover fun i ↦ (W i).left).exists_eq x
  exact Set.mem_iUnion.2 ⟨i, y, hy⟩

variable {R : Sheaf Y.smallEtaleTopology RingCat.{u}} (M : SheafOfModules.{u} R)

/-- Sections on the components of a disjoint union come from a section on the disjoint union. -/
theorem exists_section_sigmaEtale (x : ∀ i, M.val.obj (op (W i))) :
    ∃ t : M.val.obj (op (sigmaEtale W)), ∀ i, M.val.map (sigmaEtaleι W i).op t = x i := by
  have h := (Presieve.isSheafFor_iff_generate _).2
    (M.isSheaf_forget _ (ofArrows_sigmaEtaleι_mem W))
  obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 h x fun i j Z a b hab ↦ by
    have hab' : a.left ≫ Sigma.ι (fun i ↦ (W i).left) i = b.left ≫ Sigma.ι (fun i ↦ (W i).left) j :=
      congrArg (fun φ : Z ⟶ sigmaEtale W ↦ φ.left) hab
    by_cases hij : i = j
    · subst hij
      obtain rfl : a = b := MorphismProperty.Over.Hom.ext ((cancel_mono _).1 hab')
      rfl
    · have : IsEmpty Z.left := isEmpty_of_commSq_sigmaι_of_ne ⟨hab'⟩ hij
      exact M.section_ext (Scheme.Etale.mem_smallEtaleTopology_of_isEmpty Z ⊥) fun V c hc ↦ hc.elim
  exact ⟨t, ht⟩

end Sigma

open SheafOfModules.CechResolution

/-- An epimorphism onto the sheaf represented by an affine étale scheme `U` splits over an affine
étale cover of `U`. -/
theorem exists_affine_cover {R : Sheaf Y.smallEtaleTopology RingCat.{u}} {M : SheafOfModules.{u} R}
    (U : Y.Etale) [IsAffine U.left] (q : M ⟶ (freeYoneda R).obj U) [Epi q] :
    ∃ (U' : Y.Etale) (f : U' ⟶ U), IsAffine U'.left ∧ Surjective f.left ∧
      ∃ g : (freeYoneda R).obj U' ⟶ M,
        g ≫ q = (freeYoneda R).map f := by
  obtain ⟨S, hS, h⟩ := exists_comp_eq_freeYoneda_map q
  obtain ⟨ι, _, W, a, hW, ha, ha'⟩ := exists_finite_affine_refinement U hS
  choose g hg using fun i ↦ h (W i) (a i) (ha i)
  have hw : (Sigma.desc (fun i ↦ (a i).left) : (∐ fun i ↦ (W i).left) ⟶ U.left) ≫ U.hom =
      Sigma.desc (fun i ↦ (W i).hom) := Sigma.hom_ext _ _ fun i ↦ by
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact MorphismProperty.Over.w (a i)
  let f : sigmaEtale W ⟶ U := MorphismProperty.Over.homMk (Sigma.desc fun i ↦ (a i).left) hw
  have hf (i : ι) : sigmaEtaleι W i ≫ f = a i :=
    MorphismProperty.Over.Hom.ext (Sigma.ι_comp_desc _ _)
  refine ⟨sigmaEtale W, f, ?_, ⟨fun x ↦ ?_⟩, ?_⟩
  · exact inferInstanceAs (IsAffine (∐ fun i ↦ (W i).left))
  · have hx : x ∈ ⋃ i, Set.range (a i).left := by rw [ha']; trivial
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx
    refine ⟨(sigmaEtaleι W i).left y, ?_⟩
    rw [← hf i]
    rfl
  · obtain ⟨t, ht⟩ := exists_section_sigmaEtale W M fun i ↦ freeYonedaEquiv (g i)
    refine ⟨freeYonedaEquiv.symm t, ?_⟩
    refine freeYoneda_hom_ext (ofArrows_sigmaEtaleι_mem W) ?_
    rintro V _ ⟨_, c, _, ⟨i⟩, rfl⟩
    have h₁ : (freeYoneda R).map (sigmaEtaleι W i) ≫
        freeYonedaEquiv.symm t = g i := by
      apply freeYonedaEquiv.injective
      rw [freeYonedaEquiv_map_comp, Equiv.apply_symm_apply, ht]
    rw [Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% h₁, hg, ← hf i,
      Functor.map_comp]

/-! ### Comparison of the Čech complex with the Amitsur complex -/

section Compare

variable (O : ∀ X : Scheme.{u}, EtaleStructureSource X)

/-- Morphisms to the structure sheaf are sections. -/
noncomputable def homUnitEquiv (U : Y.Etale) :
    ((freeYoneda (etaleStructureRing O Y)).obj U ⟶
      SheafOfModules.unit (etaleStructureRing O Y)) ≃+ Γ(U.left, ⊤) :=
  { freeYonedaEquiv with
    map_add' := freeYonedaEquiv_add }

private theorem homUnitEquiv_map_comp {U V : Y.Etale} (a : V ⟶ U)
    (z : (freeYoneda (etaleStructureRing O Y)).obj U ⟶
      SheafOfModules.unit (etaleStructureRing O Y)) :
    homUnitEquiv O V ((freeYoneda (etaleStructureRing O Y)).map a ≫ z) =
      EtaleAmitsur.res a (homUnitEquiv O U z) :=
  freeYonedaEquiv_map_comp a z

variable {U U' : Y.Etale} (f : U' ⟶ U)

/-- The complex of morphisms from the Čech complex to the structure sheaf is the Amitsur complex. -/
theorem homUnitEquiv_cechD_comp (n : ℕ)
    (z : (freeYoneda (etaleStructureRing O Y)).obj
      (SheafOfModules.cechObj f n).left ⟶ SheafOfModules.unit (etaleStructureRing O Y)) :
    EtaleAmitsur.toModule (SheafOfModules.cechObj f (n + 1))
        (homUnitEquiv O _ (SheafOfModules.cechD (etaleStructureRing O Y) f n ≫ z)) =
      EtaleAmitsur.amitsurD f n
        (EtaleAmitsur.toModule (SheafOfModules.cechObj f n) (homUnitEquiv O _ z)) :=
  AugmentedEndofunctor.map_diff_comp (SheafOfModules.cechFunctor f) (SheafOfModules.cechCounit f)
    (Over.mk (𝟙 U)) n (G := Over.forget U ⋙ freeYoneda (etaleStructureRing O Y))
    (S := EtaleAmitsur.sectionsFunctor U)
    (fun w ↦ (EtaleAmitsur.toModule w).toAddMonoidHom.comp (homUnitEquiv O w.left).toAddMonoidHom)
    (fun {w _} g z ↦ congrArg (EtaleAmitsur.toModule w) (homUnitEquiv_map_comp O g.left z)) z

private theorem exists_cechD_comp_eq [IsAffine U.left] [IsAffine U'.left]
    [Surjective f.left] (n : ℕ)
    (z : (freeYoneda (etaleStructureRing O Y)).obj
      (SheafOfModules.cechObj f (n + 1)).left ⟶ SheafOfModules.unit (etaleStructureRing O Y))
    (hz : SheafOfModules.cechD (etaleStructureRing O Y) f (n + 1) ≫ z = 0) :
    ∃ w, SheafOfModules.cechD (etaleStructureRing O Y) f n ≫ w = z := by
  have h := homUnitEquiv_cechD_comp O f (n + 1) z
  rw [hz, map_zero, map_zero] at h
  obtain ⟨y, hy⟩ := (EtaleAmitsur.exact_amitsurD f n _).1 h.symm
  obtain ⟨y, rfl⟩ := (EtaleAmitsur.toModule _).surjective y
  obtain ⟨w, rfl⟩ := (homUnitEquiv O _).surjective y
  refine ⟨w, (homUnitEquiv O _).injective ((EtaleAmitsur.toModule _).injective ?_)⟩
  rw [homUnitEquiv_cechD_comp, hy]

end Compare

/-- **Vanishing of the higher étale cohomology of the structure sheaf on affine schemes.** -/
theorem ext_unit_eq_zero (O : ∀ X : Scheme.{u}, EtaleStructureSource X)
    [HasExt.{u + 1} (EtaleModules O Y)] (i : ℕ) (U : Y.Etale) [IsAffine U.left]
    (e : Abelian.Ext.{u + 1} ((freeYoneda (etaleStructureRing O Y)).obj U)
      (SheafOfModules.unit (etaleStructureRing O Y)) (i + 1)) : e = 0 := by
  induction i using Nat.strong_induction_on generalizing U with
  | _ i ih =>
    obtain ⟨M, p, _, hp⟩ := Abelian.Ext.exists_epi_comp_eq_zero e
    obtain ⟨U', f, _, _, g, hg⟩ := exists_affine_cover U p
    let R := etaleStructureRing O Y
    let ε : (freeYoneda R).obj (SheafOfModules.cechObj f 1).left ⟶
      (freeYoneda R).obj U := SheafOfModules.cechD R f 0
    have hf : Sieve.generate (Presieve.singleton f) ∈ Y.smallEtaleTopology U := by
      have h : Sieve.ofArrows (fun _ : PUnit.{1} ↦ U') (fun _ ↦ f) ∈ Y.smallEtaleTopology U := by
        rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.iUnion_const]
        exact f.left.surjective.range_eq
      rwa [Sieve.ofArrows, Presieve.ofArrows_pUnit] at h
    have hε : Epi ε := SheafOfModules.epi_cechD f hf
    have hε' : (Abelian.Ext.mk₀ ε).comp e (zero_add _) = 0 := by
      have h : ε = (freeYoneda R).map (pullback.snd (𝟙 U) f) ≫ g ≫ p := by
        rw [hg, ← Functor.map_comp, ← pullback.condition, Category.comp_id]
        exact congrArg (freeYoneda R).map (SheafOfModules.cechCounit_app_left f _)
      rw [h, ← Abelian.Ext.mk₀_comp_mk₀_assoc, ← Abelian.Ext.mk₀_comp_mk₀_assoc, hp,
        Abelian.Ext.comp_zero, Abelian.Ext.comp_zero]
    exact Abelian.Ext.eq_zero_of_resolution i
      (fun n ↦ (freeYoneda R).obj (SheafOfModules.cechObj f (n + 1)).left) ε
      (fun n ↦ SheafOfModules.cechD R f (n + 1)) (SheafOfModules.cechD_comp_cechD f 0)
      (fun n ↦ SheafOfModules.cechD_comp_cechD f (n + 1)) hε (SheafOfModules.exact_cechD f 0)
      (fun n ↦ SheafOfModules.exact_cechD f (n + 1))
      (fun n j hj e ↦ by
        have := EtaleAmitsur.isAffine_cechObj f (n + 1)
        exact ih j hj _ e) (exists_cechD_comp_eq O f (i + 1)) e hε'

end AlgebraicGeometry.EtaleExtVanishing
