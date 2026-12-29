/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import MathlibExt.CategoryTheory.Preadditive.AugmentedEndofunctor

/-!
# Sheaves of modules represented by the objects of a site

Let `R` be a sheaf of rings on a site. For every object `U` of the site,
`(SheafOfModules.CechResolution.freeYoneda R).obj U` represents the functor of sections over `U`
(`SheafOfModules.CechResolution.freeYonedaEquiv`). It is the sheaf associated with the free
presheaf of modules on the presheaf represented by `U`.

An epimorphism onto this sheaf splits locally on `U`
(`SheafOfModules.CechResolution.exists_comp_eq_freeYoneda_map`). The Čech complex of a covering
morphism `f : U' ⟶ U` resolves the sheaf: its augmentation is an epimorphism
(`SheafOfModules.epi_cechD`) and it is exact in positive degrees (`SheafOfModules.exact_cechD`).
-/

@[expose] public section

universe u w

open CategoryTheory Limits Opposite

namespace PresheafOfModules

variable {C : Type w} [Category.{u} C] {R : Cᵒᵖ ⥤ RingCat.{u}}

/-- Exactness of a short complex of presheaves of modules is checked on sections. -/
theorem exact_of_forall_evaluation (S : ShortComplex (PresheafOfModules.{u} R))
    (h : ∀ V : Cᵒᵖ, (S.map (evaluation R V)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  ext V x
  have h₁ : IsZero ((evaluation R V).obj S.homology) :=
    ((S.map (evaluation R V)).exact_iff_isZero_homology.1 (h V)).of_iso
      (S.mapHomologyIso (evaluation R V)).symm
  have := ModuleCat.subsingleton_of_isZero h₁
  exact Subsingleton.elim (α := (evaluation R V).obj S.homology) _ _

end PresheafOfModules

namespace SheafOfModules

variable {C : Type w} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

namespace CechResolution

variable (R) in
/-- The functor sending each object to the sheaf of modules representing sections over it. -/
noncomputable def freeYoneda : C ⥤ SheafOfModules.{u} R :=
  yoneda ⋙ PresheafOfModules.free R.obj ⋙ PresheafOfModules.sheafification (𝟙 R.obj)

/-- Morphisms from the sheaf of modules `(freeYoneda R).obj U` are sections over `U`. -/
noncomputable def freeYonedaEquiv {U : C} {M : SheafOfModules.{u} R} :
    ((freeYoneda R).obj U ⟶ M) ≃ M.val.obj (op U) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).trans PresheafOfModules.freeYonedaEquiv

private theorem freeYonedaEquiv_comp {U : C} {M N : SheafOfModules.{u} R}
    (f : (freeYoneda R).obj U ⟶ M) (g : M ⟶ N) :
    freeYonedaEquiv (f ≫ g) = g.val.app (op U) (freeYonedaEquiv f) :=
  (congrArg PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_right f g)).trans
      (PresheafOfModules.freeYonedaEquiv_comp _ _)

private theorem _root_.PresheafOfModules.freeYonedaEquiv_map_comp {R : Cᵒᵖ ⥤ RingCat.{u}} {U V : C}
    {M : PresheafOfModules.{u} R} (a : V ⟶ U)
    (f : (PresheafOfModules.free R).obj (yoneda.obj U) ⟶ M) :
    PresheafOfModules.freeYonedaEquiv ((PresheafOfModules.free R).map (yoneda.map a) ≫ f) =
      M.map a.op (PresheafOfModules.freeYonedaEquiv f) := by
  have h := (PresheafOfModules.freeAdjunction R).homEquiv_naturality_left (yoneda.map a) f
  rw [PresheafOfModules.freeAdjunction_homEquiv, PresheafOfModules.freeAdjunction_homEquiv] at h
  exact (congrArg yonedaEquiv h).trans (yonedaEquiv_naturality _ a).symm

/-- Precomposition with a free Yoneda map restricts the corresponding section. -/
theorem freeYonedaEquiv_map_comp {U V : C} {M : SheafOfModules.{u} R} (a : V ⟶ U)
    (f : (freeYoneda R).obj U ⟶ M) :
    freeYonedaEquiv ((freeYoneda R).map a ≫ f) = M.val.map a.op (freeYonedaEquiv f) :=
  (congrArg PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_left _ f)).trans
      (PresheafOfModules.freeYonedaEquiv_map_comp a _)

private theorem freeYonedaEquiv_eq_app {U : C} {M : SheafOfModules.{u} R}
    (f : (freeYoneda R).obj U ⟶ M) :
    freeYonedaEquiv f = f.val.app (op U) (freeYonedaEquiv (𝟙 _)) := by
  rw [← freeYonedaEquiv_comp, Category.id_comp]

/-- The free Yoneda equivalence takes sums of morphisms to sums of sections. -/
theorem freeYonedaEquiv_add {U : C} {M : SheafOfModules.{u} R}
    (f g : (freeYoneda R).obj U ⟶ M) :
    freeYonedaEquiv (f + g) = freeYonedaEquiv f + freeYonedaEquiv g := by
  rw [freeYonedaEquiv_eq_app f, freeYonedaEquiv_eq_app g, freeYonedaEquiv_eq_app (f + g)]
  rfl

end CechResolution

/-- Sheafification of presheaves of modules over the underlying ring presheaf is additive. -/
noncomputable instance additive_sheafification :
    (PresheafOfModules.sheafification (𝟙 R.obj) : _ ⥤ SheafOfModules.{u} R).Additive :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).left_adjoint_additive

/-- An epimorphism of sheaves of modules is locally surjective. -/
theorem isLocallySurjective_of_epi {M N : SheafOfModules.{u} R} (q : M ⟶ N) [Epi q] :
    PresheafOfModules.IsLocallySurjective J q.val := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let F := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  let adj : L ⊣ F := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let H := SheafOfModules.toSheaf R
  have h₁ : L.map (F.map q) ≫ adj.counit.app N = adj.counit.app M ≫ q := adj.counit.naturality q
  have h₂ : Epi (L.map (F.map q)) := by
    have : L.map (F.map q) = (adj.counit.app M ≫ q) ≫ inv (adj.counit.app N) := by
      rw [← h₁, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  have h₃ : IsZero (L.obj (cokernel (F.map q))) :=
    (Preadditive.epi_iff_isZero_cokernel _).1 h₂ |>.of_iso (PreservesCokernel.iso L (F.map q))
  have h₄ : IsZero (cokernel ((L ⋙ H).map (F.map q))) :=
    (H.map_isZero h₃).of_iso (PreservesCokernel.iso (PresheafOfModules.toPresheaf R.obj ⋙
      presheafToSheaf J AddCommGrpCat.{u}) (F.map q)).symm
  have h₅ : Epi (H.map (L.map (F.map q))) :=
    (Preadditive.epi_iff_isZero_cokernel ((L ⋙ H).map (F.map q))).2 h₄
  have h₆ : Epi (H.map q) := by
    have h : H.map (L.map (F.map q)) ≫ H.map (adj.counit.app N) =
        H.map (adj.counit.app M) ≫ H.map q := by
      rw [← H.map_comp, ← H.map_comp, h₁]
    have : Epi (H.map (adj.counit.app M) ≫ H.map q) := by
      rw [← h]
      infer_instance
    exact epi_of_epi (H.map (adj.counit.app M)) _
  exact (Sheaf.isLocallySurjective_iff_epi' _ (H.map q)).2 h₆

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The presheaf of sets underlying a sheaf of modules is a sheaf. -/
theorem isSheaf_forget (M : SheafOfModules.{u} R) :
    Presieve.IsSheaf J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}) :=
  (isSheaf_iff_isSheaf_of_type J _).1
    ((sheafCompose J (CategoryTheory.forget AddCommGrpCat.{u})).obj
      ((SheafOfModules.toSheaf R).obj M)).property

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Two sections of a sheaf of modules which agree on a covering sieve are equal. -/
theorem section_ext (M : SheafOfModules.{u} R) {U : C} {S : Sieve U} (hS : S ∈ J U)
    {x y : M.val.obj (op U)}
    (h : ∀ (V : C) (a : V ⟶ U), S a → M.val.map a.op x = M.val.map a.op y) : x = y :=
  (M.isSheaf_forget S hS).isSeparatedFor.ext h

namespace CechResolution

/-- An epimorphism onto the sheaf of modules represented by `U` splits locally on `U`. -/
theorem exists_comp_eq_freeYoneda_map {U : C} {M : SheafOfModules.{u} R}
    (q : M ⟶ (freeYoneda R).obj U) [Epi q] : ∃ S ∈ J U, ∀ (V : C) (a : V ⟶ U), S a →
      ∃ g : (freeYoneda R).obj V ⟶ M, g ≫ q = (freeYoneda R).map a := by
  have := isLocallySurjective_of_epi q
  refine ⟨_, Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R.obj).map q.val)
    (U := op U) (freeYonedaEquiv (𝟙 _)), fun V a ⟨t, ht⟩ ↦ ?_⟩
  let t' : M.val.obj (op V) := t
  refine ⟨freeYonedaEquiv.symm t', freeYonedaEquiv.injective ?_⟩
  rw [freeYonedaEquiv_comp, Equiv.apply_symm_apply]
  have h := freeYonedaEquiv_map_comp a (𝟙 ((freeYoneda R).obj U))
  rw [Category.comp_id] at h
  exact ht.trans h.symm

/-- Morphisms from the sheaf of modules represented by `U` agree if they agree on a covering sieve
of `U`. -/
theorem freeYoneda_hom_ext {U : C} {M : SheafOfModules.{u} R} {S : Sieve U} (hS : S ∈ J U)
    {g₁ g₂ : (freeYoneda R).obj U ⟶ M}
    (h : ∀ (V : C) (a : V ⟶ U), S a → (freeYoneda R).map a ≫ g₁ = (freeYoneda R).map a ≫ g₂) :
    g₁ = g₂ := by
  apply freeYonedaEquiv.injective
  refine M.section_ext hS fun V a ha ↦ ?_
  rw [← freeYonedaEquiv_map_comp, ← freeYonedaEquiv_map_comp, h V a ha]

end CechResolution

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Sections of a sheaf of modules over a terminal object extend to compatible families. -/
theorem exists_sections_of_isTerminal {T : C} (hT : IsTerminal T) (M : SheafOfModules.{u} R)
    (x : M.val.obj (op T)) : ∃ s : M.sections, s.val (op T) = x := by
  refine ⟨PresheafOfModules.sectionsMk (fun U ↦ M.val.map (hT.from U.unop).op x) ?_, ?_⟩
  · intro U V f
    rw [← PresheafOfModules.map_comp_apply]
    exact congrArg (fun a : V.unop ⟶ T ↦ M.val.map a.op x) (hT.hom_ext _ _)
  · refine (congrArg (fun a : T ⟶ T ↦ M.val.map a.op x) (hT.hom_ext _ (𝟙 T))).trans ?_
    exact (congrArg (fun φ : M.val.presheaf.obj (op T) ⟶ M.val.presheaf.obj (op T) ↦ φ x)
      (M.val.presheaf.map_id (op T)))

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A section over a terminal object determines a compatible family of sections. -/
theorem sections_ext_of_isTerminal {T : C} (hT : IsTerminal T) (M : SheafOfModules.{u} R)
    {s s' : M.sections} (h : s.val (op T) = s'.val (op T)) : s = s' := by
  refine Subtype.ext (funext fun U ↦ ?_)
  exact (s.property (hT.from U.unop).op).symm.trans ((congrArg _ h).trans
    (s'.property (hT.from U.unop).op))

namespace CechResolution

variable (R) in
/-- The section `1` of the structure sheaf over `U`, as a morphism. -/
noncomputable def freeYonedaToUnit (U : C) : (freeYoneda R).obj U ⟶ unit R :=
  freeYonedaEquiv.symm (show (unit R).val.obj (op U) from (1 : R.obj.obj (op U)))

private theorem freeYonedaEquiv_freeYonedaToUnit_comp (U : C) {M : SheafOfModules.{u} R}
    (z : unit R ⟶ M) :
    freeYonedaEquiv (freeYonedaToUnit R U ≫ z) = (M.unitHomEquiv z).val (op U) := by
  refine (freeYonedaEquiv_comp (freeYonedaToUnit R U) z).trans ?_
  exact congrArg (z.val.app (op U)) (freeYonedaEquiv.apply_symm_apply _)

/-- The structure sheaf is the sheaf of modules represented by a terminal object. -/
theorem isIso_freeYonedaToUnit {T : C} (hT : IsTerminal T) : IsIso (freeYonedaToUnit R T) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  constructor
  · intro z z' hz
    refine M.unitHomEquiv.injective (sections_ext_of_isTerminal hT M ?_)
    rw [← freeYonedaEquiv_freeYonedaToUnit_comp, ← freeYonedaEquiv_freeYonedaToUnit_comp]
    exact congrArg freeYonedaEquiv hz
  · intro g
    obtain ⟨s, hs⟩ := exists_sections_of_isTerminal hT M (freeYonedaEquiv g)
    refine ⟨M.unitHomEquiv.symm s, freeYonedaEquiv.injective ?_⟩
    refine (freeYonedaEquiv_freeYonedaToUnit_comp _ _).trans (Eq.trans ?_ hs)
    exact congrArg (fun s : M.sections ↦ s.val (op T)) (M.unitHomEquiv.apply_symm_apply s)

/-- A morphism which generates a covering sieve induces an epimorphism on the represented sheaves
of modules. -/
theorem epi_freeYoneda_map {U V : C} (a : V ⟶ U)
    (ha : Sieve.generate (Presieve.singleton a) ∈ J U) : Epi ((freeYoneda R).map a) where
  left_cancellation {M} g₁ g₂ h := by
    refine freeYoneda_hom_ext ha ?_
    rintro W _ ⟨V', b, c, ⟨⟩, rfl⟩
    rw [Functor.map_comp, Category.assoc, Category.assoc, h]

end CechResolution

/-! ### The Čech resolution -/

section Cech

variable {U U' : C} (f : U' ⟶ U) [HasPullbacksAlong f]

/-- The endofunctor of the slice category over `U` given by the product with `f : U' ⟶ U`. -/
noncomputable abbrev cechFunctor : Over U ⥤ Over U := Over.pullback f ⋙ Over.map f

/-- The projection from the product with `f : U' ⟶ U`. -/
noncomputable abbrev cechCounit : cechFunctor f ⟶ 𝟭 (Over U) := (Over.mapPullbackAdj f).counit

/-- The underlying arrow of the Čech counit is the first pullback projection. -/
theorem cechCounit_app_left (w : Over U) : ((cechCounit f).app w).left = pullback.fst w.hom f := by
  simp

/-- The objects of the Čech nerve of `f : U' ⟶ U`, augmented by `U` in degree zero. -/
noncomputable abbrev cechObj (n : ℕ) : Over U :=
  AugmentedEndofunctor.iter (cechFunctor f) (Over.mk (𝟙 U)) n

/-- The sections over `V` of the free presheaves of modules represented by the objects over `U`. -/
noncomputable abbrev cechSections (R : Cᵒᵖ ⥤ RingCat.{u}) (V U : C) :
    Over U ⥤ ModuleCat.{u} (R.obj (op V)) :=
  Over.forget U ⋙ yoneda ⋙ PresheafOfModules.free R ⋙ PresheafOfModules.evaluation R (op V)

open Classical in
/-- The value of the contracting homotopy of the Čech complex on a morphism `a : V ⟶ w.left`: it is
the pair of `a` and of a chosen lift of `V ⟶ U`, if there is one, and zero otherwise. -/
noncomputable def cechLift (S : Type u) [Ring S] {V : C} (w : Over U) (a : V ⟶ w.left) (b : V ⟶ U)
    (hb : a ≫ w.hom = b) : (ModuleCat.free S).obj (V ⟶ pullback w.hom f) :=
  if h : ∃ l : V ⟶ U', l ≫ f = b then
    ModuleCat.freeMk (pullback.lift a h.choose (hb.trans h.choose_spec.symm))
  else 0

/-- Replacing the chosen composite in a Čech lift by its defining expression leaves it unchanged. -/
theorem cechLift_eq (S : Type u) [Ring S] {V : C} (w : Over U) (a : V ⟶ w.left) (b : V ⟶ U)
    (hb : a ≫ w.hom = b) : cechLift f S w a b hb = cechLift f S w a (a ≫ w.hom) rfl := by
  subst hb
  rfl

/-- The Čech lift is natural in the object over the base. -/
theorem map_cechLift (S : Type u) [Ring S] {V : C} {w w' : Over U} (g : w ⟶ w') (a : V ⟶ w.left)
    (b : V ⟶ U) (hb : a ≫ w.hom = b) (hb' : (a ≫ g.left) ≫ w'.hom = b) :
    (ModuleCat.free S).map (↾fun c ↦ c ≫ ((cechFunctor f).map g).left) (cechLift f S w a b hb) =
      cechLift f S w' (a ≫ g.left) b hb' := by
  unfold cechLift
  by_cases h : ∃ l : V ⟶ U', l ≫ f = b
  · rw [dite_eq_left h, dite_eq_left h, ModuleCat.free_map_apply]
    congr 1
    refine (pullback.hom_ext ?_ ?_).symm
    · refine (pullback.lift_fst _ _ _).trans ?_
      change a ≫ g.left = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · refine (pullback.lift_snd _ _ _).trans ?_
      change _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  · rw [dite_eq_right h, dite_eq_right h, map_zero]

/-- The components of the contracting homotopy of the sections of the Čech complex. -/
noncomputable def cechSectionApp (R : Cᵒᵖ ⥤ RingCat.{u}) (V : C) (w : Over U) :
    (cechSections R V U).obj w ⟶ (cechFunctor f ⋙ cechSections R V U).obj w :=
  ModuleCat.freeDesc (↾fun a ↦ cechLift f (R.obj (op V)) w a (a ≫ w.hom) rfl)

/-- The Čech section sends the generator indexed by an arrow to its Čech lift. -/
theorem cechSectionApp_freeMk (R : Cᵒᵖ ⥤ RingCat.{u}) (V : C) (w : Over U) (a : V ⟶ w.left) :
    cechSectionApp f R V w (ModuleCat.freeMk a) =
      cechLift f (R.obj (op V)) w a (a ≫ w.hom) rfl :=
  ModuleCat.freeDesc_apply _ _

/-- The contracting homotopy of the sections of the Čech complex of presheaves of modules. -/
noncomputable def cechSection (R : Cᵒᵖ ⥤ RingCat.{u}) (V : C) :
    cechSections R V U ⟶ cechFunctor f ⋙ cechSections R V U where
  app w := cechSectionApp f R V w
  naturality w w' g := by
    apply ModuleCat.free_hom_ext
    intro a
    have h₁ : (cechSections R V U).map g (ModuleCat.freeMk a) = ModuleCat.freeMk (a ≫ g.left) :=
      ModuleCat.free_map_apply _ _
    have h₂ := map_cechLift f (R.obj (op V)) g a _ (by rw [Category.assoc, Over.w]) rfl
    exact (congrArg (cechSectionApp f R V w') h₁).trans ((cechSectionApp_freeMk f R V w' _).trans
      (h₂.symm.trans (congrArg ((cechFunctor f ⋙ cechSections R V U).map g)
        ((cechLift_eq f _ w a _ _).trans (cechSectionApp_freeMk f R V w a).symm))))

/-- The contracting homotopy is a section of the projection on the products with `f`. -/
theorem cechSection_comp (R : Cᵒᵖ ⥤ RingCat.{u}) (V : C) (w : Over U) :
    (cechSection f R V).app ((cechFunctor f).obj w) ≫
      (cechSections R V U).map ((cechCounit f).app ((cechFunctor f).obj w)) = 𝟙 _ := by
  apply ModuleCat.free_hom_ext
  intro a
  have h : ∃ l : V ⟶ U', l ≫ f = a ≫ ((cechFunctor f).obj w).hom :=
    ⟨a ≫ pullback.snd w.hom f, Category.assoc _ _ _⟩
  have h₁ : cechLift f (R.obj (op V)) ((cechFunctor f).obj w) a _ rfl =
      ModuleCat.freeMk (pullback.lift a h.choose h.choose_spec.symm) := dite_eq_left h
  refine (congrArg ((cechSections R V U).map ((cechCounit f).app ((cechFunctor f).obj w)))
    ((cechSectionApp_freeMk f R V _ a).trans h₁)).trans ?_
  refine (ModuleCat.free_map_apply _ _).trans ?_
  refine congrArg ModuleCat.freeMk ?_
  exact (congrArg (pullback.lift a h.choose h.choose_spec.symm ≫ ·) (cechCounit_app_left f _)).trans
    (pullback.lift_fst _ _ _)

variable (R) in
/-- The differentials of the Čech resolution. -/
noncomputable def cechD (n : ℕ) : (CechResolution.freeYoneda R).obj (cechObj f (n + 1)).left ⟶
    (CechResolution.freeYoneda R).obj (cechObj f n).left :=
  AugmentedEndofunctor.diff (cechFunctor f) (cechCounit f) (Over.mk (𝟙 U)) n
    (Over.forget U ⋙ CechResolution.freeYoneda R)

/-- Two consecutive differentials of the Čech resolution compose to zero. -/
theorem cechD_comp_cechD (n : ℕ) : cechD R f (n + 1) ≫ cechD R f n = 0 :=
  AugmentedEndofunctor.diff_comp_diff _ _ _ _ _

/-- **The Čech complex is a resolution.** The complex of the sheaves of modules represented by the
fibre powers of `f : U' ⟶ U` is exact in positive degrees. -/
theorem exact_cechD (n : ℕ) :
    (ShortComplex.mk (cechD R f (n + 1)) (cechD R f n) (cechD_comp_cechD f n)).Exact := by
  refine (AugmentedEndofunctor.exact_diff_comp_iff (cechFunctor f) (cechCounit f) (Over.mk (𝟙 U)) n
    (Over.forget U ⋙ yoneda ⋙ PresheafOfModules.free R.obj)
      (PresheafOfModules.sheafification (𝟙 R.obj))).2 (ShortComplex.Exact.map ?_ _)
  refine PresheafOfModules.exact_of_forall_evaluation _ fun V ↦ ?_
  refine (AugmentedEndofunctor.exact_diff_comp_iff (cechFunctor f) (cechCounit f) (Over.mk (𝟙 U)) n
    (Over.forget U ⋙ yoneda ⋙ PresheafOfModules.free R.obj)
      (PresheafOfModules.evaluation R.obj V)).1 ?_
  exact AugmentedEndofunctor.exact_diff _ _ _ _ _ (cechSection f R.obj V.unop) fun n ↦
    cechSection_comp f R.obj V.unop _

/-- The augmentation of the Čech complex is an epimorphism if `f` generates a covering sieve. -/
theorem epi_cechD (hf : Sieve.generate (Presieve.singleton f) ∈ J U) : Epi (cechD R f 0) := by
  refine CechResolution.epi_freeYoneda_map (((cechCounit f).app (Over.mk (𝟙 U))).left)
    (J.superset_covering ?_ hf)
  rw [Sieve.generate_le_iff]
  rintro V _ ⟨⟩
  refine ⟨_, pullback.lift f (𝟙 U') (by simp), _, ⟨⟩, ?_⟩
  exact (congrArg (pullback.lift f (𝟙 U') _ ≫ ·) (cechCounit_app_left f _)).trans
    (pullback.lift_fst _ _ _)

end Cech

end SheafOfModules
