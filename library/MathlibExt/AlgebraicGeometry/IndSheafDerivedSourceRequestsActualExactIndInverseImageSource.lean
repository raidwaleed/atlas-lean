/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.EnhancedIndQuotientModels
public import MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedCohomologySource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedLocalizationSource
public import MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
public import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualCompactTensorSource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedTensorSource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedTensorSource
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualOrdinaryIndSource
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Exactness of the actual Ind inverse image

Let `k` be a field, `X` and `Y` locally compact Hausdorff spaces with compact sheaf sources, and
`f : X ⟶ Y` a continuous map. Given the Ind property of ordinary sheaves on `X`, the Kan extension
defining the inverse image of ind-sheaves along `f`, and additivity of that inverse image, its
cochain action followed by localization inverts every quasi-isomorphism.

An arrow of ind-sheaves on `Y` is a filtered colimit of arrows of compactly supported sheaves,
and the inverse image commutes with filtered colimits. Kernels are therefore preserved, because
filtered colimits of ind-sheaves on `X` are exact and the generator functor is left exact.
Epimorphisms are preserved because an epimorphism is a filtered colimit of epimorphisms of
generators, and the embedding of ordinary sheaves on `X` into ind-sheaves preserves epimorphisms:
a map from a compactly supported sheaf `K` to a quotient of `F` lifts to `F` after an epimorphism
onto `K` from a compactly supported subsheaf of the fibre product. This subsheaf is the kernel of
the map to the product of the skyscrapers of the stalks outside a relatively compact open
neighbourhood of the support of `K`.

## Main results

* `WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests.actual_exact_ind_inverse_image_source`:
  the inverse image of ind-sheaves has the exact derived localization.

Source: D'Agnolo--Kashiwara1311.2374v2, Sections2.2,3.2--3.3 and4.4;
Kashiwara--Schapira, Ind-sheaves and Categories and Sheaves.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

section Presentations

open CategoryTheory CategoryTheory.Limits Functor Opposite

variable {C : Type*} [Category.{0} C]

-- Maps from a compact generator are the elements of the underlying presheaf over it.
private noncomputable def generatorEval (c : C) (Z : Ind C) (f : Ind.yoneda.obj c ⟶ Z) :
    ((Ind.inclusion C).obj Z).obj (op c) :=
  ((Ind.inclusion C).map f).app (op c) ((Ind.yonedaCompInclusion.inv.app c).app (op c) (𝟙 c))

private theorem generatorEval_bijective (c : C) (Z : Ind C) :
    Function.Bijective (generatorEval c Z) :=
  (Ind.inclusion.fullyFaithful.homEquiv.trans
    (((Ind.yonedaCompInclusion.app c).homFromEquiv (Z := (Ind.inclusion C).obj Z)).trans
      yonedaEquiv)).bijective

private theorem generatorEval_comp (c : C) {Z W : Ind C} (f : Ind.yoneda.obj c ⟶ Z) (g : Z ⟶ W) :
    generatorEval c W (f ≫ g) = ((Ind.inclusion C).map g).app (op c) (generatorEval c Z f) := by
  simp [generatorEval]

private theorem generatorEval_map {a b : C} (q : a ⟶ b) (Z : Ind C) (f : Ind.yoneda.obj b ⟶ Z) :
    generatorEval a Z (Ind.yoneda.map q ≫ f) =
      ((Ind.inclusion C).obj Z).map q.op (generatorEval b Z f) := by
  let i := Ind.yonedaCompInclusion (C := C)
  have h := congrArg (fun t ↦ t.app (op a) (𝟙 a)) (i.inv.naturality q)
  have h' := (i.inv.app b ≫ (Ind.inclusion C).map f).naturality_apply q.op (𝟙 b)
  rw [generatorEval_comp]
  have hq : 𝟙 a ≫ q = q ≫ 𝟙 b := (Category.id_comp q).trans (Category.comp_id q).symm
  exact (congrArg (((Ind.inclusion C).map f).app (op a))
    (h.symm.trans (congrArg ((i.inv.app b).app (op a)) hq))).trans h'

-- Epimorphisms of generators act injectively on the sections of an ind-object.
private theorem ind_map_injective (Z : Ind C) {a b : C} (q : a ⟶ b) [Epi q] :
    Function.Injective (((Ind.inclusion C).obj Z).map q.op) := by
  intro x y h
  obtain ⟨u, rfl⟩ := (generatorEval_bijective b Z).2 x
  obtain ⟨v, rfl⟩ := (generatorEval_bijective b Z).2 y
  rw [← generatorEval_map, ← generatorEval_map] at h
  rw [(cancel_epi (Ind.yoneda.map q)).1 ((generatorEval_bijective a Z).1 h)]

private instance generator_presentable (c : C) :
    IsFinitelyPresentable.{0} (Ind.yoneda.obj c : Ind C) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  let e : Ind.inclusion C ⋙ (evaluation _ _).obj (op c) ≅ coyoneda.obj (op (Ind.yoneda.obj c)) :=
    (NatIso.ofComponents (fun Z ↦ (Equiv.ofBijective _ (generatorEval_bijective c Z)).toIso)
      (fun g ↦ by ext f; exact generatorEval_comp c f g)).symm
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso e⟩

variable {E : Type*} [Category* E] {G : C ⥤ E} {F : Ind C ⥤ E} {α : G ⟶ Ind.yoneda ⋙ F}

-- Generators are finitely presentable, so a map from a generator to a filtered colimit factors
-- through a stage, uniquely after enlarging the stage.
private theorem kan_preserves (h : (LeftExtension.mk F α).IsPointwiseLeftKanExtension)
    (J : Type) [SmallCategory J] [IsFiltered J] : PreservesColimitsOfShape J F := by
  refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  choose j ψ hψ using fun g : CostructuredArrow Ind.yoneda c.pt ↦
    IsFinitelyPresentable.exists_hom_of_isColimit hc g.hom
  let leg (s : Cocone (D ⋙ F)) (g : CostructuredArrow Ind.yoneda c.pt) : G.obj g.left ⟶ s.pt :=
    α.app g.left ≫ F.map (ψ g) ≫ s.ι.app (j g)
  have hleg (s : Cocone (D ⋙ F)) (g : CostructuredArrow Ind.yoneda c.pt) {i : J}
      (φ : Ind.yoneda.obj g.left ⟶ D.obj i) (hφ : φ ≫ c.ι.app i = g.hom) :
      leg s g = α.app g.left ≫ F.map φ ≫ s.ι.app i := by
    obtain ⟨l, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc (ψ g) φ
      ((hψ g).trans hφ.symm)
    have hs {i : J} (u : i ⟶ l) : s.ι.app i = F.map (D.map u) ≫ s.ι.app l := (s.w u).symm
    simp only [leg]
    rw [hs u, hs v, ← F.map_comp_assoc, ← F.map_comp_assoc, huv]
  let d (s : Cocone (D ⋙ F)) : Cocone (CostructuredArrow.proj Ind.yoneda c.pt ⋙ G) :=
    { pt := s.pt
      ι :=
        { app := leg s
          naturality := fun g g' m ↦ by
            have hm : (Ind.yoneda.map m.left ≫ ψ g') ≫ c.ι.app (j g') = g.hom := by
              rw [Category.assoc, hψ, CostructuredArrow.w]
            have hα := α.naturality m.left
            dsimp at hα ⊢
            rw [Category.comp_id, hleg s g _ hm, F.map_comp, Category.assoc, ← reassoc_of% hα] } }
  refine ⟨{ desc := fun s ↦ (h c.pt).desc (d s), fac := fun s i ↦ ?_, uniq := fun s m hm ↦ ?_ }⟩
  · refine (h (D.obj i)).hom_ext' fun {a} φ ↦ ?_
    have hf := (h c.pt).fac (d s) (CostructuredArrow.mk (φ ≫ c.ι.app i))
    change (α.app a ≫ F.map (φ ≫ c.ι.app i)) ≫ _ = leg s (CostructuredArrow.mk _) at hf
    rw [hleg s _ φ rfl, F.map_comp, Category.assoc, Category.assoc] at hf
    exact hf
  · refine (h c.pt).hom_ext' fun {a} φ ↦ ?_
    have hf := (h c.pt).fac (d s) (CostructuredArrow.mk φ)
    change (α.app a ≫ F.map φ) ≫ _ = leg s (CostructuredArrow.mk φ) at hf
    simp only [leg] at hf
    rw [← hm, Functor.mapCocone_ι_app, ← F.map_comp_assoc, hψ, Category.assoc] at hf
    exact hf.symm

-- On a filtered diagram of generators the extension is the colimit of the prescribed values.
private noncomputable def limCompKan (h : (LeftExtension.mk F α).IsPointwiseLeftKanExtension)
    (J : Type) [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J E] :
    Ind.lim J ⋙ F ≅ (whiskeringRight J C E).obj G ⋙ colim :=
  have := kan_preserves h J
  have : IsIso α := h.isIso_hom
  isoWhiskerLeft ((whiskeringRight J C (Ind C)).obj Ind.yoneda) (preservesColimitNatIso F) ≪≫
    isoWhiskerRight ((whiskeringRight J C E).mapIso (asIso α).symm) colim

variable [Abelian C] [Abelian (Ind C)] [Abelian E] [HasFilteredColimitsOfSize.{0, 0} E]

-- Present an epimorphism by a map of filtered diagrams and replace the target diagram by the
-- image: the inclusion of the image becomes invertible in the ind-category.
omit [Abelian E] in
private theorem kan_preservesEpi (h : (LeftExtension.mk F α).IsPointwiseLeftKanExtension)
    [G.PreservesEpimorphisms] : F.PreservesEpimorphisms where
  preserves {A B} f hf := by
    obtain ⟨J, _, _, U, V, g, ⟨e⟩⟩ := Ind.exists_nonempty_arrow_mk_iso_ind_lim (f := f)
    have hg : Epi ((Ind.lim J).map g) :=
      ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff e).1 hf
    refine ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff (F.mapArrow.mapIso e)).2 ?_
    change Epi (F.map ((Ind.lim J).map g))
    have hfac : (Ind.lim J).map (factorThruImage g) ≫ (Ind.lim J).map (image.ι g) =
        (Ind.lim J).map g := by
      rw [← Functor.map_comp, image.fac]
    have hι : Epi ((Ind.lim J).map (image.ι g)) := epi_of_epi_fac hfac
    have : IsIso ((Ind.lim J).map (image.ι g)) := isIso_of_mono_of_epi _
    have he : Epi (((whiskeringRight J C E).obj G ⋙ colim).map (factorThruImage g)) := by
      have (j : J) : Epi ((((whiskeringRight J C E).obj G).map (factorThruImage g)).app j) :=
        inferInstanceAs (Epi (G.map ((factorThruImage g).app j)))
      have := NatTrans.epi_of_epi_app (((whiskeringRight J C E).obj G).map (factorThruImage g))
      exact inferInstanceAs (Epi (colim.map _))
    have : Epi (F.map ((Ind.lim J).map (factorThruImage g))) :=
      ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
        (((mapArrowFunctor _ _).mapIso (limCompKan h J)).app (Arrow.mk (factorThruImage g)))).2 he
    rw [← hfac, F.map_comp]
    infer_instance

-- Kernels are computed on filtered presentations, where filtered colimits are exact.
private theorem kan_preservesHomology [AB5OfSize.{0, 0} E]
    (h : (LeftExtension.mk F α).IsPointwiseLeftKanExtension) [F.Additive]
    [PreservesFiniteLimits G] [G.PreservesEpimorphisms] : F.PreservesHomology := by
  have := kan_preservesEpi h
  have hk {A B : Ind C} (f : A ⟶ B) : PreservesLimit (parallelPair f 0) F := by
    obtain ⟨J, _, _, U, V, g, ⟨e⟩⟩ := Ind.exists_nonempty_arrow_mk_iso_ind_lim (f := f)
    have : PreservesFiniteLimits (Ind.lim J ⋙ F) := by
      have : PreservesFiniteLimits ((whiskeringRight J C E).obj G) := by
        refine preservesFiniteLimits_of_evaluation _ fun j ↦ ?_
        exact inferInstanceAs (PreservesFiniteLimits ((evaluation J C).obj j ⋙ G))
      exact preservesFiniteLimits_of_natIso (limCompKan h J).symm
    let c := limit.isLimit (parallelPair g 0)
    have : PreservesLimit (parallelPair g 0 ⋙ Ind.lim J) F :=
      preservesLimit_of_preserves_limit_cone (isLimitOfPreserves (Ind.lim J) c)
        (isLimitOfPreserves (Ind.lim J ⋙ F) c)
    let i : parallelPair g 0 ⋙ Ind.lim J ≅ parallelPair f 0 :=
      parallelPair.ext (Arrow.leftFunc.mapIso e.symm) (Arrow.rightFunc.mapIso e.symm)
        (Arrow.w e.inv).symm (by simp)
    exact preservesLimit_of_iso_diagram F i
  exact preservesHomology_of_preservesEpis_and_kernels F

end Presentations

section Generators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive

variable {k : Type} [Field k] {X : TopCat.{0}}

private noncomputable abbrev stalkAt (x : X) : OrdinarySheaf k X ⥤ ModuleCat.{0} k :=
  TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x

-- A sheaf without sections on the open subsets of `U` has zero stalks in `U`.
private theorem stalk_isZero_of_sections (F : OrdinarySheaf k X) (U : Opens X)
    (h : ∀ V ≤ U, IsZero (F.presheaf.obj (op V))) (x : X) (hx : x ∈ U) :
    IsZero ((stalkAt x).obj F) := by
  have h0 (z : F.presheaf.stalk x) : z = 0 := by
    obtain ⟨V, hV, s, rfl⟩ := F.presheaf.exists_germ_eq z
    have hs := ModuleCat.subsingleton_of_isZero (h (V ⊓ U) inf_le_right)
    rw [← F.presheaf.germ_res_apply (homOfLE inf_le_left : V ⊓ U ⟶ V) x ⟨hV, hx⟩ s,
      Subsingleton.elim ((F.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op) s) 0, map_zero]
  have : Subsingleton ((stalkAt x).obj F) := ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

-- The kernel of the map to the product of the skyscrapers of the stalks outside an open
-- neighbourhood `U` of `K` has zero stalks there, and
-- surjects onto the stalks of `P` in `U`, where the product has no sections.
private theorem exists_compact_cut [LocallyCompactSpace X] [T2Space X] (P : OrdinarySheaf k X)
    {K : Set X} (hK : IsCompact K) :
    ∃ (H : CompactSheaf k X) (i : H.obj ⟶ P), ∀ x ∈ K, Epi ((stalkAt x).map i) := by
  classical
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  let U : Opens X := ⟨interior L, isOpen_interior⟩
  let T (x : {x : X // x ∉ U}) : OrdinarySheaf k X := skyscraperSheaf x.1 (P.presheaf.stalk x.1)
  let p : P ⟶ ∏ᶜ T := Pi.lift fun x ↦ (stalkSkyscraperSheafAdjunction x.1).unit.app P
  have hout (x : X) (hx : x ∉ U) : IsZero ((stalkAt x).obj (kernel p)) := by
    let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} k) x
    have hp : kernel.ι p ≫ adj.unit.app P = 0 := by
      rw [← Pi.lift_comp_π (fun y : {y : X // y ∉ U} ↦
        (stalkSkyscraperSheafAdjunction y.1).unit.app P) ⟨x, hx⟩]
      exact kernel.condition_assoc p _ |>.trans zero_comp
    have h : (stalkAt x).map (kernel.ι p) = 0 := by
      rw [← Category.comp_id ((stalkAt x).map (kernel.ι p)),
        ← adj.left_triangle_components P, ← Functor.map_comp_assoc, hp, Functor.map_zero,
        zero_comp]
    exact IsZero.of_mono_eq_zero _ h
  have hin (x : X) (hx : x ∈ U) : IsZero ((stalkAt x).obj (∏ᶜ T)) := by
    refine stalk_isZero_of_sections _ U (fun V hV ↦ ?_) x hx
    let Γ : OrdinarySheaf k X ⥤ ModuleCat.{0} k :=
      sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)
    refine (isLimitOfPreserves Γ (limit.isLimit (Discrete.functor T))).isZero_pt ?_
    refine Functor.isZero _ fun y ↦ ?_
    exact (isZero_zero _).of_iso ((isTerminalSkyscraperSheafObjObjOfNotMem
      (fun h ↦ y.as.2 (hV h))).uniqueUpToIso (isZero_zero _).isTerminal)
  have hc : IsCompactSupported k X (kernel p) := by
    refine (isCompactSupported_iff k X _).2 (hL.of_isClosed_subset isClosed_closure ?_)
    exact (ordinarySupport_subset_iff k X _ hL.isClosed).2
      fun x hx ↦ hout x fun h ↦ hx (interior_subset h)
  refine ⟨⟨kernel p, hc⟩, kernel.ι p, fun x hx ↦ ?_⟩
  exact ((ShortComplex.exact_kernel p).map (stalkAt x)).epi_f
    ((hin x (hKL hx)).eq_of_tgt _ _)

-- Cut the fibre product down to a neighbourhood of the support of `K`.
private theorem exists_compact_cover [LocallyCompactSpace X] [T2Space X]
    {F G : OrdinarySheaf k X} (p : F ⟶ G) [Epi p] (K : CompactSheaf k X) (s : K.obj ⟶ G) :
    ∃ (H : CompactSheaf k X) (q : H ⟶ K) (t : H.obj ⟶ F), Epi q ∧ q.hom ≫ s = t ≫ p := by
  obtain ⟨H, i, hi⟩ := exists_compact_cut (pullback s p) ((isCompactSupported_iff k X _).1 K.2)
  let r : H.obj ⟶ K.obj := i ≫ pullback.fst s p
  have hr : Epi r := by
    rw [← TopCat.Sheaf.isLocallySurjective_iff_epi,
      TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
    intro x
    apply (ModuleCat.epi_iff_surjective _).1
    by_cases hx : x ∈ ordinarySupport k X K.obj
    · have := hi x hx
      change Epi ((stalkAt x).map (i ≫ pullback.fst s p))
      rw [Functor.map_comp]
      infer_instance
    · have h0 := (ordinarySupport_subset_iff k X K.obj isClosed_closure).1 Set.Subset.rfl x hx
      exact ⟨fun _ _ _ ↦ h0.eq_of_src _ _⟩
  refine ⟨H, ObjectProperty.homMk r, i ≫ pullback.snd s p, ?_, ?_⟩
  · have : Epi ((IsCompactSupported k X).ι.map (ObjectProperty.homMk r : H ⟶ K)) := hr
    exact (IsCompactSupported k X).ι.epi_of_epi_map this
  · change (i ≫ pullback.fst s p) ≫ s = _
    rw [Category.assoc, Category.assoc, pullback.condition]

-- Two maps out of the ind-realization of `G` that agree on `F` agree on every compact section,
-- since such a section lifts to `F` after an epimorphism of compactly supported sheaves.
private theorem ordinaryToInd_epi [LocallyCompactSpace X] [T2Space X] (S : OrdinaryIndSource k X)
    {F G : OrdinarySheaf k X} (p : F ⟶ G) [Epi p] : Epi ((ordinaryToInd k X S).map p) := by
  refine ⟨fun {Z} u v h ↦ ?_⟩
  let J := Ind.inclusion (CompactSheaf k X)
  let e := ordinaryToIndCompInclusion k X S
  apply J.map_injective
  ext ⟨K⟩ x
  obtain ⟨H, q, t, hq, ht⟩ := exists_compact_cover p K ((e.hom.app G).app (op K) x)
  apply ind_map_injective Z q
  let y := (e.inv.app F).app (op H) t
  have hy : (J.map ((ordinaryToInd k X S).map p)).app (op H) y =
      (J.obj ((ordinaryToInd k X S).obj G)).map q.op x := by
    have h1 := congrArg (fun a ↦ a.app (op H) t) (e.inv.naturality p)
    have h2 := (e.inv.app G).naturality_apply q.op ((e.hom.app G).app (op K) x)
    have h3 := congrArg (fun a ↦ a.app (op K) x) (e.hom_inv_id_app G)
    refine h1.symm.trans (.trans (congrArg ((e.inv.app G).app (op H)) ht.symm) (h2.trans ?_))
    exact congrArg ((J.obj ((ordinaryToInd k X S).obj G)).map q.op) h3
  have hw (w : (ordinaryToInd k X S).obj G ⟶ Z) :
      (J.obj Z).map q.op ((J.map w).app (op K) x) =
        (J.map ((ordinaryToInd k X S).map p ≫ w)).app (op H) y := by
    rw [← NatTrans.naturality_apply, ← hy, J.map_comp]
    rfl
  exact (hw u).trans ((congrArg (fun w ↦ (J.map w).app (op H) y) h).trans (hw v).symm)

end Generators

section InverseImage

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
open MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive

variable (k : Type) [Field k] {X Y : TopCat.{0}}

private theorem compactAsOrdinary_exact [CompactSheafSource k Y] :
    PreservesFiniteLimits (compactAsOrdinary k Y) ∧
      PreservesFiniteColimits (compactAsOrdinary k Y) := by
  have hsub : (IsCompactSupported k Y).IsClosedUnderSubobjects :=
    ⟨fun f _ hG ↦ IsCompact.of_isClosed_subset hG isClosed_closure
      (closure_mono fun x hx h0 ↦ hx (IsZero.of_mono ((stalkAt x).map f) h0))⟩
  have hquot : (IsCompactSupported k Y).IsClosedUnderQuotients :=
    ⟨fun f _ hF ↦ IsCompact.of_isClosed_subset hF isClosed_closure
      (closure_mono fun x hx h0 ↦ hx (IsZero.of_epi ((stalkAt x).map f) h0))⟩
  have := compactAsOrdinary_additive k Y
  have hker {A B : CompactSheaf k Y} (f : A ⟶ B) :
      PreservesLimit (parallelPair f 0) (compactAsOrdinary k Y) :=
    (IsCompactSupported k Y).preservesKernels_ι f
  have hcok {A B : CompactSheaf k Y} (f : A ⟶ B) :
      PreservesColimit (parallelPair f 0) (compactAsOrdinary k Y) :=
    (IsCompactSupported k Y).preservesCokernels_ι f
  exact ⟨(compactAsOrdinary k Y).preservesFiniteLimits_of_preservesKernels,
    (compactAsOrdinary k Y).preservesFiniteColimits_of_preservesCokernels⟩

private theorem inverseImageGenerators_exact [LocallyCompactSpace X] [T2Space X]
    [CompactSheafSource k Y] (f : X ⟶ Y) (S : OrdinaryIndSource k X) :
    PreservesFiniteLimits (inverseImageGenerators k f S) ∧
      (inverseImageGenerators k f S).PreservesEpimorphisms := by
  obtain ⟨hl, hr⟩ := compactAsOrdinary_exact k (Y := Y)
  have hp : PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} k) f) :=
    Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _
  have : PreservesFiniteLimits (ordinaryToInd k X S ⋙ Ind.inclusion (CompactSheaf k X)) :=
    preservesFiniteLimits_of_natIso (ordinaryToIndCompInclusion k X S).symm
  have : PreservesFiniteLimits (ordinaryToInd k X S) :=
    preservesFiniteLimits_of_reflects_of_preserves _ (Ind.inclusion (CompactSheaf k X))
  have : (ordinaryToInd k X S).PreservesEpimorphisms := ⟨fun p _ ↦ ordinaryToInd_epi S p⟩
  unfold inverseImageGenerators
  exact ⟨inferInstance, inferInstance⟩

end InverseImage

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
open MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive (indPointwise)

attribute [local instance] sourceAbelianPreadditive

attribute [local instance] HasDerivedCategory.standard

public section

/-- The actual Ind inverse image has the exact native derived localization. -/
theorem actual_exact_ind_inverse_image_source (k : Type) [Field k] (X Y : TopCat.{0})
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    [CompactSheafSource k X] [CompactSheafSource k Y]
    (f : X ⟶ Y) (S : OrdinaryIndSource k X) (D : IndInverseImageSource k f S)
    [(indInverseImage k f S D).Additive] : ExactIndInverseImageSource k f S D := by
  refine ⟨fun K L g hg ↦ ?_⟩
  obtain ⟨hl, he⟩ := inverseImageGenerators_exact k f S
  have := indPointwise (inverseImageGenerators k f S)
  have := indInverseImage_isLeftKanExtension k f S D
  have := kan_preservesHomology (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    (indInverseImage k f S D) (inverseImageGeneratorUnit k f S D))
  have : QuasiIso g := hg
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso (IndSheaf k X) _).2
  exact HomologicalComplex.quasiIso_map_of_preservesHomology g (indInverseImage k f S D)

end

end WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests
