/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGEnvelopingSlice.Extension
import MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence
import MathlibExt.CategoryTheory.DGPerfectExtension.RetractTransport

/-!
# Comparing derived extensions of scalars slice by slice

Let `C` be a cofibrant DG category and `g : D ⟶ D'` a DG functor.
`exists_quasiIso_of_slicewise_extension` compares two modules over `C^op ⊗ D'`: the target of a
universal arrow on homotopy categories out of a cofibrant module over `C^op ⊗ D`, and a module whose
slices are the extensions of scalars along `g` of the slices of a quasi-isomorphic module. The
statement is derived here.

The `Internal` namespace holds the restriction functor on homotopy categories of right DG modules
and the calculus of classes of closed maps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGModuleConeShiftModels (moduleCycle)
open MathlibExt.CategoryTheory.DGModuleAcyclicHom (moduleCycle_comp)
open MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGEnvelopingSlice

open Internal

namespace Internal

/-! ### Universal arrows -/

section Universal

universe v₁ v₂ u₁ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟] {G : 𝒟 ⥤ 𝒞}
  {X X' : 𝒞} {Y Y' : 𝒟}

-- An arrow `u : X ⟶ G Y` is universal if and only if every arrow `X ⟶ G Z` factors uniquely
-- through it.
theorem nonempty_isUniversal_iff {u : X ⟶ G.obj Y} :
    Nonempty (StructuredArrow.mk u).IsUniversal ↔
      ∀ Z, Function.Bijective fun s : Y ⟶ Z => u ≫ G.map s := by
  refine ⟨fun ⟨h⟩ Z => ⟨fun s s' e => h.hom_ext e,
    fun t => ⟨h.desc (.mk t), h.fac (.mk t)⟩⟩, fun h => ?_⟩
  choose d hd using fun T : StructuredArrow X G => (h T.right).2 T.hom
  exact ⟨Limits.IsInitial.ofUniqueHom (fun T => StructuredArrow.homMk (d T) (hd T)) fun T m =>
    StructuredArrow.hom_ext _ _ ((h T.right).1 ((StructuredArrow.w m).trans (hd T).symm))⟩

private theorem isIso_of_isUniversal {u : X ⟶ G.obj Y} {u' : X ⟶ G.obj Y'}
    (hu : Nonempty (StructuredArrow.mk u).IsUniversal)
    (hu' : Nonempty (StructuredArrow.mk u').IsUniversal) (s : Y ⟶ Y') (h : u ≫ G.map s = u') :
    IsIso s := by
  have := Limits.isIso_of_isInitial hu.some hu'.some (StructuredArrow.homMk s h)
  exact inferInstanceAs (IsIso ((StructuredArrow.proj X G).map
    (StructuredArrow.homMk s h : StructuredArrow.mk u ⟶ StructuredArrow.mk u')))

-- The composite of a universal arrow with the image of an isomorphism is universal.
theorem isUniversal_comp_iso {u : X ⟶ G.obj Y} (hu : Nonempty (StructuredArrow.mk u).IsUniversal)
    (i : Y ⟶ Y') [IsIso i] : Nonempty (StructuredArrow.mk (u ≫ G.map i)).IsUniversal :=
  ⟨hu.some.ofIso (StructuredArrow.isoMk (asIso i) rfl)⟩

private theorem isUniversal_iso_comp {u : X ⟶ G.obj Y}
    (hu : Nonempty (StructuredArrow.mk u).IsUniversal) (w : X' ⟶ X) [IsIso w] :
    Nonempty (StructuredArrow.mk (w ≫ u)).IsUniversal := by
  rw [nonempty_isUniversal_iff] at hu ⊢
  intro T
  have e : (fun a : Y ⟶ T => (w ≫ u) ≫ G.map a) =
      (fun b : X ⟶ G.obj T => w ≫ b) ∘ fun a => u ≫ G.map a := by
    funext a
    simp
  rw [e]
  exact ((asIso w).homFromEquiv.symm.bijective).comp (hu T)

end Universal

/-! ### Homotopy categories of right DG modules -/

universe u

variable {k : Type u} [CommRing k] {A B : DGCat k}

-- Restriction along a DG functor on homotopy categories of right DG modules.
@[nolint docBlame]
abbrev homotopyRestriction (f : A ⟶ B) : DGHomotopyCategory k (RightModule k B) ⥤
    DGHomotopyCategory k (RightModule k A) :=
  (enriched_dg_module_restriction k A B f).functor.mapDGHomotopyCategory

-- The homotopy class of a closed homogeneous map of degree zero.
@[nolint docBlame]
abbrev closedClass {M N : RightModule k A} (a : DGHom k 0 M N) (ha : dgDifferential k 0 a = 0) :
    DGHomotopyCategory.of k M ⟶ DGHomotopyCategory.of k N :=
  DGHomotopyCategory.homOf k a ((mem_dgCycles k).2 ha)

-- Composites of closed maps of degree zero are closed: a corollary of `dgCompZero_mem_dgCycles`.
theorem dgComp_closed {M N P : RightModule k A} {a : DGHom k 0 M N} (ha : dgDifferential k 0 a = 0)
    {b : DGHom k 0 N P} (hb : dgDifferential k 0 b = 0) :
    dgDifferential k 0 (dgComp k a b (add_zero 0)) = 0 := by
  simpa only [dgCompZero_def, mem_dgCycles] using
    dgCompZero_mem_dgCycles k ((mem_dgCycles k).2 ha) ((mem_dgCycles k).2 hb)

private theorem closedClass_comp {M N P : RightModule k A} (a : DGHom k 0 M N)
    (ha : dgDifferential k 0 a = 0) (b : DGHom k 0 N P) (hb : dgDifferential k 0 b = 0) :
    closedClass a ha ≫ closedClass b hb =
      closedClass (dgComp k a b (add_zero 0)) (dgComp_closed ha hb) :=
  DGHomotopyCategory.homOf_comp_eq_homOf_of_dgComp_eq k _ _ _ rfl

private theorem homotopyRestriction_closedClass (f : A ⟶ B) {M N : RightModule k B}
    (a : DGHom k 0 M N) (ha : dgDifferential k 0 a = 0) :
    (homotopyRestriction f).map (closedClass a ha) =
      closedClass (restrictHom f a) (restrictHom_closed f ha) :=
  EnrichedFunctor.mapDGHomotopyCategory_map_homOf _ a _

-- Composition of a class with the restriction of a class.
theorem closedClass_comp_homotopyRestriction (f : A ⟶ B) {M : RightModule k A}
    {N P : RightModule k B} (c : DGHom k 0 M (restrictModule f N)) (hc : dgDifferential k 0 c = 0)
    (a : DGHom k 0 N P) (ha : dgDifferential k 0 a = 0) :
    closedClass c hc ≫ (homotopyRestriction f).map (closedClass a ha) =
      closedClass (dgComp k c (restrictHom f a) (add_zero 0))
        (dgComp_closed hc (restrictHom_closed f ha)) :=
  (congrArg (closedClass c hc ≫ ·) (homotopyRestriction_closedClass f a ha)).trans
    (closedClass_comp c hc _ _)

-- Every arrow of the homotopy category is the class of a closed map.
theorem exists_closedClass {M N : RightModule k A}
    (s : DGHomotopyCategory.of k M ⟶ DGHomotopyCategory.of k N) :
    ∃ (a : DGHom k 0 M N) (ha : dgDifferential k 0 a = 0), closedClass a ha = s := by
  obtain ⟨a, ha, e⟩ := DGHomotopyCategory.exists_homOf_eq k s
  exact ⟨a, (mem_dgCycles k).1 ha, e⟩

-- Two closed maps have the same class if and only if their difference is a boundary.
theorem closedClass_eq_iff {M N : RightModule k A} {a b : DGHom k 0 M N}
    (ha : dgDifferential k 0 a = 0) (hb : dgDifferential k 0 b = 0) :
    closedClass a ha = closedClass b hb ↔
      ∃ h : DGHom k (-1) M N, dgDifferential k (-1) h = a - b := by
  rw [closedClass, closedClass, DGHomotopyCategory.homOf_eq_iff]
  exact mem_dgBoundaries k

private theorem dgComp_restrictHom_d {f : A ⟶ B} {M : RightModule k A} {L N : RightModule k B}
    {u : DGHom k 0 M (restrictModule f L)} (hd : dgDifferential k 0 u = 0) {n : ℤ}
    (a : DGHom k n L N) :
    dgComp k u (restrictHom f (dgDifferential k n a)) (zero_add (n + 1)) =
      dgDifferential k n (dgComp k u (restrictHom f a) (zero_add n)) := by
  rw [restrictHom_d, dgDifferential_dgComp, hd, zero_dgComp, zero_add, Int.negOnePow_zero, one_smul]

private theorem closed_of_isExtension {f : A ⟶ B} {M : RightModule k A} {L N : RightModule k B}
    {u : DGHom k 0 M (restrictModule f L)} (hu : IsExtension f u)
    (hd : dgDifferential k 0 u = 0) {n : ℤ} (a : DGHom k n L N)
    (h : dgDifferential k n (dgComp k u (restrictHom f a) (zero_add n)) = 0) :
    dgDifferential k n a = 0 := by
  apply (hu N (n + 1)).1
  dsimp only
  rw [dgComp_restrictHom_d hd, h, restrictHom_zero, dgComp_zero]

-- The class of a closed extension of scalars is a universal arrow on homotopy categories.
theorem isUniversal_of_isExtension {f : A ⟶ B} {M : RightModule k A} {L : RightModule k B}
    {u : DGHom k 0 M (restrictModule f L)} (hu : IsExtension f u)
    (hd : dgDifferential k 0 u = 0) :
    Nonempty (StructuredArrow.mk (T := homotopyRestriction f) (Y := DGHomotopyCategory.of k L)
      (closedClass u hd)).IsUniversal := by
  rw [nonempty_isUniversal_iff]
  rintro ⟨N⟩
  constructor
  · intro s s' h
    obtain ⟨a, ha, rfl⟩ := exists_closedClass s
    obtain ⟨b, hb, rfl⟩ := exists_closedClass s'
    obtain ⟨t, ht⟩ := (closedClass_eq_iff _ _).1
      ((closedClass_comp_homotopyRestriction f u hd a ha).symm.trans
        (h.trans (closedClass_comp_homotopyRestriction f u hd b hb)))
    obtain ⟨t', ht'⟩ := (hu N (-1)).2 t
    refine (closedClass_eq_iff ha hb).2 ⟨t', (hu N 0).1 ?_⟩
    dsimp only at ht' ⊢
    refine (dgComp_restrictHom_d hd t').trans ?_
    rw [ht', restrictHom_sub, sub_eq_add_neg, dgComp_add, dgComp_neg, ← sub_eq_add_neg]
    exact ht
  · intro s
    obtain ⟨a, ha, rfl⟩ := exists_closedClass (N := restrictModule f N) s
    obtain ⟨b, hb⟩ := (hu N 0).2 a
    have hb' : dgDifferential k 0 b = 0 :=
      closed_of_isExtension hu hd b (by dsimp only at hb; rw [hb, ha])
    refine ⟨closedClass b hb', (closedClass_comp_homotopyRestriction f u hd b hb').trans ?_⟩
    dsimp only at hb
    congr 1

-- A morphism whose homotopy class is an isomorphism is a quasi-isomorphism at every object.
private theorem quasiIso_moduleComponent_of_isIso {M N : RightModule k A} (f : M ⟶ N)
    (h : IsIso (closedClass (moduleCycle f)
      (DGModuleHomogeneousMaps.dgDifferential_moduleCycle f))) (x : Aᵒᵖ) :
    QuasiIso (moduleComponent f x) := by
  obtain ⟨b, hb, e⟩ := exists_closedClass (inv (closedClass (moduleCycle f)
    (DGModuleHomogeneousMaps.dgDifferential_moduleCycle f)))
  obtain ⟨g, rfl⟩ := exists_moduleCycle_eq b hb
  have key {L L' : RightModule k A} (a : L ⟶ L') (a' : L' ⟶ L)
      (h : closedClass (moduleCycle a) (DGModuleHomogeneousMaps.dgDifferential_moduleCycle a) ≫
        closedClass (moduleCycle a') (DGModuleHomogeneousMaps.dgDifferential_moduleCycle a') = 𝟙 _)
      (n : ℤ) : IsIso (HomologicalComplex.homologyMap (moduleComponent a x) n ≫
        HomologicalComplex.homologyMap (moduleComponent a' x) n) := by
    rw [closedClass_comp] at h
    obtain ⟨t, ht⟩ := (closedClass_eq_iff _ (dgDifferential_dgId k L)).1
      (h.trans (DGHomotopyCategory.homOf_dgId k L).symm)
    rw [← moduleCycle_comp] at ht
    have := DGPerfectExtension.weak_of_boundary (a ≫ a') t ht x
    rw [← HomologicalComplex.homologyMap_comp, ← moduleComponent_comp]
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 (this.quasiIsoAt n)
  refine (quasiIso_iff _).2 fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2 ?_
  have h₁ := key f g (by rw [e, IsIso.hom_inv_id]) n
  have h₂ := key g f (by rw [e, IsIso.inv_hom_id]) n
  have := mono_of_mono (HomologicalComplex.homologyMap (moduleComponent f x) n)
    (HomologicalComplex.homologyMap (moduleComponent g x) n)
  have := epi_of_epi (HomologicalComplex.homologyMap (moduleComponent g x) n)
    (HomologicalComplex.homologyMap (moduleComponent f x) n)
  exact isIso_of_mono_of_epi _

end Internal

universe u

variable {k : Type u} [CommRing k] {C D D' : DGCat k}

/-- **Comparison of derived extensions of scalars slice by slice.** Let `C` be a cofibrant DG
category and let `g : D ⟶ D'` be a DG functor. Let `P` be a cofibrant right DG module over
`C^op ⊗ D`, and let `V` be a right DG module over `C^op ⊗ D` with cofibrant slices and
`u : P ⟶ V` a quasi-isomorphism. Let `v : V ⟶ (1 ⊗ g)^* V'` be a closed homogeneous map of degree
zero whose slices are extensions of scalars along `g`, and let `c : P ⟶ (1 ⊗ g)^* P'` be a closed
homogeneous map of degree zero whose homotopy class is a universal arrow to the restriction functor
along `1 ⊗ g` on homotopy categories. Then there is a quasi-isomorphism `P' ⟶ V'`. -/
theorem exists_quasiIso_of_slicewise_extension (hC : IsCofibrant C) (g : D ⟶ D')
    {P V : RightModule k (enveloping C D)} (hP : IsCofibrantModule P) (u : P ⟶ V)
    (hu : ∀ X, QuasiIso (moduleComponent u X)) (hV : ∀ x, IsCofibrantModule (slice V x))
    {V' : RightModule k (enveloping C D')} (v : DGHom k 0 V (restrictModule (mapRight g C) V'))
    (hv : dgDifferential k 0 v = 0) (hv' : ∀ x, IsExtension g (sliceHom g x v))
    {P' : RightModule k (enveloping C D')} (c : DGHom k 0 P (restrictModule (mapRight g C) P'))
    (hc : dgDifferential k 0 c = 0)
    (hc' : Nonempty (StructuredArrow.mk (T := homotopyRestriction (mapRight g C))
      (Y := DGHomotopyCategory.of k P') (closedClass c hc)).IsUniversal) :
    ∃ θ : P' ⟶ V', ∀ X, QuasiIso (moduleComponent θ X) := by
  have hPs := isCofibrantModule_slice hC hP
  obtain ⟨E, e, he, heE, hes⟩ := exists_slicewise_extension g P hPs
  -- The two universal arrows out of `P` are compared by an isomorphism up to homotopy.
  obtain ⟨s, hs⟩ :=
    (nonempty_isUniversal_iff.1 hc' (DGHomotopyCategory.of k E)).2 (closedClass e he)
  have hsi : IsIso s := isIso_of_isUniversal hc' (isUniversal_of_isExtension heE he) s hs
  obtain ⟨a, ha, rfl⟩ := exists_closedClass s
  -- The strict extension property gives a map from `E` to `V'`.
  have hu₀ := DGModuleHomogeneousMaps.dgDifferential_moduleCycle u
  obtain ⟨b, hb⟩ := (heE V' 0).2 (dgComp k (moduleCycle u) v (add_zero 0))
  dsimp only at hb
  have hb' : dgDifferential k 0 b = 0 :=
    closed_of_isExtension heE he b ((congrArg _ hb).trans (dgComp_closed hu₀ hv))
  obtain ⟨θ, hθ⟩ := exists_moduleCycle_eq (dgComp k a b (add_zero 0)) (dgComp_closed ha hb')
  refine ⟨θ, ?_⟩
  rintro ⟨⟨⟨x⟩, y⟩⟩
  -- On the slice at `x` both maps are isomorphisms up to homotopy.
  let i := inclRight C D x
  let i' := inclRight C D' x
  have ha' := restrictHom_closed i' ha
  have hb'' := restrictHom_closed i' hb'
  have hu' := restrictHom_closed i hu₀
  have hes' := sliceHom_closed g x he
  have hvs' := sliceHom_closed g x hv
  have iso₁ : IsIso (closedClass (restrictHom i' a) ha') := by
    rw [← homotopyRestriction_closedClass i' a ha]
    infer_instance
  have iso₂ : IsIso (closedClass (restrictHom i (moduleCycle u)) hu') := by
    have h := isIso_homOf_homEquivDGCycles (hPs x) (hV x) (restrictMap i u) (fun y => by
      rw [moduleComponent_restrictMap]
      exact hu _)
    have e₁ : (DGFunctor.homEquivDGCycles k (slice P x) (slice V x) (restrictMap i u)).1 =
      restrictHom i (moduleCycle u) := moduleCycle_restrictMap i u
    simpa only [e₁] using h
  have iso₃ : IsIso (closedClass (restrictHom i' b) hb'') := by
    refine isIso_of_isUniversal (isUniversal_of_isExtension (hes x) hes')
      (isUniversal_iso_comp (isUniversal_of_isExtension (hv' x) hvs')
        (closedClass (restrictHom i (moduleCycle u)) hu')) _ ?_
    have h := congrArg (sliceHom g x) hb
    rw [sliceHom_comp, sliceHom_comp_left] at h
    refine (closedClass_comp_homotopyRestriction g _ hes' _ hb'').trans
      (Eq.trans ?_ (closedClass_comp _ hu' _ hvs').symm)
    congr 1
  have h := quasiIso_moduleComponent_of_isIso (restrictMap i' θ) (by
    have e₁ : moduleCycle (restrictMap i' θ) =
        dgComp k (restrictHom i' a) (restrictHom i' b) (add_zero 0) := by
      rw [moduleCycle_restrictMap, hθ, restrictHom_comp]
    have e₂ : closedClass (moduleCycle (restrictMap i' θ))
        (DGModuleHomogeneousMaps.dgDifferential_moduleCycle _) =
          closedClass (restrictHom i' a) ha' ≫ closedClass (restrictHom i' b) hb'' := by
      rw [closedClass_comp]
      congr 1
    rw [e₂]
    infer_instance) (op y)
  rw [moduleComponent_restrictMap] at h
  exact h

end MathlibExt.CategoryTheory.DGEnvelopingSlice
