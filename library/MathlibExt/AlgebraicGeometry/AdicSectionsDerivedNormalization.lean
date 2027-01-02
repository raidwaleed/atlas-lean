/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
import MathlibExt.Algebra.Category.ModuleCat.Sheaf.ToSheafColimits
import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Derived global sections of a derived direct image of continuous coefficient modules

For a morphism of schemes `p : X ⟶ Y` and a topological commutative ring `E` with enough injectives
(`ModuleInjectives`), this module constructs `SectionsDerivedNormalization E p`: on bounded-below
complexes of modules over the continuous coefficient ring `E_X`, the right derived functor of
direct image along `p` followed by global sections on `Y` is derived direct image followed by
derived global sections, compatibly with the units of the derived functors.

Inverse image along `p` is not assumed to exist or to be exact. The comparison of underived global
sections, `SectionsPushforwardNormalization`, is an argument that the construction does not use.
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry
open ContinuousAdicRingModules AdicRingedSiteOperations AdicDerivedCompactSupports
open ProEtaleCohomologyFunctoriality (baseChange)
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe v u v' u'

section Cotorsion

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

/-- Multiplication by every nonzero integer is a monomorphism. -/
private def IsTorsionFree (P : A) : Prop := ∀ n : ℤ, n ≠ 0 → Mono (n • 𝟙 P)

/-- Morphisms to `M` extend along monomorphisms with torsion-free cokernel. -/
private def IsCotorsion : ObjectProperty A := fun M ↦
  ∀ S : ShortComplex A, S.ShortExact → IsTorsionFree S.X₃ →
    ∀ f : S.X₁ ⟶ M, ∃ g : S.X₂ ⟶ M, S.f ≫ g = f

private theorem IsTorsionFree.of_mono {P Q : A} (h : IsTorsionFree Q) (i : P ⟶ Q) [Mono i] :
    IsTorsionFree P := fun n hn ↦ by
  have := h n hn
  exact mono_of_mono_fac (show (n • 𝟙 P) ≫ i = i ≫ (n • 𝟙 Q) by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id])

private theorem IsTorsionFree.map {P : A} (h : IsTorsionFree P) (F : A ⥤ B) [F.Additive]
    [F.PreservesMonomorphisms] : IsTorsionFree (F.obj P) := fun n hn ↦ by
  have := h n hn
  rw [← F.map_id, ← F.map_zsmul]
  infer_instance

private theorem IsCotorsion.exists_lift {S : ShortComplex A} (hS : S.ShortExact)
    (h : IsCotorsion S.X₁) {P : A} (hP : IsTorsionFree P) (f : P ⟶ S.X₃) :
    ∃ g : P ⟶ S.X₂, g ≫ S.g = f := by
  have := hS.epi_g
  obtain ⟨r, hr⟩ := h _ (hS.pull f) hP (𝟙 _)
  let σ := ShortComplex.Splitting.ofExactOfRetraction _ (hS.pull f).exact r hr inferInstance
  refine ⟨σ.s ≫ pullback.snd f S.g, ?_⟩
  rw [Category.assoc, ← pullback.condition]
  exact σ.s_g_assoc f

private theorem IsCotorsion.of_shortExact {S : ShortComplex A} (hS : S.ShortExact)
    (hA : ∀ M : A, ∃ (Q : A) (q : Q ⟶ M), Epi q ∧ IsTorsionFree Q)
    (h₁ : IsCotorsion S.X₁) (h₂ : IsCotorsion S.X₂) : IsCotorsion S.X₃ := by
  intro T hT hT₃ φ
  have := hT.mono_f
  have := hT.epi_g
  obtain ⟨Q, q, _, hQ⟩ := hA T.X₂
  -- The preimage of `T.X₁` in a torsion-free cover of `T.X₂`.
  let U : ShortComplex A := .mk (pullback.snd T.f q) (q ≫ T.g) (by
    rw [← pullback.condition_assoc, T.zero, comp_zero])
  have hU : U.ShortExact :=
    { exact := by
        have : Mono U.f := inferInstanceAs (Mono (pullback.snd T.f q))
        exact ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun k hk ↦
          ⟨pullback.lift (hT.exact.lift (k ≫ q) ((Category.assoc _ _ _).trans hk)) k (by simp),
            pullback.lift_snd _ _ _⟩)
      mono_f := inferInstanceAs (Mono (pullback.snd T.f q))
      epi_g := inferInstanceAs (Epi (q ≫ T.g)) }
  obtain ⟨ψ, hψ⟩ := h₁.exists_lift hS (hQ.of_mono (pullback.snd T.f q)) (pullback.fst T.f q ≫ φ)
  obtain ⟨χ, hχ⟩ := h₂ U hU hT₃ ψ
  have hker : kernel.ι q ≫ χ ≫ S.g = 0 := by
    have e : pullback.lift 0 (kernel.ι q) (by simp) ≫ pullback.snd T.f q = kernel.ι q :=
      pullback.lift_snd _ _ _
    rw [← e, Category.assoc, reassoc_of% hχ, hψ, pullback.lift_fst_assoc, zero_comp]
  refine ⟨Abelian.epiDesc q (χ ≫ S.g) hker, ?_⟩
  rw [← cancel_epi (pullback.fst T.f q), pullback.condition_assoc, Abelian.comp_epiDesc,
    reassoc_of% hχ, hψ]

private theorem IsCotorsion.of_adjunction {L : A ⥤ B} {G : B ⥤ A} (adj : L ⊣ G) [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] {M : B} (h : IsCotorsion M) :
    IsCotorsion (G.obj M) := by
  intro S hS hS₃ f
  obtain ⟨g, hg⟩ := h (S.map L) (hS.map_of_exact L) (hS₃.map L) ((adj.homEquiv _ _).symm f)
  refine ⟨adj.homEquiv _ _ g, ?_⟩
  rw [← adj.homEquiv_naturality_left]
  exact (congrArg _ hg).trans (Equiv.apply_symm_apply _ _)

/-- In an abelian category, `M` is cotorsion if `𝟙 M = p₁ ≫ i₁ + p₂ ≫ i₂` for maps `p₁`, `i₁` and
`p₂`, `i₂` to and from cotorsion objects `M₁` and `M₂`. -/
private theorem IsCotorsion.of_add {M M₁ M₂ : A} (h₁ : IsCotorsion M₁) (h₂ : IsCotorsion M₂)
    (p₁ : M ⟶ M₁) (i₁ : M₁ ⟶ M) (p₂ : M ⟶ M₂) (i₂ : M₂ ⟶ M) (h : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 M) :
    IsCotorsion M := fun S hS hS₃ f ↦ by
  obtain ⟨g₁, hg₁⟩ := h₁ S hS hS₃ (f ≫ p₁)
  obtain ⟨g₂, hg₂⟩ := h₂ S hS hS₃ (f ≫ p₂)
  exact ⟨g₁ ≫ i₁ + g₂ ≫ i₂, by
    rw [Preadditive.comp_add, reassoc_of% hg₁, reassoc_of% hg₂, ← Preadditive.comp_add, h,
      Category.comp_id]⟩

/-- In an abelian category, an object isomorphic to a cotorsion object is cotorsion. -/
private instance isCotorsion_isClosedUnderIsomorphisms :
    (IsCotorsion (A := A)).IsClosedUnderIsomorphisms where
  of_iso e h := h.of_add h e.inv e.hom 0 0 (by simp)

end Cotorsion

section Adapted

open MathlibExt.RightDerivedKInjective (IsAdapted)

/-- Let `F` be an additive functor between abelian categories that preserves finite limits, and let
the source have enough injectives. The unit of the right derived functor of `F` is an isomorphism on
a bounded-below complex whose terms lie in a class that is adapted to `F`, is closed under
isomorphisms and contains the injectives. -/
private theorem isIso_unit_of_adapted {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'}
    [Category.{v'} B] [Abelian B] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [EnoughInjectives A] {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms] (hP : IsAdapted F P)
    (hinj : ∀ I : A, Injective I → P I) (K : CochainComplex.Plus A) (hK : ∀ n, P (K.obj.X n)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, _⟩ := K.property
  obtain ⟨L, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have : QuasiIso i.hom := hi
  have : ((InjectiveObject.ι A).mapCochainComplexPlus.obj L).obj.IsStrictlyGE n :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ n).2 ‹_›
  have hFi := hP.quasiIso_map i.hom n hK fun m ↦ hinj _ (L.obj.X m).property
  have : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso B) _ hFi
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso A) i hi
  have h : DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i) ≫
      F.rightDerivedFunctorPlusUnit.app _ = F.rightDerivedFunctorPlusUnit.app K ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) :=
    F.rightDerivedFunctorPlusUnit.naturality i
  exact IsIso.of_isIso_fac_right h.symm

end Adapted

section Tensor

variable {C : Type u'} [Category.{v'} C] {R : Cᵒᵖ ⥤ RingCat.{u}}

/-- The `A`-linear map `a ⊗ m ↦ a • f m` given by an additive map `f` from an abelian group to a
module over a ring `A`. -/
private def tensorLift {A M : Type u} [Ring A] [AddCommGroup M] {N : ModuleCat.{u} A} (f : M →+ N) :
    ModuleCat.of A (A ⊗[ℤ] M) ⟶ N :=
  ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton A _ f.toIntLinearMap))

/-- For a ring `A` and an additive map `f` from an abelian group to an `A`-module, `tensorLift f`
sends `1 ⊗ m` to `f m`. -/
private theorem tensorLift_one {A M : Type u} [Ring A] [AddCommGroup M] {N : ModuleCat.{u} A}
    (f : M →+ N) (m : M) : tensorLift f ((1 : A) ⊗ₜ[ℤ] m) = f m :=
  one_smul A (f m)

/-- For a ring `A` and an abelian group `M`, two `A`-linear maps on `A ⊗[ℤ] M` that agree on every
`1 ⊗ m` are equal. -/
private theorem tensor_ext {A M : Type u} [Ring A] [AddCommGroup M] {N : ModuleCat.{u} A}
    {f g : ModuleCat.of A (A ⊗[ℤ] M) ⟶ N}
    (h : ∀ m : M, f ((1 : A) ⊗ₜ[ℤ] m) = g ((1 : A) ⊗ₜ[ℤ] m)) : f = g :=
  ModuleCat.hom_ext (by ext m; exact h m)

/-- For a presheaf of rings `R`, a presheaf of abelian groups `M` and `f : U ⟶ V` in `Cᵒᵖ`, the
`R(U)`-linear map `r ⊗ m ↦ R(f) r ⊗ M(f) m`. -/
private def tensorRestrict (M : Cᵒᵖ ⥤ AddCommGrpCat.{u}) {U V : Cᵒᵖ} (f : U ⟶ V) :
    ModuleCat.of (R.obj U) (R.obj U ⊗[ℤ] M.obj U) ⟶ (ModuleCat.restrictScalars (R.map f).hom).obj
      (.of (R.obj V) (R.obj V ⊗[ℤ] M.obj V)) :=
  tensorLift ((TensorProduct.mk ℤ (R.obj V) (M.obj V) 1).toAddMonoidHom.comp (M.map f).hom)

/-- For a presheaf of rings `R`, a presheaf of abelian groups `M` and `f : U ⟶ V` in `Cᵒᵖ`, the
restriction map along `f` sends `1 ⊗ m` to `1 ⊗ M(f) m`. -/
private theorem tensorRestrict_one (M : Cᵒᵖ ⥤ AddCommGrpCat.{u}) {U V : Cᵒᵖ} (f : U ⟶ V)
    (m : M.obj U) : tensorRestrict (R := R) M f (1 ⊗ₜ m) = (1 : R.obj V) ⊗ₜ[ℤ] M.map f m :=
  tensorLift_one _ m

variable (R) in
/-- The presheaf of `R`-modules `U ↦ R(U) ⊗[ℤ] M(U)`. -/
private def tensorObj (M : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : PresheafOfModules.{u} R where
  obj U := .of (R.obj U) (R.obj U ⊗[ℤ] M.obj U)
  map f := tensorRestrict M f
  map_id U := tensor_ext fun m ↦
    (tensorRestrict_one M _ m).trans congr((1 : R.obj U) ⊗ₜ[ℤ] ($(M.map_id U) m))
  map_comp {U V W} f g := tensor_ext fun m ↦ by
    have h := congrArg (tensorRestrict (R := R) M g) (tensorRestrict_one M f m)
    exact (tensorRestrict_one M _ m).trans (congr((1 : R.obj W) ⊗ₜ[ℤ] ($(M.map_comp f g) m)).trans
      (h.trans (tensorRestrict_one M g _)).symm)

/-- The `R`-linear map `r ⊗ m ↦ r • f m` given by an additive map `f`. -/
private def tensorDesc {M : Cᵒᵖ ⥤ AddCommGrpCat.{u}} {N : PresheafOfModules.{u} R}
    (f : M ⟶ (PresheafOfModules.toPresheaf R).obj N) : tensorObj R M ⟶ N where
  app U := tensorLift (f.app U).hom
  naturality {U V} g := tensor_ext (N := (ModuleCat.restrictScalars _).obj (N.obj V)) fun m ↦ by
    have h := congrArg (tensorLift (N := N.obj V) (f.app V).hom) (tensorRestrict_one M g m)
    have h' := congrArg (N.map g) (tensorLift_one (N := N.obj U) (f.app U).hom m)
    exact (h.trans (tensorLift_one _ _)).trans (congr($(f.naturality g) m).trans h'.symm)

/-- The additive map `m ↦ 1 ⊗ m`. -/
private def tensorUnit (M : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    M ⟶ (PresheafOfModules.toPresheaf R).obj (tensorObj R M) where
  app U := AddCommGrpCat.ofHom (Y := R.obj U ⊗[ℤ] M.obj U)
    (TensorProduct.mk ℤ (R.obj U) (M.obj U) 1).toAddMonoidHom
  naturality U V g := by
    ext x
    exact (tensorRestrict_one M g x).symm

private theorem tensorUnit_desc {M : Cᵒᵖ ⥤ AddCommGrpCat.{u}} {N : PresheafOfModules.{u} R}
    (f : M ⟶ (PresheafOfModules.toPresheaf R).obj N) :
    tensorUnit M ≫ (PresheafOfModules.toPresheaf R).map (tensorDesc f) = f := by
  ext U x
  exact tensorLift_one (N := N.obj U) (f.app U).hom x

/-- Additive maps to an injective presheaf of modules extend along injections whose cokernel embeds
in a presheaf of torsion-free groups. -/
private theorem exists_extension (N : PresheafOfModules.{u} R) [Injective N]
    {A B P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (i : A ⟶ B) (g : B ⟶ P)
    (hi : ∀ U, Function.Injective (i.app U)) (hig : ∀ U, Function.Exact (i.app U) (g.app U))
    (hP : ∀ U, Module.IsTorsionFree ℤ (P.obj U))
    (f : A ⟶ (PresheafOfModules.toPresheaf R).obj N) :
    ∃ f' : B ⟶ (PresheafOfModules.toPresheaf R).obj N, i ≫ f' = f := by
  -- The `R`-linear map `r ⊗ a ↦ r ⊗ i a`.
  let j : tensorObj R A ⟶ tensorObj R B := tensorDesc (i ≫ tensorUnit B)
  have : Mono j := PresheafOfModules.mono_of_injective fun U ↦ by
    have := hP U
    let g' := (g.app U).hom.toIntLinearMap
    let i' := (i.app U).hom.toIntLinearMap
    have h : j.app U = ModuleCat.ofHom (i'.baseChange (R.obj U)) :=
      tensor_ext fun m ↦ tensorLift_one ((i ≫ tensorUnit B).app U).hom m
    rw [h]
    exact LinearMap.lTensor_injective_of_exact_of_flat g'.rangeRestrict
      g'.surjective_rangeRestrict i' (hi U) (fun x ↦ Subtype.ext_iff.trans (hig U x)) (R.obj U)
  refine ⟨tensorUnit B ≫ (PresheafOfModules.toPresheaf R).map
    (Injective.factorThru (tensorDesc f) j), ?_⟩
  rw [← Category.assoc, ← tensorUnit_desc (i ≫ tensorUnit B), Category.assoc, ← Functor.map_comp,
    Injective.comp_factorThru, tensorUnit_desc]

end Tensor

section Sites

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u}]

private theorem isTorsionFree_iff (G : AddCommGrpCat.{u}) :
    IsTorsionFree G ↔ Module.IsTorsionFree ℤ G := by
  have h (n : ℤ) (x : G) : (n • 𝟙 G) x = n • x := by simp
  simp only [Module.isTorsionFree_iff_smul_eq_zero, IsTorsionFree, AddCommGrpCat.mono_iff_injective,
    injective_iff_map_eq_zero, h]
  exact forall_congr' fun n ↦ ⟨fun H x hx ↦ or_iff_not_imp_left.2 fun hn ↦ H hn x hx,
    fun H hn x hx ↦ (H x hx).resolve_left hn⟩

private theorem isTorsionFree_sheafify (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : ∀ U, Module.IsTorsionFree ℤ (P.obj U)) :
    IsTorsionFree ((presheafToSheaf J AddCommGrpCat.{u}).obj P) := by
  refine IsTorsionFree.map (fun n hn ↦ ?_) (presheafToSheaf J AddCommGrpCat.{u})
  have (U : Cᵒᵖ) : Mono ((n • 𝟙 P).app U) := (isTorsionFree_iff _).2 (h U) n hn
  exact NatTrans.mono_of_mono_app _

/-- Every abelian sheaf is a quotient of a torsion-free one. -/
private theorem exists_epi_isTorsionFree (M : Sheaf J AddCommGrpCat.{u}) :
    ∃ (Q : Sheaf J AddCommGrpCat.{u}) (q : Q ⟶ M), Epi q ∧ IsTorsionFree Q := by
  let c : M.obj ⋙ forget AddCommGrpCat.{u} ⋙ AddCommGrpCat.free ⟶ M.obj :=
    Functor.whiskerLeft M.obj AddCommGrpCat.adj.counit
  have (U : Cᵒᵖ) : Epi (c.app U) :=
    inferInstanceAs (Epi (AddCommGrpCat.adj.counit.app (M.obj.obj U)))
  have : Epi c := NatTrans.epi_of_epi_app _
  refine ⟨_, (presheafToSheaf J AddCommGrpCat.{u}).map c ≫
    (sheafificationAdjunction J AddCommGrpCat.{u}).counit.app M, inferInstance,
    isTorsionFree_sheafify _ fun U ↦ ?_⟩
  let e := FreeAbelianGroup.equivFinsupp (M.obj.obj U)
  exact e.injective.moduleIsTorsionFree e (map_zsmul e)

private theorem exact_app {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact)
    (U : Cᵒᵖ) : Function.Injective (S.f.hom.app U) ∧
      Function.Exact (S.f.hom.app U) (S.g.hom.app U) := by
  let F := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (CategoryTheory.evaluation _ _).obj U
  have := hS.mono_f
  exact ⟨(AddCommGrpCat.mono_iff_injective (F.map S.f)).1 inferInstance,
    (S.map F).ab_exact_iff_function_exact.1
      (hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance)⟩

/-- Sections over a terminal object lift along an epimorphism of abelian sheaves whose kernel is
cotorsion. -/
private theorem surjective_app {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact)
    (h : IsCotorsion S.X₁) {T : C} (hT : IsTerminal T) :
    Function.Surjective (S.g.hom.app (op T)) := by
  intro x
  -- The section `x` is a map from the constant sheaf `ℤ`.
  let adj := constantSheafAdj J AddCommGrpCat.{u} hT
  let Z : AddCommGrpCat.{u} := .of (ULift.{u} ℤ)
  have hZ : IsTorsionFree ((constantSheaf J AddCommGrpCat.{u}).obj Z) :=
    isTorsionFree_sheafify ((Functor.const Cᵒᵖ).obj Z) fun _ ↦
      AddEquiv.ulift.injective.moduleIsTorsionFree (R := ℤ) (M := ULift.{u} ℤ) (N := ℤ) _
        fun _ _ ↦ rfl
  let z : Z ⟶ S.X₃.obj.obj (op T) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ x).comp AddEquiv.ulift.toAddMonoidHom)
  obtain ⟨g, hg⟩ := h.exists_lift hS hZ ((adj.homEquiv Z S.X₃).symm z)
  have e : adj.homEquiv Z S.X₂ g ≫ S.g.hom.app (op T) = z := by
    refine (adj.homEquiv_naturality_right g S.g).symm.trans ?_
    rw [hg, Equiv.apply_symm_apply]
  exact ⟨adj.homEquiv Z S.X₂ g ⟨1⟩, congr($e ⟨1⟩).trans (one_zsmul x)⟩

variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}] {R : Sheaf J RingCat.{u}}

private theorem shortExact_toSheaf {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact) :
    (S.map (SheafOfModules.toSheaf R)).ShortExact := by
  have : PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R) :=
    ⟨fun _ _ _ ↦ SheafOfModules.preservesColimitsOfShape_toSheaf⟩
  exact hS.map_of_exact _

/-- The abelian sheaf underlying an injective sheaf of modules is cotorsion. -/
private theorem isCotorsion_toSheaf (I : SheafOfModules.{u} R) [Injective I] :
    IsCotorsion ((SheafOfModules.toSheaf R).obj I) := by
  intro S hS hS₃ f
  have := (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).map_injective I inferInstance
  have hX₃ (U : Cᵒᵖ) : Module.IsTorsionFree ℤ (S.X₃.obj.obj U) := (isTorsionFree_iff _).1
    (hS₃.map (sheafToPresheaf J AddCommGrpCat.{u} ⋙ (CategoryTheory.evaluation _ _).obj U))
  obtain ⟨g, hg⟩ := exists_extension
    ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj I)
    S.f.hom S.g.hom (fun U ↦ (exact_app hS U).1) (fun U ↦ (exact_app hS U).2) hX₃ f.hom
  exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

end Sites

section ProEtale

variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]

private theorem preservesFiniteLimits_pullback {X Y : Scheme.{0}} (p : X ⟶ Y) :
    PreservesFiniteLimits (Functor.sheafPullbackConstruction.sheafPullback (baseChange p)
      AddCommGrpCat.{1} (ProEt.topology Y) (ProEt.topology X)) := by
  have : PreservesFiniteLimits ((baseChange p).op.lan :
      (Y.ProEtᵒᵖ ⥤ AddCommGrpCat.{1}) ⥤ (X.ProEtᵒᵖ ⥤ AddCommGrpCat.{1})) := by
    refine ProEtaleCohomologyFunctoriality.flatLanExact (E := AddCommGrpCat.{1}) (baseChange p)
      fun V ↦ ?_
    have := IsFiltered.of_equivalence (structuredArrowOpEquivalence (baseChange p) V.unop)
    have := preservesFilteredColimitsOfSize_of_univLE.{1, 1, 0, 1} (forget AddCommGrpCat.{1})
    infer_instance
  infer_instance

private theorem isCotorsion_pushforward {X Y : Scheme.{0}} (p : X ⟶ Y) (I : ModuleSheaf E X)
    [Injective I] :
    IsCotorsion ((SheafOfModules.toSheaf (coefficientRing E Y)).obj ((pushforward E p).obj I)) := by
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (baseChange p)
    AddCommGrpCat.{1} (ProEt.topology Y) (ProEt.topology X)
  have := preservesFiniteLimits_pullback p
  have := adj.isLeftAdjoint
  have : ((baseChange p).sheafPushforwardContinuous AddCommGrpCat.{1} (ProEt.topology Y)
    (ProEt.topology X)).Additive := { map_add := rfl }
  have := adj.left_adjoint_additive
  exact (isCotorsion_toSheaf I).of_adjunction adj

/-- Global sections of `E_X`-modules preserve finite limits, for a topological commutative ring `E`
and a scheme `X`. -/
private instance sections_preservesFiniteLimits (X : Scheme.{0}) :
    PreservesFiniteLimits (sections E X) := by
  have : PreservesFiniteLimits (sections E X ⋙ forget₂ (ModuleCat.{1} E) AddCommGrpCat.{1}) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf (coefficientRing E X) ⋙
      sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ _).obj (op (⊤_ X.ProEt))))
  have : HasLimits (ModuleCat.{1} E) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{1} E) AddCommGrpCat.{1})

/-- The unit of derived global sections on `Y` is an isomorphism on the direct image of a
bounded-below complex of injective modules. -/
private theorem isIso_sections_unit {X Y : Scheme.{0}} (p : X ⟶ Y) [ModuleInjectives E]
    (K : CochainComplex.Plus (InjectiveObject (ModuleSheaf E X))) :
    IsIso ((sections E Y).rightDerivedFunctorPlusUnit.app
      ((pushforward E p).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj K))) :=
  let G := SheafOfModules.toSheaf (coefficientRing E Y)
  isIso_unit_of_adapted (sections E Y) (P := IsCotorsion.inverseImage G)
    { zero M hM := have := hM.injective; isCotorsion_toSheaf M
      biprod M N hM hN := hM.of_add hN (G.map biprod.fst) (G.map biprod.inl) (G.map biprod.snd)
        (G.map biprod.inr) (by simp only [← G.map_comp, ← G.map_add, biprod.total, G.map_id])
      quot _ hS := .of_shortExact (shortExact_toSheaf hS) exists_epi_isTorsionFree
      epi _ hS h := (ModuleCat.epi_iff_surjective _).2
        (surjective_app (shortExact_toSheaf hS) h (terminalIsTerminal (C := Y.ProEt))) }
    (fun I _ ↦ isCotorsion_toSheaf I) _ fun n ↦ isCotorsion_pushforward E p (K.obj.X n).obj

end ProEtale

/-- Derived global sections of a derived direct image. -/
@[instance_reducible, nolint unusedArguments] -- The unused argument: see the module docstring.
def sectionsDerivedNormalization (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X Y : Scheme} (p : X ⟶ Y) [ModuleInjectives E]
    [SectionsPushforwardNormalization E p] : SectionsDerivedNormalization E p := by
  let F := pushforward E p
  let S := sections E Y
  let δ := Functor.natTransOfIsRightDerivedFunctorComp
    (Iso.refl (F.mapCochainComplexPlus ⋙ S.mapCochainComplexPlus)) DerivedCategory.Plus.Q
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso (ModuleSheaf E X))
    F.rightDerivedFunctorPlusUnit S.rightDerivedFunctorPlusUnit
    (F ⋙ S).rightDerivedFunctorPlusUnit
  have : IsIso δ := by
    refine (NatTrans.isIso_iff_isIso_app δ).2 fun Z ↦ ?_
    obtain ⟨n, hn⟩ := Z.property
    have : Z.IsGE n := ⟨hn.ge⟩
    obtain ⟨K, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Z n
    rw [← NatTrans.isIso_app_iff_of_iso δ e]
    have := isIso_sections_unit E p K
    exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ _
  let c := asIso δ
  refine ⟨c, fun K ↦ ?_⟩
  refine (Functor.comp_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ K).trans ?_
  exact (congrArg (· ≫ _) (DerivedCategory.Plus.Q.map_id _)).trans (Category.id_comp _)

end WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted
