/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.Perfect
import MathlibExt.AlgebraicGeometry.FiniteRelativeNormalization
import MathlibExt.AlgebraicGeometry.IdealSheaf.ReducedImage
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Stalk

/-!
# A finite cover over the integral closure of the base in the function field

Let `k` be a perfect field, `A` a domain finitely generated over `k` and `Z` an integral scheme with
a proper and dominant morphism `q : Z ⟶ Spec A`. The function field of `Z` may contain elements
which are integral over `A` and do not lie in `A`. The theorem of this module removes them by finite
covers of `Spec A` and of `Z`:

* `exists_isFinite_surjective_forall_isIntegralElem_mem_range`: there are a finite injective
  homomorphism from `A` to a domain `A'`, an integral scheme `Z'` with a finite surjective morphism
  to `Z`, and a proper dominant morphism `Z' ⟶ Spec A'` over `q`, such that `A'` contains all
  elements of the function field of `Z'` which are integral over it.

The ring `A'` is the integral closure of `A` in the function field `K` of `Z`. It is finite over
`A`: if `B` is the ring of functions on a nonempty affine open subset of `Z`, the integral closure
of `B` in `K` is finite over `B`, hence finitely generated over `A`, and the integral closure of `A`
in it is finite over `A`. The scheme `Z'` is the closure of the image of the point `Spec K` in the
fibre product of `Z` and `Spec A'` over `Spec A`. The image of this point is the generic point of
`Z'`, so the function field of `Z'` embeds into `K` over `A'`, and `A'` is integrally closed in `K`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open MathlibExt.AlgebraicGeometry.FiniteRelativeNormalization

universe u

namespace AlgebraicGeometry

-- A dominant morphism from the spectrum of a field sends its point to a generic point.
private theorem isGenericPoint_of_isDominant {X : Scheme.{u}} {L : Type u} [Field L]
    (t : Spec (.of L) ⟶ X) [IsDominant t] : IsGenericPoint (t (closedPoint L)) Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ closure_mono (Set.range_subset_iff.2 fun x ↦ ?_)
    (t.denseRange y)
  exact congrArg t (Subsingleton.elim (α := ↥(Spec (.of L))) _ _)

-- The image of the spectrum of a field is an integral closed subscheme.
private theorem isIntegral_image {X : Scheme.{u}} {L : Type u} [Field L] (g : Spec (.of L) ⟶ X)
    [QuasiCompact g] : IsIntegral g.image := by
  have : IrreducibleSpace g.image := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← isGenericPoint_of_isDominant g.toImage]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

-- If a ring is integrally closed in a field `L`, it is integrally closed in every field which maps
-- to `L` over it.
private theorem mem_range_of_isIntegralElem {A K L : Type*} [CommRing A] [Field K] [Field L]
    [Algebra A L] (h : ∀ y : L, _root_.IsIntegral A y → y ∈ (algebraMap A L).range) (φ : A →+* K)
    (ψ : K →+* L) (hψ : ψ.comp φ = algebraMap A L) {x : K} (hx : φ.IsIntegralElem x) :
    x ∈ φ.range := by
  obtain ⟨p, hp, hx⟩ := hx
  obtain ⟨a, ha⟩ := h (ψ x) ⟨p, hp, by rw [← hψ, ← Polynomial.hom_eval₂, hx, map_zero]⟩
  exact ⟨a, ψ.injective ((RingHom.congr_fun hψ a).trans ha)⟩

-- A dominant morphism from the spectrum of a field `L` to an integral scheme `Z` over `Spec A`
-- embeds the function field of `Z` into `L`, compatibly with the maps from `A`.
private theorem exists_functionField_ringHom {A L : Type u} [CommRing A] [Field L] (β : A →+* L)
    {Z : Scheme.{u}} [IsIntegral Z] (q : Z ⟶ Spec (.of A)) (t : Spec (.of L) ⟶ Z) [IsDominant t]
    (h : t ≫ q = Spec.map (CommRingCat.ofHom β)) : ∃ ψ : Z.functionField →+* L,
      ψ.comp ((Scheme.ΓSpecIso (.of A)).inv ≫ q.appTop ≫ Z.germToFunctionField ⊤).hom = β := by
  have hs : t (closedPoint L) ⤳ genericPoint Z :=
    specializes_of_eq ((isGenericPoint_of_isDominant t).eq (genericPoint_spec Z))
  let ψ : Z.functionField ⟶ .of L := Z.presheaf.stalkSpecializes hs ≫ Scheme.stalkClosedPointTo t
  have h₁ : Z.germToFunctionField ⊤ ≫ ψ = t.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom := by
    rw [← Category.assoc, Z.presheaf.germ_stalkSpecializes, Scheme.germ_stalkClosedPointTo]
    congr 1
  have h₂ := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop] at h₂
  have h₃ : ((Scheme.ΓSpecIso (.of A)).inv ≫ q.appTop ≫ Z.germToFunctionField ⊤) ≫ ψ =
      CommRingCat.ofHom β := by
    rw [Category.assoc, Category.assoc, h₁, reassoc_of% h₂, ← Scheme.ΓSpecIso_inv_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  exact ⟨ψ.hom, congrArg CommRingCat.Hom.hom h₃⟩

variable (k : Type u) [Field k] [PerfectField k] {A : Type u} [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A] {Z : Scheme.{u}} [IsIntegral Z] (q : Z ⟶ Spec (.of A))
  [IsProper q] [IsDominant q]

/-- **A finite cover over the integral closure of the base in the function field.** Let `k` be a
perfect field, `A` a domain finitely generated over `k`, `Z` an integral scheme and
`q : Z ⟶ Spec A` a proper and dominant morphism. Then there are

* a domain `A'`, finitely generated over `k`, with a finite and injective homomorphism `π : A → A'`
  of `k`-algebras;
* an integral scheme `Z'` with a finite and surjective morphism `ν : Z' ⟶ Z`;
* a proper and dominant morphism `q' : Z' ⟶ Spec A'` with `q' ≫ Spec π = ν ≫ q`;

such that every element of the function field of `Z'` which is integral over `A'` lies in the image
of `A'`. Here `A'` maps to the function field of `Z'` by `φ`: an element of `A'` is a function on
`Spec A'`, its pullback along `q'` is a function on `Z'`, and `φ` takes the germ of this function at
the generic point. -/
theorem exists_isFinite_surjective_forall_isIntegralElem_mem_range :
    ∃ (A' : Type u) (_ : CommRing A') (_ : IsDomain A') (_ : Algebra k A')
    (_ : Algebra.FiniteType k A') (π : A →ₐ[k] A') (_ : π.toRingHom.Finite)
    (_ : Function.Injective π) (Z' : Scheme.{u}) (_ : IsIntegral Z') (ν : Z' ⟶ Z)
    (_ : IsFinite ν) (_ : Surjective ν) (q' : Z' ⟶ Spec (.of A')) (_ : IsProper q')
    (_ : IsDominant q'), q' ≫ Spec.map (CommRingCat.ofHom π.toRingHom) = ν ≫ q ∧
      letI φ : A' →+* Z'.functionField :=
        ((Scheme.ΓSpecIso (.of A')).inv ≫ q'.appTop ≫ Z'.germToFunctionField ⊤).hom
      ∀ x : Z'.functionField, φ.IsIntegralElem x → x ∈ φ.range := by
  -- the function field of `Z` as an extension of `A`
  let α : A →+* Z.functionField :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ q.appTop ≫ Z.germToFunctionField ⊤).hom
  let : Algebra A Z.functionField := α.toAlgebra
  let : Algebra k Z.functionField := (α.comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A Z.functionField := .of_algebraMap_eq' rfl
  have hα : Function.Injective α := by
    have : IsSchemeTheoreticallyDominant q := .of_isDominant q
    exact (Z.germToFunctionField_injective ⊤).comp ((q.app_injective ⊤).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).1)
  -- the integral closure of `A` in the function field is finite over `A`
  let A' := integralClosure A Z.functionField
  have hfin : Module.Finite A A' := by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Set.mem_univ (genericPoint Z))
      (U := ⊤)
    have : Nonempty U := ⟨⟨_, hxU⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen Z U hU
    have e : U ≤ q ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
    let β : A →+* Γ(Z, U) := ((Scheme.ΓSpecIso (.of A)).inv ≫ q.appLE ⊤ U e).hom
    let : Algebra A Γ(Z, U) := β.toAlgebra
    have : Algebra.FiniteType A Γ(Z, U) := RingHom.finiteType_algebraMap.1
      ((q.finiteType_appLE (isAffineOpen_top _) hU e).comp (.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2))
    have : IsScalarTower A Γ(Z, U) Z.functionField := .of_algebraMap_eq' (by
      have h : q.appLE ⊤ U e ≫ Z.germToFunctionField U = q.appTop ≫ Z.germToFunctionField ⊤ := by
        have h₁ : q.appLE ⊤ U e = q.app ⊤ ≫ Z.presheaf.map (homOfLE e).op := by
          rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
        rw [h₁, Category.assoc]
        exact congrArg (q.app ⊤ ≫ ·) (Z.presheaf.germ_res (homOfLE e) _ hxU)
      exact congrArg (fun φ ↦ ((Scheme.ΓSpecIso (.of A)).inv ≫ φ).hom) h.symm)
    exact Internal.finite_integralClosure_of_isFractionRing A Γ(Z, U) k Z.functionField
  let π : A →ₐ[k] A' := IsScalarTower.toAlgHom k A A'
  have hπ : π.toRingHom.Finite := RingHom.finite_algebraMap.2 hfin
  -- the generic point of `Z` as a point of the fibre product of `Z` and `Spec A'` over `Spec A`
  let a : Spec (.of Z.functionField) ⟶ Spec (.of A') :=
    Spec.map (CommRingCat.ofHom (algebraMap A' Z.functionField))
  let b : Spec (.of A') ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom π.toRingHom)
  let g : Spec (.of Z.functionField) ⟶ Z := Z.fromSpecStalk (genericPoint Z)
  have hg : g ≫ q = a ≫ b := by
    have h₁ : a ≫ b = Spec.map (CommRingCat.ofHom α) := (Spec.map_comp _ _).symm
    rw [h₁]
    refine ext_of_isAffine ?_
    rw [← cancel_epi (Scheme.ΓSpecIso (.of A)).inv, ← Scheme.ΓSpecIso_inv_naturality,
      Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
    simp [α]
  have : IsFinite b := (IsFinite.SpecMap_iff _).2 hπ
  let p := pullback.lift g a hg
  have : QuasiCompact p := by
    have : QuasiCompact (p ≫ pullback.snd q b) := by
      rw [pullback.lift_snd]
      infer_instance
    exact .of_comp p (pullback.snd q b)
  have := isIntegral_image p
  let ν : p.image ⟶ Z := p.imageι ≫ pullback.fst q b
  let q' : p.image ⟶ Spec (.of A') := p.imageι ≫ pullback.snd q b
  have hν : p.toImage ≫ ν = g := by
    rw [← Category.assoc, p.toImage_imageι, pullback.lift_fst]
  have hq' : p.toImage ≫ q' = a := by
    rw [← Category.assoc, p.toImage_imageι, pullback.lift_snd]
  have : IsDominant g := by
    have h₁ : genericPoint Z ∈ Set.range g := ⟨closedPoint _, Scheme.fromSpecStalk_closedPoint⟩
    exact ⟨fun y ↦ closure_mono (Set.singleton_subset_iff.2 h₁)
      ((genericPoint_spec Z).symm ▸ Set.mem_univ y)⟩
  have : IsDominant a := isDominant_of_of_appTop_injective (by
    have h₁ : a.appTop = (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (algebraMap A' _) ≫
        (Scheme.ΓSpecIso _).inv := by
      rw [Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
    rw [h₁]
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1.comp
      (Subtype.val_injective.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1))
  have : IsDominant ν := by
    have : IsDominant (p.toImage ≫ ν) := by rwa [hν]
    exact .of_comp p.toImage ν
  have : IsDominant q' := by
    have : IsDominant (p.toImage ≫ q') := by rwa [hq']
    exact .of_comp p.toImage q'
  have hA' (y : Z.functionField) (hy : _root_.IsIntegral A' y) :
      y ∈ (algebraMap A' Z.functionField).range := ⟨⟨y, isIntegral_trans y hy⟩, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_functionField_ringHom (algebraMap A' Z.functionField) q' p.toImage hq'
  refine ⟨A', inferInstance, inferInstance, inferInstance, .trans ‹_› (inferInstance :
    Algebra.FiniteType A A'), π, hπ, ?_, p.image, ‹_›, ν, inferInstance, ?_, q', inferInstance, ‹_›,
    ?_, fun x hx ↦ mem_range_of_isIntegralElem hA' _ ψ hψ hx⟩
  · exact fun x y h ↦ hα (congrArg Subtype.val h)
  · exact surjective_of_isDominant_of_isClosed_range _ ν.isClosedMap.isClosed_range
  · rw [Category.assoc, Category.assoc, pullback.condition]

end AlgebraicGeometry
