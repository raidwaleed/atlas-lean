/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.ExternalGraph
import MathlibExt.AlgebraicGeometry.ReducedGroupSchemesPerfectField
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Fundamental cycles of closed subsets

A finite correspondence is the fundamental cycle of a closed subset `C` if its coefficients are
one on the irreducible components of `C` and zero elsewhere (`IsFund`); it is then determined by
`C` (`IsFund.eq`). Over a perfect field, the external product of the fundamental cycles of `A` and
`B` is the fundamental cycle of the product of `A` and `B` (`IsFund.external`): products of
reduced schemes are reduced, so multiplicities are one, and a component of the product of two
components lies over their generic points.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.GraphProducts
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry TopologicalSpace Topology
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels

section Top
variable {T : Type*} [TopologicalSpace T] {E : Type*} [TopologicalSpace E]

/- The irreducible components of a subset. -/
def Comp (C s : Set T) : Prop := Maximal (fun t => IsIrreducible t ∧ t ⊆ C) s

lemma irreducible_preimage {m : E → T} (hm : IsInducing m) {t : Set T} (ht : IsIrreducible t)
    (htm : t ⊆ Set.range m) : IsIrreducible (m ⁻¹' t) := by
  obtain ⟨⟨x, hx⟩, h⟩ := ht
  obtain ⟨e, rfl⟩ := htm hx
  refine ⟨⟨e, hx⟩, fun u v hu hv hsu hsv => ?_⟩
  obtain ⟨u', hu', rfl⟩ := hm.isOpen_iff.1 hu
  obtain ⟨v', hv', rfl⟩ := hm.isOpen_iff.1 hv
  obtain ⟨a, ha, ha'⟩ := hsu
  obtain ⟨b, hb, hb'⟩ := hsv
  obtain ⟨y, hy, hy'⟩ := h u' v' hu' hv' ⟨m a, ha, ha'⟩ ⟨m b, hb, hb'⟩
  obtain ⟨d, rfl⟩ := htm hy
  exact ⟨d, hy, hy'⟩

/- The components of the range of an embedding are the images of the components. -/
private lemma comp_iff {m : E → T} (hm : IsInducing m) (hc : Continuous m) (s : Set T) :
    Comp (Set.range m) s ↔ ∃ c ∈ irreducibleComponents E, m '' c = s := by
  constructor
  · intro h
    refine ⟨m ⁻¹' s, ⟨irreducible_preimage hm h.1.1 h.1.2, fun W hW hsW => ?_⟩,
      Set.image_preimage_eq_of_subset h.1.2⟩
    have h₁ : s ⊆ m '' W := by
      rw [← Set.image_preimage_eq_of_subset h.1.2]
      exact Set.image_mono hsW
    exact Set.image_subset_iff.1 (h.2 ⟨hW.image m hc.continuousOn, Set.image_subset_range _ _⟩ h₁)
  · rintro ⟨c, h, rfl⟩
    refine ⟨⟨h.1.image m hc.continuousOn, Set.image_subset_range _ _⟩, fun t ht hct => ?_⟩
    have h₁ := h.2 (irreducible_preimage hm ht.1 ht.2) (Set.image_subset_iff.1 hct)
    exact (Set.image_preimage_eq_of_subset ht.2).superset.trans (Set.image_mono h₁)

/- Every irreducible subset lies in a component. -/
private lemma exists_comp {C t : Set T} (ht : IsIrreducible t) (htC : t ⊆ C) : ∃ s,
    Comp C s ∧ t ⊆ s := by
  have hr : t ⊆ Set.range (Subtype.val : C → T) := by rwa [Subtype.range_coe]
  obtain ⟨u, hu, htu⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (irreducible_preimage (m := (Subtype.val : C → T)) IsInducing.subtypeVal ht hr)
  refine ⟨Subtype.val '' u, ?_, ?_⟩
  · have := (comp_iff (m := (Subtype.val : C → T)) IsInducing.subtypeVal continuous_subtype_val
      (Subtype.val '' u)).2 ⟨u, hu, rfl⟩
    rwa [Subtype.range_coe] at this
  · rw [← Set.image_preimage_eq_of_subset hr]
    exact Set.image_mono htu

/- Two components, one inside the other, are equal. -/
lemma Comp.eq_of_subset {C s t : Set T} (h : Comp C s) (h' : Comp C t) (hst : s ⊆ t) : s = t :=
  hst.antisymm (h.2 h'.1 hst)

/- **Under an open map to an irreducible space, a component goes to a dense subset.** -/
private lemma dense_image_component [NoetherianSpace E] [IrreducibleSpace T] {f : E → T}
    (hf : IsOpenMap f) {c : Set E} (h : c ∈ irreducibleComponents E) :
    closure (f '' c) = Set.univ := by
  obtain ⟨o, ho, hne, hoc⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent c h
  have h₁ : Dense (f '' o) := (hf o ho).dense (hne.image f)
  exact Set.univ_subset_iff.1 (h₁.closure_eq ▸ closure_mono (Set.image_mono hoc))

end Top

variable {k : Type} [Field k] {P : SmoothProductSystem k}

section Squares
variable (P) (U X V Y : SmoothScheme k)

/- The projection of a product of correspondences to the first factor. -/
def sqL : productScheme (P.obj U V) (P.obj X Y) ⟶ productScheme U X :=
  pullback.map _ _ _ _ (P.geometry U V).fst.left (P.geometry X Y).fst.left (𝟙 _)
    (by rw [Category.comp_id]; exact (Over.w (P.geometry U V).fst).symm)
    (by rw [Category.comp_id]; exact (Over.w (P.geometry X Y).fst).symm)

/- The projection of a product of correspondences to the second factor. -/
def sqR : productScheme (P.obj U V) (P.obj X Y) ⟶ productScheme V Y :=
  pullback.map _ _ _ _ (P.geometry U V).snd.left (P.geometry X Y).snd.left (𝟙 _)
    (by rw [Category.comp_id]; exact (Over.w (P.geometry U V).snd).symm)
    (by rw [Category.comp_id]; exact (Over.w (P.geometry X Y).snd).symm)

lemma sqL_fst : sqL P U X V Y ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (P.geometry U V).fst.left := pullback.lift_fst _ _ _

lemma sqL_snd : sqL P U X V Y ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ (P.geometry X Y).fst.left := pullback.lift_snd _ _ _

lemma sqR_fst : sqR P U X V Y ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (P.geometry U V).snd.left := pullback.lift_fst _ _ _

lemma sqR_snd : sqR P U X V Y ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ (P.geometry X Y).snd.left := pullback.lift_snd _ _ _

/- The structure map of a product of two smooth schemes. -/
abbrev prodBase (U X : SmoothScheme k) : productScheme U X ⟶ Spec (.of k) :=
  pullback.fst U.scheme.hom X.scheme.hom ≫ U.scheme.hom

lemma prodBase_snd (U X : SmoothScheme k) :
    prodBase U X = pullback.snd U.scheme.hom X.scheme.hom ≫ X.scheme.hom := pullback.condition

/- A product of correspondences is the product of the two factors. -/
def sqMap : productScheme (P.obj U V) (P.obj X Y) ⟶ pullback (prodBase U X) (prodBase V Y) :=
  pullback.lift (sqL P U X V Y) (sqR P U X V Y) (by
    have h₁ : (P.geometry U V).fst.left ≫ U.scheme.hom = (P.obj U V).scheme.hom :=
      Over.w (P.geometry U V).fst
    have h₂ : (P.geometry U V).snd.left ≫ V.scheme.hom = (P.obj U V).scheme.hom :=
      Over.w (P.geometry U V).snd
    rw [← Category.assoc, sqL_fst, Category.assoc, h₁, ← Category.assoc, sqR_fst,
        Category.assoc, h₂])

/- The map back. -/
def sqBack : pullback (prodBase U X) (prodBase V Y) ⟶ productScheme (P.obj U V) (P.obj X Y) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (by rw [Category.assoc, Category.assoc]; exact pullback.condition) ≫ (P.geometry U V).iso.inv)
    (pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _ ≫ pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, ← prodBase_snd, ← prodBase_snd]
          exact pullback.condition) ≫ (P.geometry X Y).iso.inv)
    (by
      have h₁ :
          (P.obj U V).scheme.hom = (P.geometry U V).iso.hom ≫ pullback.fst _ _ ≫ U.scheme.hom :=
        (P.geometry U V).base_eq.symm
      have h₂ :
          (P.obj X Y).scheme.hom = (P.geometry X Y).iso.hom ≫ pullback.fst _ _ ≫ X.scheme.hom :=
        (P.geometry X Y).base_eq.symm
      rw [h₁, h₂]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst_assoc]
      rw [← prodBase_snd])

private lemma sqMap_back : sqMap P U X V Y ≫ sqBack P U X V Y = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.id_comp, sqBack, pullback.lift_fst, ← Category.assoc,
      Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sqMap, pullback.lift_fst, sqL_fst]
      exact (Category.assoc _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, sqMap, pullback.lift_snd, sqR_fst]
      exact (Category.assoc _ _ _).symm
  · rw [Category.assoc, Category.id_comp, sqBack, pullback.lift_snd, ← Category.assoc,
      Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, sqMap, pullback.lift_fst, sqL_snd]
      exact (Category.assoc _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, sqMap, pullback.lift_snd, sqR_snd]
      exact (Category.assoc _ _ _).symm

private lemma sqMap_injective : Function.Injective (sqMap P U X V Y) := by
  intro x y h
  have h₁ (t) : sqBack P U X V Y (sqMap P U X V Y t) = t := by
    rw [← Scheme.Hom.comp_apply, sqMap_back]
    rfl
  rw [← h₁ x, h, h₁ y]

end Squares

/- The support of a generator, as a set. -/
abbrev carrier {U X : SmoothScheme k} (g : Generator U X) : Set (productScheme U X) := g.support

lemma carrier_eq {U X : SmoothScheme k} (g : Generator U X) :
    Set.range g.presentation.inclusion = carrier g := g.presentation.support_eq

section Base
variable {U X V Y : SmoothScheme k} {g : Generator U X} {h : Generator V Y}
  (D : ExternalGeometry P g h)

private lemma projection_sqL : D.projection.map ≫ sqL P U X V Y =
    pullback.fst (generatorBase g) (generatorBase h) ≫ g.presentation.inclusion := by
  apply pullback.hom_ext
  · rw [Category.assoc, sqL_fst, Category.assoc]
    exact D.projection.firstSource
  · rw [Category.assoc, sqL_snd, Category.assoc]
    exact D.projection.firstTarget

private lemma projection_sqR : D.projection.map ≫ sqR P U X V Y =
    pullback.snd (generatorBase g) (generatorBase h) ≫ h.presentation.inclusion := by
  apply pullback.hom_ext
  · rw [Category.assoc, sqR_fst, Category.assoc]
    exact D.projection.secondSource
  · rw [Category.assoc, sqR_snd, Category.assoc]
    exact D.projection.secondTarget

variable (P) in
/- The product of a subset of the first factor and a subset of the second factor. -/
def prodSet (A : Set (productScheme U X)) (B : Set (productScheme V Y)) :
    Set (productScheme (P.obj U V) (P.obj X Y)) :=
  sqL P U X V Y ⁻¹' A ∩ sqR P U X V Y ⁻¹' B

/- **The external scheme of two generators is the product of their supports.** -/
private lemma projection_range :
    Set.range D.projection.map = prodSet P (carrier g) (carrier h) := by
  have e : D.projection.map ≫ sqMap P U X V Y =
      pullback.map (generatorBase g) (generatorBase h) (prodBase U X) (prodBase V Y)
        g.presentation.inclusion h.presentation.inclusion (𝟙 _) (Category.comp_id _)
        (Category.comp_id _) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, sqMap, pullback.lift_fst, projection_sqL]
    · rw [pullback.lift_snd, Category.assoc, sqMap, pullback.lift_snd, projection_sqR]
  have hr := (congrArg (fun f : _ ⟶ pullback (prodBase U X) (prodBase V Y) => Set.range f) e).trans
    (Scheme.Pullback.range_map _ _ _ _ _ _ _ _ _)
  ext t
  have h₁ : t ∈ Set.range D.projection.map ↔ sqMap P U X V Y t ∈
      Set.range (D.projection.map ≫ sqMap P U X V Y) := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, sqMap_injective P U X V Y hx⟩
  rw [h₁, hr, ← carrier_eq g, ← carrier_eq h]
  have e₁ : pullback.fst (prodBase U X) (prodBase V Y) (sqMap P U X V Y t) = sqL P U X V Y t := by
    rw [← Scheme.Hom.comp_apply, sqMap, pullback.lift_fst]
  have e₂ : pullback.snd (prodBase U X) (prodBase V Y) (sqMap P U X V Y t) = sqR P U X V Y t := by
    rw [← Scheme.Hom.comp_apply, sqMap, pullback.lift_snd]
  refine and_congr ?_ ?_
  · rw [Set.mem_preimage, Set.mem_preimage, e₁]
  · rw [Set.mem_preimage, Set.mem_preimage, e₂]

end Base

section Fund
variable {U X : SmoothScheme k}

open scoped Classical in
/- The fundamental cycle of a closed subset, all of whose components are generators. -/
structure IsFund (a : Cycles U X) (A : Set (productScheme U X)) : Prop where
  closed : IsClosed A
  coeff : ∀ g : Generator U X, a g = if Comp A (carrier g) then 1 else 0
  gen : ∀ s, Comp A s → ∃ g : Generator U X, (carrier g) = s

/- **A fundamental cycle is determined by its closed subset.** -/
lemma IsFund.eq {a b : Cycles U X} {A : Set (productScheme U X)} (ha : IsFund a A)
    (hb : IsFund b A) : a = b := by
  ext g
  rw [ha.coeff, hb.coeff]

/- The support of a generator is irreducible. -/
lemma support_irreducible (g : Generator U X) : IsIrreducible (carrier g) := by
  rw [← carrier_eq, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _
      g.presentation.inclusion.continuous.continuousOn

/- A generator is the fundamental cycle of its support. -/
lemma isFund_generator (g : Generator U X) : IsFund (generatorCycle g) (carrier g) := by
  classical
  have hg : Comp (carrier g) (carrier g) :=
    ⟨⟨support_irreducible g, subset_rfl⟩, fun t ht _ => ht.2⟩
  refine ⟨g.support.isClosed, fun e => ?_, fun s hs => ⟨g, ?_⟩⟩
  · rw [generatorCycle, Finsupp.single_apply]
    by_cases h : g = e
    · subst h
      rw [ite_eq_left rfl, ite_eq_left hg]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right]
      intro he
      exact h (generator_ext (he.eq_of_subset hg he.1.2).symm)
  · exact (hs.eq_of_subset hg hs.1.2).symm

end Fund

section BaseCase
variable {U X V Y : SmoothScheme k} {g : Generator U X} {h : Generator V Y}
  (D : ExternalGeometry P g h)

/- The support attached to a component of the external scheme is its image. -/
private lemma image_support (c : irreducibleComponents (externalScheme g h)) :
    carrier (D.image c) = D.projection.map '' c.1 := by
  have hc := c.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ c.2)
  refine (D.image_eq c).trans ?_
  rw [← Set.image_singleton, D.projection.map.isClosedEmbedding.closure_image_eq, hc.def]

/- **Over a perfect field the external product of two generators has multiplicities one.** -/
private lemma length_one [PerfectField k] (c : irreducibleComponents (externalScheme g h)) :
    Module.length ((externalScheme g h).presheaf.stalk c.2.1.genericPoint)
      ((externalScheme g h).presheaf.stalk c.2.1.genericPoint) = 1 := by
  have : IsReduced (externalScheme g h) := isReduced_pullback_of_perfectField _ _
  let _ := (isField_stalk_of_closure_mem_irreducibleComponents _ c.2.1.genericPoint
    (genericPoints.ofComponent c).property).toField
  exact Module.length_eq_one _ _

/- **The external product of two generators** is the fundamental cycle of the product of their
supports. -/
private lemma isFund_cycle [PerfectField k] :
    IsFund D.cycle (prodSet P (carrier g) (carrier h)) := by
  classical
  let _ := D.noetherian
  have hφ := D.projection.map.isClosedEmbedding
  have hcomp (s) : Comp (prodSet P (carrier g) (carrier h)) s ↔
      ∃ c ∈ irreducibleComponents (externalScheme g h), D.projection.map '' c = s := by
    rw [← projection_range D]
    exact comp_iff hφ.isInducing hφ.continuous s
  refine ⟨?_, fun e => ?_, fun s hs => ?_⟩
  · rw [← projection_range D]
    exact hφ.isClosed_range
  · let _ : Finite (irreducibleComponents (externalScheme g h)) :=
      NoetherianSpace.finite_irreducibleComponents.to_subtype
    let _ := Fintype.ofFinite (irreducibleComponents (externalScheme g h))
    have e₁ : D.cycle = ∑ c : irreducibleComponents (externalScheme g h),
        generatorCycle (D.image c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [length_one c, ENat.toNat_one, Nat.cast_one, one_smul]
    rw [e₁, Finsupp.finsetSum_apply]
    by_cases he : Comp (prodSet P (carrier g) (carrier h)) (carrier e)
    · rw [ite_eq_left he]
      obtain ⟨c, hc, hce⟩ := (hcomp _).1 he
      rw [Finset.sum_eq_single ⟨c, hc⟩]
      · rw [generatorCycle, Finsupp.single_apply, ite_eq_left]
        exact generator_ext ((image_support D ⟨c, hc⟩).trans hce).symm
      · intro d _ hd
        rw [generatorCycle, Finsupp.single_apply, ite_eq_right]
        rintro rfl
        refine hd (Subtype.ext (hφ.injective.image_injective ?_))
        exact (image_support D d).symm.trans hce.symm
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [generatorCycle, Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact he ((hcomp _).2 ⟨c.1, c.2, (image_support D c).symm⟩)
  · obtain ⟨c, hc, rfl⟩ := (hcomp s).1 hs
    exact ⟨D.image ⟨c, hc⟩, image_support D ⟨c, hc⟩⟩

include D in
/- A component of the product of two generators is dense over the first one. -/
private lemma dense_sqL {s : Set (productScheme (P.obj U V) (P.obj X Y))}
    (hs : Comp (prodSet P (carrier g) (carrier h)) s) :
    closure (sqL P U X V Y '' s) = (carrier g) := by
  let _ := D.noetherian
  have : NoetherianSpace ↥(pullback (generatorBase g) (generatorBase h)) :=
    inferInstanceAs (NoetherianSpace ↥(externalScheme g h))
  have hφ := D.projection.map.isClosedEmbedding
  rw [← projection_range D] at hs
  obtain ⟨c, hc, rfl⟩ := (comp_iff hφ.isInducing hφ.continuous s).1 hs
  have hd := dense_image_component (pullback.fst (generatorBase g) (generatorBase h)).isOpenMap hc
  rw [← Set.image_comp]
  have e : sqL P U X V Y ∘ D.projection.map =
      g.presentation.inclusion ∘ pullback.fst (generatorBase g) (generatorBase h) :=
    congrArg (fun f : _ ⟶ productScheme U X => (f : _ → _)) (projection_sqL D)
  rw [e, Set.image_comp, g.presentation.inclusion.isClosedEmbedding.closure_image_eq, hd,
    Set.image_univ, carrier_eq]

include D in
/- A component of the product of two generators is dense over the second one. -/
private lemma dense_sqR {s : Set (productScheme (P.obj U V) (P.obj X Y))}
    (hs : Comp (prodSet P (carrier g) (carrier h)) s) :
    closure (sqR P U X V Y '' s) = (carrier h) := by
  let _ := D.noetherian
  have : NoetherianSpace ↥(pullback (generatorBase g) (generatorBase h)) :=
    inferInstanceAs (NoetherianSpace ↥(externalScheme g h))
  have hφ := D.projection.map.isClosedEmbedding
  rw [← projection_range D] at hs
  obtain ⟨c, hc, rfl⟩ := (comp_iff hφ.isInducing hφ.continuous s).1 hs
  have hd := dense_image_component (pullback.snd (generatorBase g) (generatorBase h)).isOpenMap hc
  rw [← Set.image_comp]
  have e : sqR P U X V Y ∘ D.projection.map =
      h.presentation.inclusion ∘ pullback.snd (generatorBase g) (generatorBase h) :=
    congrArg (fun f : _ ⟶ productScheme V Y => (f : _ → _)) (projection_sqR D)
  rw [e, Set.image_comp, h.presentation.inclusion.isClosedEmbedding.closure_image_eq, hd,
    Set.image_univ, carrier_eq]

end BaseCase

section External
variable {U X V Y : SmoothScheme k} {A : Set (productScheme U X)} {B : Set (productScheme V Y)}
  (E : ExternalSystem P)

/- An irreducible subset of a product lies in the product of two components. -/
private lemma exists_comp_prod {a : Cycles U X} {b : Cycles V Y} (ha : IsFund a A) (hb : IsFund b B)
    {t : Set (productScheme (P.obj U V) (P.obj X Y))} (ht : IsIrreducible t)
    (htC : t ⊆ prodSet P A B) : ∃ (g : Generator U X) (h : Generator V Y),
      Comp A (carrier g) ∧ Comp B (carrier h) ∧
        t ⊆ prodSet P (carrier g) (carrier h) := by
  obtain ⟨s₁, hs₁, h₁⟩ := exists_comp (C := A)
    (ht.image (sqL P U X V Y) (sqL P U X V Y).continuous.continuousOn)
    (Set.image_subset_iff.2 fun x hx => (htC hx).1)
  obtain ⟨s₂, hs₂, h₂⟩ := exists_comp (C := B)
    (ht.image (sqR P U X V Y) (sqR P U X V Y).continuous.continuousOn)
    (Set.image_subset_iff.2 fun x hx => (htC hx).2)
  obtain ⟨g, rfl⟩ := ha.gen _ hs₁
  obtain ⟨h, rfl⟩ := hb.gen _ hs₂
  exact ⟨g, h, hs₁, hs₂, fun x hx => ⟨h₁ ⟨x, hx, rfl⟩, h₂ ⟨x, hx, rfl⟩⟩⟩

include E in
/- **The components of a product are the components of the products of two components.** -/
private lemma comp_prod_iff {a : Cycles U X} {b : Cycles V Y} (ha : IsFund a A) (hb : IsFund b B)
    (s : Set (productScheme (P.obj U V) (P.obj X Y))) :
    Comp (prodSet P A B) s ↔ ∃ (g : Generator U X) (h : Generator V Y),
      Comp A (carrier g) ∧ Comp B (carrier h) ∧
        Comp (prodSet P (carrier g) (carrier h)) s := by
  constructor
  · intro hs
    obtain ⟨g, h, hg, hh, hs'⟩ := exists_comp_prod ha hb hs.1.1 hs.1.2
    exact ⟨g, h, hg, hh, ⟨hs.1.1, hs'⟩, fun t ht hst => hs.2 ⟨ht.1, fun x hx =>
      ⟨hg.1.2 (ht.2 hx).1, hh.1.2 (ht.2 hx).2⟩⟩ hst⟩
  · rintro ⟨g, h, hg, hh, hs⟩
    refine ⟨⟨hs.1.1, fun x hx => ⟨hg.1.2 (hs.1.2 hx).1, hh.1.2 (hs.1.2 hx).2⟩⟩, fun t ht hst => ?_⟩
    obtain ⟨g', h', hg', hh', ht'⟩ := exists_comp_prod ha hb ht.1 ht.2
    have e₁ : carrier g = carrier g' := hg.eq_of_subset hg' (by
      rw [← dense_sqL (E.geometry U X V Y g h) hs]
      exact closure_minimal (Set.image_subset_iff.2 fun x hx =>
          (ht' (hst hx)).1) g'.support.isClosed)
    have e₂ : carrier h = carrier h' := hh.eq_of_subset hh' (by
      rw [← dense_sqR (E.geometry U X V Y g h) hs]
      exact closure_minimal (Set.image_subset_iff.2 fun x hx =>
          (ht' (hst hx)).2) h'.support.isClosed)
    rw [← e₁, ← e₂] at ht'
    exact hs.2 ⟨ht.1, ht'⟩ hst

/- **External products of fundamental cycles are fundamental cycles of products**, over a perfect
field. -/
theorem IsFund.external [PerfectField k] {a : Cycles U X} {b : Cycles V Y} (ha : IsFund a A)
    (hb : IsFund b B) : IsFund (externalCycles E a b) (prodSet P A B) := by
  classical
  refine ⟨(ha.closed.preimage (sqL P U X V Y).continuous).inter
    (hb.closed.preimage (sqR P U X V Y).continuous), fun e => ?_, fun s hs => ?_⟩
  · have hval : externalCycles E a b e = ∑ g ∈ a.support, ∑ h ∈ b.support,
        (a g * b h) * (E.geometry U X V Y g h).cycle e := by
      unfold externalCycles
      simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    have hc (g h) := (isFund_cycle (E.geometry U X V Y g h)).coeff e
    rw [hval]
    by_cases he : Comp (prodSet P A B) (carrier e)
    · rw [ite_eq_left he]
      obtain ⟨g, h, hg, hh, hs⟩ := (comp_prod_iff E ha hb _).1 he
      have ag : a g = 1 := by rw [ha.coeff, ite_eq_left hg]
      have bh : b h = 1 := by rw [hb.coeff, ite_eq_left hh]
      rw [Finset.sum_eq_single g, Finset.sum_eq_single h]
      · rw [ag, bh, hc, ite_eq_left hs, mul_one, mul_one]
      · intro h' _ hne
        rw [hc, ite_eq_right, mul_zero]
        intro hs'
        exact hne (generator_ext ((dense_sqR (E.geometry U X V Y g h') hs').symm.trans
          (dense_sqR (E.geometry U X V Y g h) hs)))
      · intro hn
        rw [Finsupp.notMem_support_iff.1 hn, mul_zero, zero_mul]
      · intro g' _ hne
        refine Finset.sum_eq_zero fun h' _ => ?_
        rw [hc, ite_eq_right, mul_zero]
        intro hs'
        exact hne (generator_ext ((dense_sqL (E.geometry U X V Y g' h') hs').symm.trans
          (dense_sqL (E.geometry U X V Y g h) hs)))
      · intro hn
        rw [Finsupp.notMem_support_iff] at hn
        exact absurd (ag.symm.trans hn) one_ne_zero
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun h hh => ?_
      rw [hc, ite_eq_right, mul_zero]
      intro hs
      refine he ((comp_prod_iff E ha hb _).2 ⟨g, h, ?_, ?_, hs⟩)
      · by_contra hn
        exact Finsupp.mem_support_iff.1 hg (by rw [ha.coeff, ite_eq_right hn])
      · by_contra hn
        exact Finsupp.mem_support_iff.1 hh (by rw [hb.coeff, ite_eq_right hn])
  · obtain ⟨g, h, -, -, hs'⟩ := (comp_prod_iff E ha hb _).1 hs
    exact (isFund_cycle (E.geometry U X V Y g h)).gen _ hs'

end External

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.GraphProducts
