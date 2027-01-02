/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.FundamentalCycle
public import MathlibExt.AlgebraicGeometry.MotivicFinitePowerCycles
import MathlibExt.AlgebraicGeometry.NisnevichResidueDegreeModels
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Composition with the graph of an isomorphism

Composition of a finite correspondence with the graph of an isomorphism transports its supports
(`compose_push`, `compose_pull`). The supports are computed directly, and two
generators, one inside the other, are equal (`generator_eq_of_subset`), so the composite of a
generator is a multiple of the transported generator, and the multiple is a unit. Its sign is
found by composing further with the map to the point: there the intersection multiplicities are
positive, since the graph of a map to the point is the whole product (`point_nonneg`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.GraphProducts
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry TopologicalSpace Topology
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels

section Residue
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] (x : X)

/- **Finite maps have finite residue field extensions.** -/
lemma residueDegree_pos : 0 < f.residueDegree x := by
  rw [Scheme.Hom.residueDegree_pos_iff]
  have hc : IsClosedImmersion (f.asFiberHom x) := by
    have h₁ : IsPreimmersion (f.asFiberHom x ≫ f.fiberι (f x)) := by
      rw [Scheme.Hom.asFiberHom_fiberι]
      infer_instance
    have h₂ : IsPreimmersion (f.asFiberHom x) := IsPreimmersion.of_comp _ (f.fiberι (f x))
    have h₃ : DiscreteTopology (f.fiber (f x)) := inferInstance
    exact IsClosedImmersion.of_isPreimmersion _ (isClosed_discrete _)
  have hf : IsFinite (Spec.map (f.residueFieldMap x)) := by
    rw [← Scheme.Hom.asFiberHom_fiberToSpecResidueField]
    infer_instance
  exact (IsFinite.SpecMap_iff _).1 hf

end Residue

variable {k : Type} [Field k]

section Incomparable
variable {S X : SmoothScheme k}

/- **Two generators, one inside the other, are equal**: both are finite over the source and cover a
connected component of it. -/
lemma generator_eq_of_subset {e e' : Generator S X} (h : carrier e ⊆ carrier e') : e = e' := by
  let p : productScheme S X ⟶ S.scheme.left := pullback.fst S.scheme.hom X.scheme.hom
  obtain ⟨u, hu⟩ := e.presentation.component
  obtain ⟨u', hu'⟩ := e'.presentation.component
  have r₁ : p '' carrier e = connectedComponent u := by
    rw [← hu, ← carrier_eq, ← Set.range_comp]
    rfl
  have r₂ : p '' carrier e' = connectedComponent u' := by
    rw [← hu', ← carrier_eq, ← Set.range_comp]
    rfl
  have hcc : connectedComponent u = connectedComponent u' := by
    refine (connectedComponent_eq ?_).symm
    rw [← r₂]
    exact Set.image_mono h (r₁.superset mem_connectedComponent)
  -- the generic points
  let η := (support_irreducible e).genericPoint
  let η' := (support_irreducible e').genericPoint
  have hη : IsGenericPoint η (carrier e) :=
    (support_irreducible e).isGenericPoint_genericPoint e.support.isClosed
  have hη' : IsGenericPoint η' (carrier e') :=
    (support_irreducible e').isGenericPoint_genericPoint e'.support.isClosed
  have g₁ := hη.image p.continuous
  have g₂ := hη'.image p.continuous
  rw [r₁, isClosed_connectedComponent.closure_eq] at g₁
  rw [r₂, isClosed_connectedComponent.closure_eq, ← hcc] at g₂
  have hp : p η = p η' := g₁.eq g₂
  -- in the finite scheme over the source
  let i := e'.presentation.inclusion
  have hm : η ∈ Set.range i := (carrier_eq e').superset (h hη.mem)
  have hm' : η' ∈ Set.range i := (carrier_eq e').superset hη'.mem
  obtain ⟨x, hx⟩ := hm
  obtain ⟨x', hx'⟩ := hm'
  have hs : x' ⤳ x := by
    rw [← i.isClosedEmbedding.isInducing.specializes_iff, hx, hx', specializes_iff_mem_closure,
      hη'.def]
    exact h hη.mem
  have hd := (i ≫ p).isDiscrete_preimage_singleton (p η)
  have := hd.to_subtype
  have hxx : x' = x := by
    let y : ((i ≫ p) ⁻¹' {p η} : Set _) := ⟨x, congrArg p hx⟩
    let y' : ((i ≫ p) ⁻¹' {p η} : Set _) := ⟨x', (congrArg p hx').trans hp.symm⟩
    have hy : y' ⤳ y := IsInducing.subtypeVal.specializes_iff.1 hs
    exact congrArg Subtype.val hy.eq
  apply generator_ext
  change carrier e = carrier e'
  rw [← hη.def, ← hη'.def, ← hx, ← hx', hxx]

end Incomparable

section Transport

/- A map of targets, on products with a source. -/
def mR (S : SmoothScheme k) {X X' : SmoothScheme k} (f : X ⟶ X') :
    productScheme S X ⟶ productScheme S X' :=
  pullback.map _ _ _ _ (𝟙 _) f.left (𝟙 _) (by simp)
    (by rw [Category.comp_id]; exact (Over.w f).symm)

/- A map of sources, on products with a target. -/
def mL {S S' : SmoothScheme k} (f : S' ⟶ S) (X : SmoothScheme k) :
    productScheme S' X ⟶ productScheme S X :=
  pullback.map _ _ _ _ f.left (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact (Over.w f).symm)
    (by simp)

variable {S S' X X' : SmoothScheme k}

lemma mR_fst (f : X ⟶ X') : mR S f ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

lemma mR_snd (f : X ⟶ X') : mR S f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f.left :=
  pullback.lift_snd _ _ _

lemma mL_fst (f : S' ⟶ S) : mL f X ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.left :=
  pullback.lift_fst _ _ _

lemma mL_snd (f : S' ⟶ S) : mL f X ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

lemma left_hom_inv (f : X ≅ X') : f.hom.left ≫ f.inv.left = 𝟙 _ :=
  congrArg (fun g : X ⟶ X => g.left) f.hom_inv_id

lemma left_inv_hom (f : X ≅ X') : f.inv.left ≫ f.hom.left = 𝟙 _ :=
  congrArg (fun g : X' ⟶ X' => g.left) f.inv_hom_id

/- An isomorphism of targets. -/
def eR (S : SmoothScheme k) (f : X ≅ X') : productScheme S X ≅ productScheme S X' where
  hom := mR S f.hom
  inv := mR S f.inv
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, mR_fst, mR_fst, Category.id_comp]
    · rw [Category.assoc, mR_snd, ← Category.assoc, mR_snd, Category.assoc, left_hom_inv,
        Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, mR_fst, mR_fst, Category.id_comp]
    · rw [Category.assoc, mR_snd, ← Category.assoc, mR_snd, Category.assoc, left_inv_hom,
        Category.comp_id, Category.id_comp]

/- An isomorphism of sources. -/
def eL (f : S' ≅ S) (X : SmoothScheme k) : productScheme S' X ≅ productScheme S X where
  hom := mL f.hom X
  inv := mL f.inv X
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, mL_fst, ← Category.assoc, mL_fst, Category.assoc, left_hom_inv,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, mL_snd, mL_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, mL_fst, ← Category.assoc, mL_fst, Category.assoc, left_inv_hom,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, mL_snd, mL_snd, Category.id_comp]

/- The range of a map followed by an isomorphism is the preimage under the inverse. -/
lemma range_comp_iso {Z Y Y' : Scheme.{0}} (i : Z ⟶ Y) (e : Y ≅ Y') :
    Set.range (i ≫ e.hom) = e.inv ⁻¹' Set.range i := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl

/- **A generator transported along an isomorphism of targets.** -/
def pushGen (f : X ≅ X') (g : Generator S X) : Generator S X' where
  support := ⟨mR S f.inv ⁻¹' carrier g, g.support.isClosed.preimage (mR S f.inv).continuous⟩
  represented := by
    have e₁ : (g.presentation.inclusion ≫ (eR S f).hom) ≫ pullback.fst _ _ =
        g.presentation.inclusion ≫ pullback.fst _ _ := by
      rw [Category.assoc]
      exact congrArg _ (mR_fst f.hom)
    refine ⟨{ scheme := g.presentation.scheme
              inclusion := g.presentation.inclusion ≫ (eR S f).hom
              finite := ?_
              support_eq := ?_
              component := ?_ }⟩
    · rw [e₁]
      infer_instance
    · rw [range_comp_iso, carrier_eq]
      rfl
    · rw [e₁]
      exact g.presentation.component

/- The underlying isomorphism of schemes, backwards. -/
def backIso (f : S' ≅ S) : S.scheme.left ≅ S'.scheme.left :=
  ⟨f.inv.left, f.hom.left, left_inv_hom f, left_hom_inv f⟩

/- **A generator transported along an isomorphism of sources.** -/
def pullGen (f : S' ≅ S) (g : Generator S X) : Generator S' X where
  support := ⟨mL f.hom X ⁻¹' carrier g, g.support.isClosed.preimage (mL f.hom X).continuous⟩
  represented := by
    have e₁ : (g.presentation.inclusion ≫ (eL f X).symm.hom) ≫ pullback.fst _ _ =
        (g.presentation.inclusion ≫ pullback.fst _ _) ≫ (backIso f).hom := by
      rw [Category.assoc, Category.assoc]
      exact congrArg _ (mL_fst f.inv)
    refine ⟨{ scheme := g.presentation.scheme
              inclusion := g.presentation.inclusion ≫ (eL f X).symm.hom
              finite := ?_
              support_eq := ?_
              component := ?_ }⟩
    · rw [e₁]
      infer_instance
    · rw [range_comp_iso, carrier_eq]
      rfl
    · obtain ⟨u, hu⟩ := g.presentation.component
      refine ⟨(backIso f).hom u, ?_⟩
      rw [e₁]
      have h := (backIso f).hom.homeomorph.image_connectedComponentIn (Set.mem_univ u)
      rw [connectedComponentIn_univ,
          Set.image_univ_of_surjective (backIso f).hom.homeomorph.surjective,
        connectedComponentIn_univ] at h
      refine Eq.trans ?_ h
      rw [← hu, ← Set.range_comp]
      rfl

private lemma pushGen_symm (f : X ≅ X') (g : Generator S X) : pushGen f.symm (pushGen f g) = g := by
  apply generator_ext
  change mR S f.hom ⁻¹' (mR S f.inv ⁻¹' carrier g) = carrier g
  rw [← Set.preimage_comp]
  have h : (mR S f.inv : _ → _) ∘ mR S f.hom = id := by
    funext t
    exact congrArg (fun φ : productScheme S X ⟶ productScheme S X => φ t) (eR S f).hom_inv_id
  rw [h, Set.preimage_id]

private lemma pullGen_symm (f : S' ≅ S) (g : Generator S X) : pullGen f.symm (pullGen f g) = g := by
  apply generator_ext
  change mL f.inv X ⁻¹' (mL f.hom X ⁻¹' carrier g) = carrier g
  rw [← Set.preimage_comp]
  have h : (mL f.hom X : _ → _) ∘ mL f.inv X = id := by
    funext t
    exact congrArg (fun φ : productScheme S X ⟶ productScheme S X => φ t) (eL f X).inv_hom_id
  rw [h, Set.preimage_id]

end Transport

section Supports
variable {S S' X X' : SmoothScheme k} (G : GraphSystem k)

/- On a piece of a graph the second coordinate is the map applied to the first. -/
lemma piece_snd (a : S ⟶ X) (z : irreducibleComponents S.scheme.left) :
    ((G.geometry S X a).image z).presentation.inclusion ≫ pullback.snd S.scheme.hom X.scheme.hom =
      ((G.geometry S X a).image z).presentation.inclusion ≫
        pullback.fst S.scheme.hom X.scheme.hom ≫ a.left := by
  refine (congrArg (· ≫ pullback.snd S.scheme.hom X.scheme.hom) (graph_piece G a z).2.2).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
  exact Category.assoc _ _ _

section General
variable {Y : SmoothScheme k} (g : Generator S X) (h : Generator X Y)

lemma left_first : leftInclusion (Y := Y) g ≫ pullback.fst _ _ =
    pullback.fst g.presentation.inclusion _ ≫ g.presentation.inclusion := pullback.condition.symm

lemma right_second : rightInclusion (U := S) h ≫ pullback.snd _ _ =
    pullback.fst h.presentation.inclusion _ ≫ h.presentation.inclusion := pullback.condition.symm

/- The middle coordinate, computed from the left and from the right. -/
lemma middle_eq : pullback.fst (leftInclusion (Y := Y) g) (rightInclusion (U := S) h) ≫
    pullback.fst g.presentation.inclusion _ ≫ g.presentation.inclusion ≫
      pullback.snd S.scheme.hom X.scheme.hom =
    pullback.snd (leftInclusion (Y := Y) g) (rightInclusion (U := S) h) ≫
      pullback.fst h.presentation.inclusion _ ≫ h.presentation.inclusion ≫
        pullback.fst X.scheme.hom Y.scheme.hom := by
  have h₁ := pullback.condition (f := leftInclusion (Y := Y) g) (g := rightInclusion (U := S) h)
  have h₂ := pullback.condition (f := pullback.snd S.scheme.hom X.scheme.hom)
    (g := pullback.fst X.scheme.hom Y.scheme.hom)
  rw [← Category.assoc (pullback.fst g.presentation.inclusion _), ← left_first, Category.assoc, h₂,
    ← Category.assoc (pullback.fst h.presentation.inclusion _), ← right_second, Category.assoc,
    ← Category.assoc, h₁, Category.assoc]

variable {g h} (D : CompositionProjection g h)

lemma projection_first : D.map ≫ pullback.fst S.scheme.hom Y.scheme.hom =
    pullback.fst (leftInclusion (Y := Y) g) (rightInclusion (U := S) h) ≫
      pullback.fst g.presentation.inclusion _ ≫ g.presentation.inclusion ≫
        pullback.fst S.scheme.hom X.scheme.hom := by
  rw [D.fst_eq, ← Category.assoc (leftInclusion g), left_first, Category.assoc]

lemma projection_second : D.map ≫ pullback.snd S.scheme.hom Y.scheme.hom =
    pullback.snd (leftInclusion (Y := Y) g) (rightInclusion (U := S) h) ≫
      pullback.fst h.presentation.inclusion _ ≫ h.presentation.inclusion ≫
        pullback.snd X.scheme.hom Y.scheme.hom := by
  rw [D.snd_eq, ← Category.assoc (rightInclusion h), right_second, Category.assoc]

end General

/- **Composition with the graph of an isomorphism on the right**, on supports. -/
private lemma image_push (f : X ≅ X') (g : Generator S X) (x₀ : irreducibleComponents X.scheme.left)
    (D : CompositionGeometry g ((G.geometry X X' f.hom).image x₀))
    (z : irreducibleComponents (compositionScheme g ((G.geometry X X' f.hom).image x₀))) :
    D.image z = pushGen f g := by
  have e : D.projection.map ≫ mR S f.inv = pullback.fst _ _ ≫
      pullback.fst g.presentation.inclusion _ ≫ g.presentation.inclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, mR_fst, projection_first, Category.assoc, Category.assoc]
    · rw [Category.assoc, mR_snd, ← Category.assoc, projection_second, piece_snd]
      simp only [Category.assoc]
      rw [left_hom_inv, Category.comp_id, middle_eq]
  apply generator_eq_of_subset
  rw [show carrier (D.image z) = _ from D.image_eq z]
  refine closure_minimal (Set.singleton_subset_iff.2 ?_) (pushGen f g).support.isClosed
  change mR S f.inv (D.projection.map _) ∈ carrier g
  rw [← Scheme.Hom.comp_apply, e, ← carrier_eq]
  exact ⟨_, rfl⟩

/- **Composition with the graph of an isomorphism on the left**, on supports. -/
private lemma image_pull (f : S' ≅ S) (g : Generator S X) (u₀ : irreducibleComponents
    S'.scheme.left)
    (D : CompositionGeometry ((G.geometry S' S f.hom).image u₀) g)
    (z : irreducibleComponents (compositionScheme ((G.geometry S' S f.hom).image u₀) g)) :
    D.image z = pullGen f g := by
  have e : D.projection.map ≫ mL f.hom X = pullback.snd _ _ ≫
      pullback.fst g.presentation.inclusion _ ≫ g.presentation.inclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, mL_fst, ← Category.assoc, projection_first]
      simp only [Category.assoc]
      rw [← middle_eq, piece_snd]
    · rw [Category.assoc, mL_snd, projection_second, Category.assoc, Category.assoc]
  apply generator_eq_of_subset
  rw [show carrier (D.image z) = _ from D.image_eq z]
  refine closure_minimal (Set.singleton_subset_iff.2 ?_) (pullGen f g).support.isClosed
  change mL f.hom X (D.projection.map _) ∈ carrier g
  rw [← Scheme.Hom.comp_apply, e, ← carrier_eq]
  exact ⟨_, rfl⟩

end Supports

section Bilinear
variable {D : CompositionSystem k} {G : GraphSystem k} [CorrespondenceLaws D G]
  {S X Y : SmoothScheme k}

lemma compose_generators (g : Generator S X) (h : Generator X Y) :
    composeCycles D (generatorCycle g) (generatorCycle h) = (D.geometry S X Y g h).cycle := by
  unfold composeCycles generatorCycle
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_mul, one_smul]

variable (D G) in
/- Composition on the right as an additive map. -/
def compHom (b : Cycles X Y) : Cycles S X →+ Cycles S Y :=
  AddMonoidHom.mk' (fun a => composeCycles D a b)
    fun a a' => CorrespondenceLaws.add_left (D := D) (G := G) _ _ _ a a' b

variable (D G) in
/- Composition on the left as an additive map. -/
def homComp (a : Cycles S X) : Cycles X Y →+ Cycles S Y :=
  AddMonoidHom.mk' (fun b => composeCycles D a b)
    fun b b' => CorrespondenceLaws.add_right (D := D) (G := G) _ _ _ a b b'

end Bilinear

section Tor
open MonoidalCategory

/- A ring that is isomorphic to the base ring is free of rank one over it. -/
def ringModuleIso {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Bijective f) :
    𝟙_ (ModuleCat.{0} R) ≅ ringModule f := by
  letI := Module.compHom S f
  exact (LinearEquiv.ofBijective
    { toFun := f, map_add' := f.map_add, map_smul' := fun r x => f.map_mul r x } hf).toModuleIso

private lemma ringModule_nontrivial {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+*
    S) :
    Nontrivial (ringModule f) := inferInstanceAs (Nontrivial S)

variable {A Z W : Scheme.{0}} (i : Z ⟶ A) (j : W ⟶ A) [IsOpenImmersion j]
  (t : intersectionScheme i j)

lemma right_bijective : Function.Bijective
    ((eqToHom (congrArg A.presheaf.stalk (intersectionPointEq i j t))) ≫
      j.stalkMap (pullback.snd i j t)).hom :=
  ConcreteCategory.bijective_of_isIso _

/- **The higher local Tor vanish if one of the two is an open subscheme.** -/
lemma tor_succ (n : ℕ) : IsZero (intersectionTor i j t (n + 1)) := by
  have : Projective (𝟙_ (ModuleCat.{0} (intersectionRing i j t))) :=
    (IsProjective.iff_projective _).1
        (inferInstanceAs (Module.Projective _ (intersectionRing i j t)))
  have : Projective (intersectionRight i j t) :=
    Projective.of_iso (ringModuleIso _ (right_bijective i j t)) this
  exact isZero_Tor_succ_of_projective _ _ _ n

/- The zeroth local Tor is not zero. -/
private lemma tor_zero : Nontrivial (intersectionTor i j t 0) := by
  let L := intersectionLeft i j t
  let F := (tensoringLeft (ModuleCat.{0} (intersectionRing i j t))).obj L
  let e : L ≅ intersectionTor i j t 0 := (ρ_ L).symm ≪≫
    F.mapIso (ringModuleIso _ (right_bijective i j t)) ≪≫ (F.leftDerivedZeroIsoSelf.app _).symm
  have : Nontrivial L := ringModule_nontrivial _
  exact (ConcreteCategory.bijective_of_isIso e.hom).injective.nontrivial

/- **The intersection multiplicity with an open subscheme is positive.** -/
private lemma euler_pos (D : LocalTorBounds i j t) : 0 < D.euler := by
  have h₀ := tor_zero i j t
  have hb : 0 < D.bound := by
    by_contra hb
    have hz := D.vanishes 0 (by omega)
    exact not_subsingleton _ (ModuleCat.subsingleton_of_isZero hz)
  unfold LocalTorBounds.euler
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul]
    have h₁ := D.finite 0
    have h₂ : Module.length (intersectionRing i j t) (intersectionTor i j t 0) ≠ 0 := by
      rw [Ne, Module.length_eq_zero_iff]
      exact not_subsingleton _
    exact_mod_cast Nat.pos_of_ne_zero fun h => (ENat.toNat_eq_zero.1 h).elim h₂ h₁
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have := ModuleCat.subsingleton_of_isZero (tor_succ i j t m)
    rw [show Module.length (intersectionRing i j t) (intersectionTor i j t (m + 1)) = 0 from
      Module.length_eq_zero_iff.2 this]
    simp
  · intro h
    exact absurd (Finset.mem_range.2 hb) h

end Tor

lemma graph_sum (G : GraphSystem k) {X Y : SmoothScheme k} (f : X ⟶ Y) :
    ∃ _ : Fintype (irreducibleComponents X.scheme.left),
      graphCycle G f = ∑ z, generatorCycle ((G.geometry X Y f).image z) := ⟨_, rfl⟩

lemma cycle_sum {S X Y : SmoothScheme k} {g : Generator S X} {h : Generator X Y}
    (D : CompositionGeometry g h) : ∃ _ : Fintype (irreducibleComponents (compositionScheme g h)),
      D.cycle = ∑ z, ((D.tor z).euler * (D.projection.map.residueDegree z.2.1.genericPoint : ℤ)) •
        generatorCycle (D.image z) := ⟨_, rfl⟩

section Point
variable {P : SmoothProductSystem k} (G : GraphSystem k) {S X : SmoothScheme k}
  (t : X ⟶ P.unit) (x₀ : irreducibleComponents X.scheme.left)

/- The graph of a map to the point is open in the product. -/
instance piece_open :
    IsOpenImmersion ((G.geometry X P.unit t).image x₀).presentation.inclusion := by
  have h₀ : IsIso P.unit.scheme.hom := by rw [P.unit_base]; infer_instance
  have h₁ := (graph_piece G t x₀).1
  have e : ((G.geometry X P.unit t).image x₀).presentation.inclusion =
      (((G.geometry X P.unit t).image x₀).presentation.inclusion ≫
        pullback.fst X.scheme.hom P.unit.scheme.hom) ≫
          inv (pullback.fst X.scheme.hom P.unit.scheme.hom) := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

instance piece_right_open :
    IsOpenImmersion (rightInclusion (U := S) ((G.geometry X P.unit t).image x₀)) :=
  inferInstanceAs (IsOpenImmersion (pullback.snd _ _))

variable {g : Generator S X} (D : CompositionGeometry g ((G.geometry X P.unit t).image x₀))

private lemma coeff_pos (z : irreducibleComponents (compositionScheme g ((G.geometry X P.unit
    t).image x₀))) :
    0 < (D.tor z).euler * (D.projection.map.residueDegree z.2.1.genericPoint : ℤ) :=
  mul_pos (euler_pos _ _ _ (D.tor z)) (Int.natCast_pos.2 (residueDegree_pos _ _))

private lemma cycle_nonneg (e : Generator S P.unit) : 0 ≤ D.cycle e := by
  obtain ⟨_, h⟩ := cycle_sum D
  rw [h, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun z _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine mul_nonneg (coeff_pos G t x₀ D z).le ?_
  classical
  rw [generatorCycle, Finsupp.single_apply]
  split_ifs <;> simp

private lemma cycle_pos (z : irreducibleComponents (compositionScheme g ((G.geometry X P.unit
    t).image x₀))) :
    0 < D.cycle (D.image z) := by
  obtain ⟨_, h⟩ := cycle_sum D
  rw [h, Finsupp.finsetSum_apply]
  classical
  refine Finset.sum_pos' (fun w _ => ?_) ⟨z, Finset.mem_univ _, ?_⟩
  · rw [Finsupp.smul_apply, smul_eq_mul]
    refine mul_nonneg (coeff_pos G t x₀ D w).le ?_
    rw [generatorCycle, Finsupp.single_apply]
    split_ifs <;> simp
  · rw [Finsupp.smul_apply, smul_eq_mul, generatorCycle, Finsupp.single_eq_same, mul_one]
    exact coeff_pos G t x₀ D z

variable (g) in
/- Some piece of the graph meets the generator. -/
lemma exists_component : ∃ x₀ : irreducibleComponents X.scheme.left,
    Nonempty (compositionScheme g ((G.geometry X P.unit t).image x₀)) := by
  obtain ⟨w⟩ : Nonempty g.presentation.scheme := inferInstance
  let a := g.presentation.inclusion w
  let x := pullback.snd S.scheme.hom X.scheme.hom a
  let x₀ : irreducibleComponents X.scheme.left :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let h := (G.geometry X P.unit t).image x₀
  obtain ⟨b, hb⟩ : x ∈ Set.range (h.presentation.inclusion ≫
      pullback.fst X.scheme.hom P.unit.scheme.hom) :=
    (graph_piece G t x₀).2.1.superset mem_irreducibleComponent
  obtain ⟨τ, h₁, h₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := pullback.snd S.scheme.hom X.scheme.hom)
    (g := pullback.fst X.scheme.hom P.unit.scheme.hom) a (h.presentation.inclusion b) hb.symm
  obtain ⟨p, -, hp⟩ := Scheme.Pullback.exists_preimage_pullback (f := g.presentation.inclusion)
    (g := pullback.fst (pullback.snd S.scheme.hom X.scheme.hom)
      (pullback.fst X.scheme.hom P.unit.scheme.hom)) w τ h₁.symm
  obtain ⟨q, -, hq⟩ := Scheme.Pullback.exists_preimage_pullback (f := h.presentation.inclusion)
    (g := pullback.snd (pullback.snd S.scheme.hom X.scheme.hom)
      (pullback.fst X.scheme.hom P.unit.scheme.hom)) b τ h₂.symm
  obtain ⟨c, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := leftInclusion g)
    (g := rightInclusion h) p q (hp.trans hq.symm)
  exact ⟨x₀, ⟨c⟩⟩

variable {D₀ : CompositionSystem k} [CorrespondenceLaws D₀ G]

variable (D₀) in
lemma point_eq (g : Generator S X) : ∃ _ : Fintype (irreducibleComponents X.scheme.left),
    composeCycles D₀ (generatorCycle g) (graphCycle G t) =
      ∑ z, (D₀.geometry S X P.unit g ((G.geometry X P.unit t).image z)).cycle := by
  obtain ⟨i, h⟩ := graph_sum G t
  refine ⟨i, ?_⟩
  rw [h]
  refine (map_sum (homComp D₀ G (generatorCycle g)) _ _).trans (Finset.sum_congr rfl fun z _ => ?_)
  exact compose_generators _ _

variable (D₀) in
/- **The degree of a generator over the source is not negative.** -/
private lemma point_nonneg (g : Generator S X) (e : Generator S P.unit) :
    0 ≤ composeCycles D₀ (generatorCycle g) (graphCycle G t) e := by
  obtain ⟨_, h⟩ := point_eq G t D₀ g
  rw [h, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun z _ => cycle_nonneg G t z _ e

variable (D₀) in
/- **The degree of a generator over the source is not zero.** -/
private lemma point_ne_zero (g : Generator S X) :
    composeCycles D₀ (generatorCycle g) (graphCycle G t) ≠ 0 := by
  obtain ⟨x₀, ⟨c⟩⟩ := exists_component G t g
  let D := D₀.geometry S X P.unit g ((G.geometry X P.unit t).image x₀)
  let z : irreducibleComponents (compositionScheme g ((G.geometry X P.unit t).image x₀)) :=
    ⟨irreducibleComponent c, irreducibleComponent_mem_irreducibleComponents c⟩
  obtain ⟨_, h⟩ := point_eq G t D₀ g
  intro h₀
  have h₁ : 0 < composeCycles D₀ (generatorCycle g) (graphCycle G t) (D.image z) := by
    rw [h, Finsupp.finsetSum_apply]
    exact Finset.sum_pos' (fun w _ => cycle_nonneg G t w _ _)
      ⟨x₀, Finset.mem_univ _, cycle_pos G t x₀ D z⟩
  rw [h₀] at h₁
  exact lt_irrefl _ h₁

end Point

section Signs
variable (P : SmoothProductSystem k) (D₀ : CompositionSystem k) (G : GraphSystem k)
  [CorrespondenceLaws D₀ G] {S S' X X' : SmoothScheme k}

/- A sum of multiples of one generator. -/
lemma cycle_multiple {Y : SmoothScheme k} {g : Generator S X} {h : Generator X Y}
    (D : CompositionGeometry g h) (e : Generator S Y) (he : ∀ z, D.image z = e) :
    ∃ n : ℤ, D.cycle = n • generatorCycle e := by
  obtain ⟨_, hD⟩ := cycle_sum D
  refine ⟨∑ z, (D.tor z).euler * (D.projection.map.residueDegree z.2.1.genericPoint : ℤ),
    hD.trans ?_⟩
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun z _ => by rw [he z]

private lemma push_multiple (f : X ≅ X') (g : Generator S X) : ∃ n : ℤ,
    composeCycles D₀ (generatorCycle g) (graphCycle G f.hom) =
        n • generatorCycle (pushGen f g) := by
  obtain ⟨_, h⟩ := graph_sum G f.hom
  choose n hn using fun z => cycle_multiple (D₀.geometry S X X' g ((G.geometry X X' f.hom).image z))
    (pushGen f g) (image_push G f g z _)
  refine ⟨∑ z, n z, ?_⟩
  rw [h, Finset.sum_smul]
  refine (map_sum (homComp D₀ G (generatorCycle g)) _ _).trans (Finset.sum_congr rfl fun z _ => ?_)
  exact (compose_generators _ _).trans (hn z)

private lemma pull_multiple (f : S' ≅ S) (g : Generator S X) : ∃ n : ℤ,
    composeCycles D₀ (graphCycle G f.hom) (generatorCycle g) =
        n • generatorCycle (pullGen f g) := by
  obtain ⟨_, h⟩ := graph_sum G f.hom
  choose n hn using fun z => cycle_multiple (D₀.geometry S' S X ((G.geometry S' S f.hom).image z) g)
    (pullGen f g) (image_pull G f g z _)
  refine ⟨∑ z, n z, ?_⟩
  rw [h, Finset.sum_smul]
  refine (map_sum (compHom D₀ G (generatorCycle g)) _ _).trans (Finset.sum_congr rfl fun z _ => ?_)
  exact (compose_generators _ _).trans (hn z)

include G in
lemma smul_compose {Y : SmoothScheme k} (n : ℤ) (a : Cycles S X) (b : Cycles X Y) :
    composeCycles D₀ (n • a) b = n • composeCycles D₀ a b := map_zsmul (compHom D₀ G b) n a

include G in
private lemma compose_smul {Y : SmoothScheme k} (n : ℤ) (a : Cycles S X) (b : Cycles X Y) :
    composeCycles D₀ a (n • b) = n • composeCycles D₀ a b := map_zsmul (homComp D₀ G a) n b

/- Two cycles that are not negative and are opposite are zero. -/
private lemma eq_zero_of_neg {Y : SmoothScheme k} {a b : Cycles S Y} (ha : ∀ e, 0 ≤ a e) (hb : ∀ e,
    0 ≤ b e)
    (h : a = (-1 : ℤ) • b) : a = 0 := by
  ext e
  have h₁ : a e = -b e := by rw [h, Finsupp.smul_apply, smul_eq_mul, neg_one_mul]
  have := ha e
  have := hb e
  rw [Finsupp.zero_apply]
  omega

private lemma generatorCycle_ne {Y : SmoothScheme k} {n : ℤ} {g : Generator S Y}
    (h : generatorCycle g = n • generatorCycle g) : n = 1 := by
  have := DFunLike.congr_fun h g
  rw [Finsupp.smul_apply, generatorCycle, Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
  exact this.symm

include P in
/- **Composition of a generator with the graph of an isomorphism of targets.** -/
private theorem compose_push (f : X ≅ X') (g : Generator S X) :
    composeCycles D₀ (generatorCycle g) (graphCycle G f.hom) = generatorCycle (pushGen f g) := by
  obtain ⟨n, hn⟩ := push_multiple D₀ G f g
  obtain ⟨n', hn'⟩ := push_multiple D₀ G f.symm (pushGen f g)
  rw [pushGen_symm] at hn'
  have h₁ : n * n' = 1 := by
    apply generatorCycle_ne (g := g)
    have h := CorrespondenceLaws.assoc (D := D₀) (G := G) _ _ _ _ (generatorCycle g)
      (graphCycle G f.hom) (graphCycle G f.symm.hom)
    rw [hn, smul_compose D₀ G, hn', smul_smul, ← CorrespondenceLaws.graph_comp (D := D₀) (G := G),
      show f.hom ≫ f.symm.hom = 𝟙 _ from f.hom_inv_id,
      CorrespondenceLaws.right_unit (D := D₀) (G := G)] at h
    exact h.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h₁ with rfl | rfl
  · rw [hn, one_smul]
  · exfalso
    let t := MotivicFinitePowerCycles.unitMap P X
    refine point_ne_zero G t D₀ g (eq_zero_of_neg (point_nonneg G t D₀ g)
      (point_nonneg G (f.inv ≫ t) D₀ (pushGen f g)) ?_)
    rw [← smul_compose D₀ G, ← hn, CorrespondenceLaws.assoc (D := D₀) (G := G),
      ← CorrespondenceLaws.graph_comp (D := D₀) (G := G), Iso.hom_inv_id_assoc]

/- A generator over the point is a piece of the graph of the map to the point. -/
private lemma exists_piece (t : S ⟶ P.unit) (e : Generator S P.unit) :
    ∃ u₀, (G.geometry S P.unit t).image u₀ = e := by
  have h₀ : IsIso P.unit.scheme.hom := by rw [P.unit_base]; infer_instance
  let p : productScheme S P.unit ⟶ S.scheme.left := pullback.fst S.scheme.hom P.unit.scheme.hom
  have hp : IsIso p := inferInstanceAs (IsIso (pullback.fst _ _))
  have h₁ : graphMap t ≫ p = 𝟙 _ := pullback.lift_fst _ _ _
  have h₂ : p ≫ graphMap t = 𝟙 _ := by
    rw [← cancel_mono p, Category.assoc, h₁, Category.comp_id, Category.id_comp]
  obtain ⟨u, hu, hsu⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    ((support_irreducible e).image p p.continuous.continuousOn)
  refine ⟨⟨u, hu⟩, (generator_eq_of_subset ?_).symm⟩
  have hg := hu.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hu)
  rw [show carrier ((G.geometry S P.unit t).image ⟨u, hu⟩) = _ from
    (G.geometry S P.unit t).image_eq ⟨u, hu⟩]
  intro y hy
  have h₃ : graphMap t (p y) = y := by
    rw [← Scheme.Hom.comp_apply, h₂]
    rfl
  have h₄ : p y ∈ closure {hu.1.genericPoint} := by
    rw [hg.def]
    exact hsu ⟨y, hy, rfl⟩
  have h₅ := image_closure_subset_closure_image (graphMap t).continuous ⟨p y, h₄, h₃⟩
  rwa [Set.image_singleton] at h₅

/- Composition with a graph on the left keeps cycles over the point that are not negative. -/
private lemma graph_compose_nonneg (f : S' ⟶ S) (N : Cycles S P.unit) (hN : ∀ e, 0 ≤ N e)
    (e : Generator S' P.unit) : 0 ≤ composeCycles D₀ (graphCycle G f) N e := by
  have h₁ (e' : Generator S P.unit) :
      0 ≤ composeCycles D₀ (graphCycle G f) (generatorCycle e') e := by
    obtain ⟨u₀, rfl⟩ := exists_piece P G (MotivicFinitePowerCycles.unitMap P S) e'
    obtain ⟨_, h⟩ := graph_sum G f
    have h' : composeCycles D₀ (graphCycle G f)
        (generatorCycle ((G.geometry S P.unit (MotivicFinitePowerCycles.unitMap P S)).image u₀)) =
        ∑ z, (D₀.geometry S' S P.unit ((G.geometry S' S f).image z)
          ((G.geometry S P.unit (MotivicFinitePowerCycles.unitMap P S)).image u₀)).cycle := by
      rw [h]
      refine (map_sum (compHom D₀ G (generatorCycle _)) _ _).trans
        (Finset.sum_congr rfl fun z _ => ?_)
      exact compose_generators _ _
    rw [h', Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun z _ => cycle_nonneg G _ u₀ _ e
  have h₂ : N = ∑ e' ∈ N.support, N e' • generatorCycle e' := by
    conv_lhs => rw [← Finsupp.sum_single N]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [generatorCycle, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h₃ : composeCycles D₀ (graphCycle G f) N =
      ∑ e' ∈ N.support, N e' • composeCycles D₀ (graphCycle G f) (generatorCycle e') := by
    conv_lhs => rw [h₂]
    refine (map_sum (homComp D₀ G (graphCycle G f)) _ _).trans (Finset.sum_congr rfl fun e' _ => ?_)
    exact map_zsmul (homComp D₀ G (graphCycle G f)) _ _
  rw [h₃, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun e' _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (hN e') (h₁ e')

include P in
/- **Composition of a generator with the graph of an isomorphism of sources.** -/
private theorem compose_pull (f : S' ≅ S) (g : Generator S X) :
    composeCycles D₀ (graphCycle G f.hom) (generatorCycle g) = generatorCycle (pullGen f g) := by
  obtain ⟨n, hn⟩ := pull_multiple D₀ G f g
  obtain ⟨n', hn'⟩ := pull_multiple D₀ G f.symm (pullGen f g)
  rw [pullGen_symm] at hn'
  have h₁ : n * n' = 1 := by
    apply generatorCycle_ne (g := g)
    have h := CorrespondenceLaws.assoc (D := D₀) (G := G) _ _ _ _ (graphCycle G f.symm.hom)
      (graphCycle G f.hom) (generatorCycle g)
    rw [hn, compose_smul D₀ G, hn', smul_smul, ← CorrespondenceLaws.graph_comp (D := D₀) (G := G),
      show f.symm.hom ≫ f.hom = 𝟙 _ from f.inv_hom_id,
      CorrespondenceLaws.left_unit (D := D₀) (G := G)] at h
    exact h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h₁ with rfl | rfl
  · rw [hn, one_smul]
  · exfalso
    let t := MotivicFinitePowerCycles.unitMap P X
    have h₂ : composeCycles D₀ (graphCycle G f.hom)
        (composeCycles D₀ (generatorCycle g) (graphCycle G t)) =
          (-1 : ℤ) • composeCycles D₀ (generatorCycle (pullGen f g)) (graphCycle G t) := by
      rw [← smul_compose D₀ G, ← hn, CorrespondenceLaws.assoc (D := D₀) (G := G)]
    have h₃ := eq_zero_of_neg (graph_compose_nonneg P D₀ G f.hom _ (point_nonneg G t D₀ g))
      (point_nonneg G t D₀ (pullGen f g)) h₂
    refine point_ne_zero G t D₀ (pullGen f g) ?_
    rw [h₃] at h₂
    have h₄ := congrArg (fun a => (-1 : ℤ) • a) h₂
    simp only [smul_zero, smul_smul] at h₄
    rw [show (-1 : ℤ) * -1 = 1 by norm_num, one_smul] at h₄
    exact h₄.symm

end Signs

section Homeo
variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']

private lemma comp_preimage_of (ψ : T' ≃ₜ T) {A s : Set T} (h : Comp A s) :
    Comp (ψ ⁻¹' A) (ψ ⁻¹' s) := by
  have hr {t : Set T} : t ⊆ Set.range ψ := fun x _ => ψ.surjective x
  refine ⟨⟨irreducible_preimage ψ.isInducing h.1.1 hr, Set.preimage_mono h.1.2⟩, fun t ht hst => ?_⟩
  have h₁ : s ⊆ ψ '' t := by
    rw [← Set.image_preimage_eq_of_subset (f := ψ) (s := s) hr]
    exact Set.image_mono hst
  exact Set.image_subset_iff.1 (h.2 ⟨ht.1.image ψ ψ.continuous.continuousOn,
    Set.image_subset_iff.2 ht.2⟩ h₁)

/- A homeomorphism transports components. -/
lemma comp_preimage_iff (ψ : T' ≃ₜ T) {A s : Set T} : Comp (ψ ⁻¹' A) (ψ ⁻¹' s) ↔ Comp A s := by
  refine ⟨fun h => ?_, comp_preimage_of ψ⟩
  have h' := comp_preimage_of ψ.symm h
  rwa [← Set.preimage_comp, ← Set.preimage_comp, ψ.self_comp_symm, Set.preimage_id,
    Set.preimage_id] at h'

end Homeo

section Fund
variable (P : SmoothProductSystem k) (D₀ : CompositionSystem k) (G : GraphSystem k)
  [CorrespondenceLaws D₀ G] {S S' X X' Y Y' : SmoothScheme k}

/- **Transport of fundamental cycles**: an additive map that permutes generators along a
homeomorphism of products takes fundamental cycles to fundamental cycles. -/
lemma IsFund.transport (φ : Cycles S X →+ Cycles S' X') (τ : Generator S X → Generator S' X')
    (hφ : ∀ g, φ (generatorCycle g) = generatorCycle (τ g)) (hτ : Function.Bijective τ)
    (ψ : productScheme S' X' ≃ₜ productScheme S X) (hψ : ∀ g, carrier (τ g) = ψ ⁻¹' carrier g)
    {a : Cycles S X} {A : Set (productScheme S X)} (ha : IsFund a A) : IsFund (φ a) (ψ ⁻¹' A) := by
  classical
  have h₁ : φ = Finsupp.mapDomain.addMonoidHom τ := by
    refine Finsupp.addHom_ext fun g n => ?_
    have e : Finsupp.single g n = n • generatorCycle g := by
      rw [generatorCycle, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_zsmul, map_zsmul, hφ]
    congr 1
    exact (Finsupp.mapDomain_single).symm
  refine ⟨ha.closed.preimage ψ.continuous, fun e => ?_, fun s hs => ?_⟩
  · obtain ⟨g, rfl⟩ := hτ.2 e
    have h₂ : φ a (τ g) = a g := by
      rw [h₁]
      exact Finsupp.mapDomain_apply_of_injective hτ.1 a g
    rw [h₂, ha.coeff, hψ]
    simp only [comp_preimage_iff]
  · have e : ψ ⁻¹' (ψ '' s) = s := Set.preimage_image_eq _ ψ.injective
    rw [← e, comp_preimage_iff] at hs
    obtain ⟨g, hg⟩ := ha.gen _ hs
    exact ⟨τ g, (hψ g).trans ((congrArg (ψ ⁻¹' ·) hg).trans e)⟩

include P in
/- **Composition with the graph of an isomorphism of targets**, on fundamental cycles. -/
theorem IsFund.push (f : X ≅ X') {a : Cycles S X} {A : Set (productScheme S X)} (ha : IsFund a A) :
    IsFund (composeCycles D₀ a (graphCycle G f.hom)) (mR S f.inv ⁻¹' A) :=
  ha.transport (compHom D₀ G (graphCycle G f.hom)) (pushGen f) (compose_push P D₀ G f)
    ⟨fun g g' h => by rw [← pushGen_symm f g, h, pushGen_symm f g'],
      fun g => ⟨pushGen f.symm g, pushGen_symm f.symm g⟩⟩
    (Scheme.homeoOfIso (eR S f)).symm fun _ => rfl

include P in
/- **Composition with the graph of an isomorphism of sources**, on fundamental cycles. -/
theorem IsFund.pull (f : S' ≅ S) {a : Cycles S X} {A : Set (productScheme S X)} (ha : IsFund a A) :
    IsFund (composeCycles D₀ (graphCycle G f.hom) a) (mL f.hom X ⁻¹' A) :=
  ha.transport (homComp D₀ G (graphCycle G f.hom)) (pullGen f) (compose_pull P D₀ G f)
    ⟨fun g g' h => by rw [← pullGen_symm f g, h, pullGen_symm f g'],
      fun g => ⟨pullGen f.symm g, pullGen_symm f.symm g⟩⟩
    (Scheme.homeoOfIso (eL f X)) fun _ => rfl

end Fund

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.GraphProducts
