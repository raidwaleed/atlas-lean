/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.AnalyticMeromorphicCoordinates
import MathlibExt.AlgebraicGeometry.AnalyticAdicDiamondification
import MathlibExt.RingTheory.Smooth.TatePoints

/-!
# Functions on analytic spaces and the tests that trivialize a torsor

Let `G` be a nontrivial smooth affine group scheme with geometrically connected fibre over a field
`E`, whose points satisfy descent on the étale sites of `E`-spaces and whose torsors are preserved
by pullback.

* `section_eq_zero_of_torsor_tests`: a global function on an `E`-space `W` is zero if it restricts
  to zero on every test `T → W` over which a given `G`-bundle on `W` has a section.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticTorsorDetection

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite Topology
open _root_.AlgebraicGeometry
open _root_.MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open AnalyticTateAdicModels AnalyticAdicDiamondification AnalyticGroupTorsorSites
open AnalyticBundlePrestackModels AnalyticMeromorphicCoordinates
open scoped MonObj

/-! ### Points of an affine group over a ring -/

section AffineGroup

variable {E : Type} [Field E] {G : Over (Spec (.of E))} [IsAffine G.left]

variable (G) in
private def scalars : CommRingCat.of E ⟶ Γ(G.left, ⊤) :=
  Spec.preimage (G.left.isoSpec.inv ≫ G.hom)

variable [GrpObj G]

variable (G) in
private def counit : Γ(G.left, ⊤) ⟶ .of E :=
  Spec.preimage ((1 : Over.mk (Spec.map (𝟙 (.of E))) ⟶ G).left ≫ G.left.isoSpec.hom)

/-- For an affine group scheme `G` over a field `E`, the counit retracts the scalar map. -/
private theorem scalars_counit : scalars G ≫ counit G = 𝟙 _ := by
  apply Spec.map_injective
  rw [Spec.map_comp, scalars, counit, Spec.map_preimage, Spec.map_preimage, Category.assoc,
    Iso.hom_inv_id_assoc, Over.w]
  rfl

private theorem subsingleton_points (h : RingHom.ker (counit G).hom = ⊥)
    (X : Over (Spec (.of E))) : Subsingleton (X ⟶ G) := by
  have hid : counit G ≫ scalars G = 𝟙 _ := by
    ext o
    apply (RingHom.injective_iff_ker_eq_bot _).2 h
    exact congrArg (fun k ↦ k (counit G o)) (scalars_counit (G := G))
  have h₁ : G.hom ≫ Spec.map (counit G) = G.left.isoSpec.hom := by
    rw [← Iso.inv_comp_eq_id, ← Category.assoc, ← Spec.map_preimage (G.left.isoSpec.inv ≫ G.hom),
      ← Spec.map_comp]
    exact (congrArg Spec.map hid).trans (Spec.map_id _)
  refine ⟨fun g g' ↦ Over.OverMorphism.ext ?_⟩
  rw [← cancel_mono G.left.isoSpec.hom, ← h₁, ← Category.assoc, ← Category.assoc, Over.w, Over.w]

private theorem isBounded_definition {B : Type} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] (D : PairOfDefinition B) (U : Set B) (hU : U ∈ 𝓝 (0 : B)) :
    ∃ V ∈ 𝓝 (0 : B), ∀ v ∈ V, ∀ b ∈ D.ring, v * b ∈ U := by
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.1 D.adic
  obtain ⟨k, hk⟩ := hbasis (Subtype.val ⁻¹' U)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  refine ⟨Subtype.val '' ((D.ideal ^ k : Ideal D.ring) : Set D.ring),
    (D.open_ring.isOpenMap_subtype_val _ (hopen k)).mem_nhds ⟨0, (D.ideal ^ k).zero_mem, rfl⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ b hb
  exact hk ((D.ideal ^ k).mul_mem_right ⟨b, hb⟩ hc)

/-- Let `G` be a smooth affine group scheme with geometrically connected fibre over a field `E`
and nonzero counit kernel. For a Tate pair `Q` at `p`, a ring map `σ` from `E` to its ring and a
nonzero ideal `K` of that ring, two distinct maps from the coordinate ring of `G` to the ring of
`Q` extend `σ` and agree modulo `K`. -/
private theorem exists_congruent_maps [Smooth G.hom] [GeometricallyConnected G.hom]
    (hG : RingHom.ker (counit G).hom ≠ ⊥) {p : ℕ} (Q : TatePair p) (σ : CommRingCat.of E ⟶ Q.ring)
    (K : Ideal Q.ring) (hK : K ≠ ⊥) :
    ∃ φ ψ : Γ(G.left, ⊤) ⟶ Q.ring, scalars G ≫ φ = σ ∧ scalars G ≫ ψ = σ ∧
      φ ≠ ψ ∧ ∀ o, φ o - ψ o ∈ K := by
  let := (scalars G).hom.toAlgebra
  let := σ.hom.toAlgebra
  have : Algebra.Smooth E Γ(G.left, ⊤) := by
    have h : Smooth (Spec.map (scalars G)) := by
      rw [scalars, Spec.map_preimage]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h
  have : PreconnectedSpace (PrimeSpectrum Γ(G.left, ⊤)) := by
    have : ConnectedSpace G.left :=
      GeometricallyConnected.connectedSpace_of_subsingleton (f := G.hom)
    have : ConnectedSpace (Spec Γ(G.left, ⊤)) :=
      G.left.isoSpec.hom.homeomorph.connectedSpace_iff.1 this
    exact this.toPreconnectedSpace
  let ε : Γ(G.left, ⊤) →ₐ[E] E :=
    { (counit G).hom with
      commutes' := fun e ↦ congrArg (fun k ↦ k e) (scalars_counit (G := G)) }
  obtain ⟨φ, hφ, hφK⟩ := Algebra.Smooth.exists_algHom_ne_of_ideal_ne_bot Q.definition.open_ring
    (isBounded_definition Q.definition) Q.parameter.isUnit Q.parameter_nilpotent ε hG K hK
  refine ⟨CommRingCat.ofHom φ.toRingHom, counit G ≫ σ, ?_, ?_, fun h ↦ hφ ?_, hφK⟩
  · exact CommRingCat.hom_ext (RingHom.ext fun e ↦ φ.commutes e)
  · rw [← Category.assoc, scalars_counit, Category.id_comp]
  · ext o
    exact congrArg (fun k ↦ k o) h

end AffineGroup

/-! ### Points and functions on analytic spaces -/

variable {p : ℕ} {E : Type} [Field E] {G : Over (Spec (.of E))} [GrpObj G]
  {H : ∀ V : ESpace p E, GroupDescent p E G V}

private def constantPoint {V : ESpace p E} (g : (pointGroups p E G).obj (op V)) :
    ⊤_ Sheaf (topology p E V) (Type 0) ⟶
      groupSets (topology p E V) (groupSheaf p E G V (H V)) where
  hom :=
    { app := fun T ↦ TypeCat.ofHom fun _ ↦ (pointGroups p E G).map T.unop.hom.op g
      naturality := fun T U f ↦ by
        ext
        have h : f.unop.left ≫ T.unop.hom = U.unop.hom := Over.w f.unop
        change (pointGroups p E G).map U.unop.hom.op g =
          (pointGroups p E G).map f.unop.left.op ((pointGroups p E G).map T.unop.hom.op g)
        rw [← h, op_comp, CategoryTheory.Functor.map_comp]
        rfl }

-- Two points of the group over a space agree if they agree on every test over which a given bundle
-- has a section.
private theorem point_ext {V : ESpace p E} (N : Bundles p E G H V)
    {g g' : (pointGroups p E G).obj (op V)}
    (h : ∀ T : Site p E V, Nonempty (((forgetBundles p E G H V).obj N).obj.obj (op T)) →
      (pointGroups p E G).map T.hom.op g = (pointGroups p E G).map T.hom.op g') : g = g' := by
  have : Epi (terminal.from N.of.obj.sheaf) := N.of.property.1
  have he : constantPoint (H := H) g = constantPoint g' := by
    rw [← cancel_epi (terminal.from N.of.obj.sheaf)]
    apply Sheaf.hom_ext
    ext T n
    exact h T.unop ⟨n⟩
  let I : Site p E V := Over.mk (𝟙 V)
  let t : (⊤_ Sheaf (topology p E V) (Type 0)).obj.obj (op I) :=
    (terminal.from (Sheaf.terminal (topology p E V) Types.isTerminalPUnit.{0})).hom.app (op I)
      PUnit.unit
  have h₁ := congrArg (fun k : ⊤_ Sheaf (topology p E V) (Type 0) ⟶
    groupSets (topology p E V) (groupSheaf p E G V (H V)) ↦ k.hom.app (op I) t) he
  change (pointGroups p E G).map (𝟙 V).op g = (pointGroups p E G).map (𝟙 V).op g' at h₁
  rwa [op_id, CategoryTheory.Functor.map_id] at h₁

private def chartSpace {W : ESpace p E} {Q : TatePair p} (M : AffinoidModel p Q)
    (f : M.valued ⟶ W.left.obj) : ESpace p E :=
  CostructuredArrow.mk (Y := affineObject p M)
    ((globalRings p).rightOp.map (ObjectProperty.homMk f : affineObject p M ⟶ W.left) ≫ W.hom)

private def chartMap {W : ESpace p E} {Q : TatePair p} (M : AffinoidModel p Q)
    (f : M.valued ⟶ W.left.obj) : chartSpace M f ⟶ W :=
  CostructuredArrow.homMk (ObjectProperty.homMk f) rfl

private theorem chart_section_eq_zero [IsAffine G.left] [Smooth G.hom]
    [GeometricallyConnected G.hom] (hG : RingHom.ker (counit G).hom ≠ ⊥) {W : ESpace p E}
    {Q : TatePair p} (M : AffinoidModel p Q) (f : M.valued ⟶ W.left.obj)
    (N : Bundles p E G H (chartSpace M f)) (x : SectionRing p E (chartSpace M f))
    (hx : ∀ T : Site p E (chartSpace M f),
      Nonempty (((forgetBundles p E G H _).obj N).obj.obj (op T)) → sectionMap p E T.hom x = 0) :
    x = 0 := by
  let γ : Q.ring ⟶ SectionRing p E (chartSpace M f) :=
    CommRingCat.ofHom M.globalRing.toRingHom
  let K : Ideal Q.ring := ⨅ T : {T : Site p E (chartSpace M f) //
    Nonempty (((forgetBundles p E G H _).obj N).obj.obj (op T))},
      RingHom.ker ((sectionMap p E T.1.hom).comp γ.hom)
  by_contra hne
  have hK : K ≠ ⊥ := by
    intro hK
    have : M.globalRing.symm x ∈ K := by
      refine Ideal.mem_iInf.2 fun T ↦ ?_
      change sectionMap p E T.1.hom (M.globalRing (M.globalRing.symm x)) = 0
      rw [RingEquiv.apply_symm_apply]
      exact hx T.1 T.2
    rw [hK, Ideal.mem_bot] at this
    exact hne (by simpa using this)
  let σ : CommRingCat.of E ⟶ Q.ring :=
    (chartSpace M f).hom.unop ≫ CommRingCat.ofHom M.globalRing.symm.toRingHom
  have hσ : σ ≫ γ = (chartSpace M f).hom.unop := by
    ext e
    exact M.globalRing.apply_symm_apply _
  obtain ⟨φ, ψ, hφ, hψ, hneq, hcongr⟩ := exists_congruent_maps hG Q σ K hK
  -- Turn each map extending σ into a point over the chart using its global ring isomorphism.
  let point (a : Γ(G.left, ⊤) ⟶ Q.ring) (ha : scalars G ≫ a = σ) :
      Over.mk (Spec.map (chartSpace M f).hom.unop) ⟶ G :=
    Over.homMk (Spec.map (a ≫ γ) ≫ G.left.isoSpec.inv) (by
      change (Spec.map (a ≫ γ) ≫ G.left.isoSpec.inv) ≫ G.hom = Spec.map (chartSpace M f).hom.unop
      rw [Category.assoc, ← Spec.map_preimage (G.left.isoSpec.inv ≫ G.hom), ← Spec.map_comp]
      change Spec.map (scalars G ≫ a ≫ γ) = _
      rw [← Category.assoc, ha, hσ])
  have key : point φ hφ = point ψ hψ := by
    refine point_ext (G := G) N (g := point φ hφ) (g' := point ψ hψ) fun T hT ↦ ?_
    let ρ := (globalRings p).map T.hom.left.op
    apply Over.OverMorphism.ext
    change Spec.map ρ ≫ Spec.map (φ ≫ γ) ≫ G.left.isoSpec.inv =
      Spec.map ρ ≫ Spec.map (ψ ≫ γ) ≫ G.left.isoSpec.inv
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext o
    have h := Ideal.mem_iInf.1 (hcongr o) ⟨T, hT⟩
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h
    exact h
  apply hneq
  have h : φ ≫ γ = ψ ≫ γ := Spec.map_injective ((cancel_mono G.left.isoSpec.inv).1
    (congrArg (fun g ↦ g.left) key))
  ext o
  exact M.globalRing.injective (congrArg (fun k ↦ k o) h)

/-- **Functions are detected by the tests that trivialize a torsor.** Let `E` be a field and `G` a
smooth affine group scheme over `E` with geometrically connected fibre that has two distinct points
with values in some `E`-scheme. Suppose (`H`) that for every `E`-space `V` (an analytic adic space
with a ring map from `E` to its global functions) the points of `G` over the spectra of global
functions form a sheaf on the big étale site of `V`, and (`P`) that pullback along maps of
`E`-spaces preserves `G`-torsors. Let `W` be an `E`-space, `N` a `G`-torsor on its big étale site,
and `x` a global function on `W`. If `x` restricts to zero on every `E`-space over `W` on which `N`
has a section, then `x = 0`. -/
theorem section_eq_zero_of_torsor_tests [IsAffineHom G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom] (P : PullbackPreservation p E G H)
    (hG : ∃ X : Over (Spec (.of E)), Nontrivial (X ⟶ G)) {W : ESpace p E}
    (N : Bundles p E G H W) (x : SectionRing p E W)
    (hx : ∀ T : Site p E W,
      Nonempty (((forgetBundles p E G H W).obj N).obj.obj (op T)) → sectionMap p E T.hom x = 0) :
    x = 0 := by
  have : IsAffine G.left := isAffine_of_isAffineHom G.hom
  have hε : RingHom.ker (counit G).hom ≠ ⊥ := by
    intro h
    obtain ⟨X, hX⟩ := hG
    exact not_subsingleton_iff_nontrivial.2 hX (subsingleton_points h X)
  obtain ⟨I, Q, M, f, -, hstalk, -, -, hcov⟩ := W.left.property
  refine TopCat.Presheaf.section_ext W.left.obj.space.sheaf ⊤ x 0 fun w hw ↦ ?_
  obtain ⟨i, y, rfl⟩ := hcov w
  have hy : sectionMap p E (chartMap (M i) (f i)) x = 0 := by
    refine chart_section_eq_zero hε (M i) (f i)
      ((bundlePullback p E G H P (chartMap (M i) (f i))).obj N) _ fun T hT ↦ ?_
    have h := hx ((Over.map (chartMap (M i) (f i))).obj T) hT
    have hc : (globalRings p).map (T.hom ≫ chartMap (M i) (f i)).left.op =
        (globalRings p).map (chartMap (M i) (f i)).left.op ≫ (globalRings p).map T.hom.left.op := by
      rw [← CategoryTheory.Functor.map_comp]
      rfl
    exact (congrArg (fun k ↦ k x) hc).symm.trans h
  have := hstalk i y
  apply (ConcreteCategory.bijective_of_isIso ((f i).val.stalkMap y)).1
  rw [map_zero, map_zero]
  refine (LocallyRingedSpace.stalkMap_germ_apply (f i).val ⊤ y trivial x).trans ?_
  have h₀ : (f i).val.c.app (op ⊤) x = 0 := hy
  rw [h₀, map_zero]

end MathlibExt.AlgebraicGeometry.AnalyticTorsorDetection
