/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.FrameSchemes
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashWithFrame

/-!
# Maps of bundle geometries over a map of bases

A `PairOver` is a map of total spaces over a map of bases, with a compatible map of the complements
of the zero sections; it need not be linear. It induces a map of Thom spaces (`PairOver.map`). If it
is the restriction to an open part of the base (`OpenPair`), every `PairOver` whose base lands in
that part factors through it on Thom spaces (`OpenPair.lift`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes MotivicBundleModels GeneralMotivicBundleFrameMaps
open PointedMotivicModels PointedMotivicQuotients PointedMotivicQuotientMaps

variable {k : Type} [Field k]
  {X Y Z : SmoothScheme k} {M : X.scheme.left.Modules} {L : Y.scheme.left.Modules}
  {D : Z.scheme.left.Modules} {d : ℕ}

/- A map of geometric pairs over the specified base map. No linearity is required. -/
structure PairOver (G : BundleGeometry X M d) (H : BundleGeometry Y L d) (j : X ⟶ Y) where
  total : G.smoothTotal ⟶ H.smoothTotal
  over : total ≫ H.projection = G.projection ≫ j
  openMap : G.complement ⟶ H.complement
  square : G.complementInclusion ≫ total = openMap ≫ H.complementInclusion

namespace PairOver
variable {G : BundleGeometry X M d} {H : BundleGeometry Y L d} {I : BundleGeometry Z D d}
  {j : X ⟶ Y} {i : Y ⟶ Z}

def map (a : PairOver G H j) : G.thom ⟶ H.thom :=
  cofiberMap (representedMap G.complementInclusion) (representedMap H.complementInclusion)
    (representedMap a.openMap) (representedMap a.total) (by
      rw [← representedMap_comp, ← representedMap_comp, a.square])

def comp (a : PairOver G H j) (b : PairOver H I i) : PairOver G I (j ≫ i) where
  total := a.total ≫ b.total
  over := by rw [Category.assoc, b.over, ← Category.assoc, a.over, Category.assoc]
  openMap := a.openMap ≫ b.openMap
  square := by rw [← Category.assoc, a.square, Category.assoc, b.square, Category.assoc]

theorem after_quotient (a : PairOver G H j) :
    (cofiberQuotient (representedMap G.complementInclusion)).right ≫ a.map.right =
    (representedMap a.total).right ≫
        (cofiberQuotient (representedMap H.complementInclusion)).right := by
  simp [map, cofiberQuotient, cofiberMap, pushout.map]

theorem ext_on_total {W : PointedSpaces (k := k)} {a b : G.thom ⟶ W}
    (h : (cofiberQuotient (representedMap G.complementInclusion)).right ≫ a.right =
      (cofiberQuotient (representedMap G.complementInclusion)).right ≫ b.right) : a = b := by
  apply (Under.forget _).map_injective
  change a.right = b.right
  apply pushout.hom_ext
  · exact h
  · exact (Under.w a).trans (Under.w b).symm

theorem map_comp (a : PairOver G H j) (b : PairOver H I i) :
    (a.comp b).map = a.map ≫ b.map := by
  apply ext_on_total
  change _ = _ ≫ a.map.right ≫ b.map.right
  rw [after_quotient, ← Category.assoc, after_quotient, Category.assoc, after_quotient,
    ← Category.assoc]
  change (representedMap (a.total ≫ b.total)).right ≫ _ = _
  rw [representedMap_comp]
  rfl

def ofModule (m : M ⟶ (Scheme.Modules.pullback j.left).obj L) (c : ComplementMap G H j m) :
    PairOver G H j where
  total := moduleSmoothMap G H j m
  over := smoothMap_over G H j m
  openMap := c.map
  square := c.square

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {P : SmoothProductSystem k} (A : StandardSchemes P)
  (φ : M ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin d))
  (ψ : L ≅ SheafOfModules.free (R := Y.scheme.left.ringCatSheaf) (Fin d))

/- Given two frames, transport exactly the given coordinates over any map of bases. -/
theorem transport_exists (G : BundleGeometry X M d) (H : BundleGeometry Y L d) (j : X ⟶ Y)
    (cφ : FrameComplementMap A G φ) (cψ : FrameComplementMap A H ψ) :
    ∃ a : PairOver G H j, a.map ≫ frameThomMap A H ψ cψ = frameThomMap A G φ cφ := by
  let f := frameMap A G φ (nativeFrameOver A G φ)
  let g := frameMap A H ψ (nativeFrameOver A H ψ)
  have hc := frameCoordinates_of_bijective A H ψ cψ (Coordinates.frame_bijective A H ψ)
  obtain ⟨v, hv⟩ := (hc.coordinates G.smoothTotal).2 (G.projection ≫ j, f)
  have h₁ : v ≫ H.projection = G.projection ≫ j := congrArg Prod.fst hv
  have h₂ : v ≫ g = f := congrArg Prod.snd hv
  obtain ⟨w, hw⟩ := hc.reflects G.complement (G.complementInclusion ≫ v) cφ.map (by
    rw [Category.assoc, h₂]; exact cφ.square.symm)
  let a : PairOver G H j := ⟨v, h₁, w, hw.symm⟩
  refine ⟨a, ?_⟩
  apply ext_on_total
  have e : (cofiberQuotient (representedMap H.complementInclusion)).right ≫
      (frameThomMap A H ψ cψ).right = (representedMap g).right ≫
      (cofiberQuotient (representedMap (A.complementInclusion d))).right := by
    simp [cofiberQuotient, frameThomMap, cofiberMap, pushout.map, g]
  change _ ≫ a.map.right ≫ (frameThomMap A H ψ cψ).right = _
  rw [← Category.assoc, after_quotient, Category.assoc, e, ← Category.assoc]
  have e₂ :
      (representedMap a.total).right ≫ (representedMap g).right = (representedMap f).right := by
    exact congrArg Under.Hom.right
        ((representedMap_comp _ _).symm.trans (congrArg representedMap h₂))
  rw [e₂]
  simp [cofiberQuotient, frameThomMap, cofiberMap, pushout.map, f]
end PairOver

/- A morphism into a smooth open lifts through any smooth presentation of that open. -/
theorem factor_open (j : X ⟶ Z) (i : Y ⟶ Z) (ho : IsOpenImmersion i.left)
    (h : Set.range j.left ⊆ Set.range i.left) : ∃ a : X ⟶ Y, a ≫ i = j := by
  let a := IsOpenImmersion.lift i.left j.left h
  have ha : a ≫ i.left = j.left := IsOpenImmersion.lift_fac _ _ _
  have hb : a ≫ Y.scheme.hom = X.scheme.hom := by
    rw [← Over.w i, ← Category.assoc, ha, Over.w]
  exact ⟨Over.homMk a hb, Over.OverMorphism.ext ha⟩

/- Restriction of both members of a pair to an open, stated in terms of ranges. -/
structure OpenPair {G : BundleGeometry X M d} {H : BundleGeometry Y L d} {j : X ⟶ Y}
    (a : PairOver G H j) : Prop where
  baseOpen : IsOpenImmersion j.left
  totalOpen : IsOpenImmersion a.total.left
  openOpen : IsOpenImmersion a.openMap.left
  totalRange : Set.range a.total.left = H.projection.left ⁻¹' Set.range j.left
  openRange : Set.range a.openMap.left =
    (H.complementInclusion.left ≫ H.projection.left) ⁻¹' Set.range j.left

/- A restriction admits every map of pairs whose base lands in that open. -/
theorem OpenPair.lift {G : BundleGeometry X M d} {H : BundleGeometry Y L d}
    {I : BundleGeometry Z D d} {j : X ⟶ Y} {i : Z ⟶ Y}
    {a : PairOver G H j} (ha : OpenPair a) (b : PairOver I H i)
    (hi : Set.range i.left ⊆ Set.range j.left) :
    ∃ f : I.thom ⟶ G.thom, f ≫ a.map = b.map := by
  obtain ⟨u, hu⟩ := factor_open i j ha.baseOpen hi
  obtain ⟨v, hv⟩ := factor_open b.total a.total ha.totalOpen (by
    rw [ha.totalRange]
    rintro _ ⟨y, rfl⟩
    apply hi
    exact ⟨I.projection.left y, congrArg (fun f : I.smoothTotal ⟶ Y => f.left y) b.over.symm⟩)
  obtain ⟨w, hw⟩ := factor_open b.openMap a.openMap ha.openOpen (by
    rw [ha.openRange]
    rintro _ ⟨y, rfl⟩
    apply hi
    have he : I.complementInclusion ≫ I.projection ≫ i =
        b.openMap ≫ H.complementInclusion ≫ H.projection := by
      rw [← b.over, ← Category.assoc, b.square, Category.assoc]
    exact ⟨I.projection.left (I.complementInclusion.left y),
      congrArg (fun f : I.complement ⟶ Y => f.left y) he⟩)
  have mono_smooth {A B C : SmoothScheme k} (t : B ⟶ C) (ht : IsOpenImmersion t.left)
      {g h : A ⟶ B} (he : g ≫ t = h ≫ t) : g = h := by
    apply Over.OverMorphism.ext
    apply (cancel_mono t.left).mp
    exact congrArg (fun f : A ⟶ C => f.left) he
  have h₁ : v ≫ G.projection = I.projection ≫ u := by
    apply mono_smooth j ha.baseOpen
    rw [Category.assoc, ← a.over, ← Category.assoc, hv, b.over, Category.assoc, hu]
  have h₂ : I.complementInclusion ≫ v = w ≫ G.complementInclusion := by
    apply mono_smooth a.total ha.totalOpen
    rw [Category.assoc, hv, b.square, Category.assoc, a.square, ← Category.assoc, hw]
  let r : PairOver I G u := ⟨v, h₁, w, h₂⟩
  refine ⟨r.map, ?_⟩
  rw [← PairOver.map_comp]
  apply PairOver.ext_on_total
  rw [PairOver.after_quotient, PairOver.after_quotient]
  change (representedMap (v ≫ a.total)).right ≫ _ = _
  rw [hv]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
