/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashTypes

/-!
# The Thom space of a framed bundle is a smash product

For a bundle on `X` of rank `d` with a frame, the projection to `X` and the coordinates give a map
`W ∧ Th(G) ⟶ (W ∧ X₊) ∧ T_d` (`framedQuotient`). It is an isomorphism of pointed spaces, already
before sheafification (`framedQuotient_iso`), because maps to the total space are pairs of a map to
`X` and a map to `𝔸^d`, and the coordinates detect the complement of the zero section
(`FrameCoordinates`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory (isTerminalTensorUnit)
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicBundleModels GeneralMotivicBundleFrameMaps PointedMotivicModels
open PointedMotivicQuotients PointedMotivicQuotientMaps
open MotivicCohomologyProducts GeneralMotivicBundleThom

variable {k : Type} [Field k] (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)

/- Non-basepoint smash sections lift to two non-basepoint factors. -/
theorem smash_nonbase {R S : PointedSpaces (k := k)} {z : vals n U (smash R S)}
    (hz : z ≠ pt n U (smash R S)) :
    ∃ x y, x ≠ pt n U R ∧ y ≠ pt n U S ∧ smashSection R S n U x y = z := by
  obtain ⟨x, y, rfl⟩ := (smash_cases n U R S z).resolve_right hz
  refine ⟨x, y, ?_, ?_, rfl⟩
  · exact fun h => hz (h ▸ smash_left_pt n U R S y)
  · rintro rfl
    exact hz (smash_base R S n U x)

variable {B E : SmoothScheme k}

def fiberPoint (i : B ⟶ E) (v : U.unop ⟶ E) : vals n U (cofiber (representedMap i)) :=
  (((cofiberQuotient (representedMap i)).right.app U).app n) (representedSection E n U v)

theorem section_nonbase {z : vals n U (representedPointed E)}
    (hz : z ≠ pt n U (representedPointed E)) : ∃ v, representedSection E n U v = z := by
  change Option (ULift.{1} (U.unop ⟶ E)) at z
  cases z with
  | none => exact False.elim (hz rfl)
  | some a => exact ⟨a.down, rfl⟩

theorem fiber_nonbase (i : B ⟶ E) {z : vals n U (cofiber (representedMap i))}
    (hz : z ≠ pt n U (cofiber (representedMap i))) :
    ∃ v, (¬ ∃ w : U.unop ⟶ B, w ≫ i = v) ∧ fiberPoint n U i v = z := by
  obtain ⟨x, rfl⟩ := cofiber_onto (representedMap i) n U z
  have hx : x ≠ pt n U (representedPointed E) := by
    rintro rfl
    exact hz (at_base _ n U PUnit.unit)
  obtain ⟨v, rfl⟩ := section_nonbase n U hx
  refine ⟨v, ?_, rfl⟩
  rintro ⟨w, rfl⟩
  apply hz
  exact congrArg (fun f => (f.right.app U).app n (representedSection B n U w))
    (cofiberQuotient_comp_zero (representedMap i))

theorem fiber_inj (i : B ⟶ E) (v : U.unop ⟶ E) (hv : ¬ ∃ w : U.unop ⟶ B, w ≫ i = v) :
    (∀ v', fiberPoint n U i v = fiberPoint n U i v' → v = v') ∧
      fiberPoint n U i v ≠ pt n U (cofiber (representedMap i)) := by
  have h : representedSection E n U v ∉ Set.range ((evalAt n U).map (representedMap i).right) := by
    rintro ⟨x, hx⟩
    change Option (ULift.{1} (U.unop ⟶ B)) at x
    change Option.map (fun a : ULift.{1} (U.unop ⟶ B) => ULift.up (a.down ≫ i)) x =
      some (ULift.up v) at hx
    cases x with
    | none => contradiction
    | some w => exact hv ⟨w.down, congrArg ULift.down (Option.some.inj hx)⟩
  have hi := outside_inj ((IsPushout.of_hasPushout (representedMap i).right
    (isTerminalTensorUnit.from (representedPointed B).right)).map (evalAt n U)) h
  exact ⟨fun v' e => congrArg ULift.down (Option.some.inj (hi.1 (representedSection E n U v') e)),
    hi.2 PUnit.unit⟩

variable [HasSheafify (NisnevichTransferModels.nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {P : SmoothProductSystem k} (A : StandardSchemes P)
  {X : SmoothScheme k} {M : X.scheme.left.Modules} {d : ℕ}
  (G : BundleGeometry X M d) (Δ : BundleThomDiagonals G)
  (W : PointedSpaces (k := k))
  (φ : M ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin d))
  (cφ : FrameComplementMap A G φ)

/- Two properties solely of the scheme coordinates of a frame. -/
structure FrameCoordinates : Prop where
  coordinates : ∀ T : SmoothScheme k, Function.Bijective (fun v : T ⟶ G.smoothTotal =>
    (v ≫ G.projection, v ≫ frameMap A G φ (nativeFrameOver A G φ)))
  reflects : ∀ (T : SmoothScheme k) (v : T ⟶ G.smoothTotal) (z : T ⟶ A.complement d),
    z ≫ A.complementInclusion d = v ≫ frameMap A G φ (nativeFrameOver A G φ) →
      ∃ w : T ⟶ G.complement, w ≫ G.complementInclusion = v

include cφ in
/- The forward square and the coordinate bijections already force the reverse
complement square: the inverse image of the affine zero section is the zero section. -/
theorem frameCoordinates_of_bijective
    (hc : ∀ T : SmoothScheme k, Function.Bijective (fun v : T ⟶ G.smoothTotal =>
      (v ≫ G.projection, v ≫ frameMap A G φ (nativeFrameOver A G φ)))) :
    FrameCoordinates A G φ := by
  let f := frameMap A G φ (nativeFrameOver A G φ)
  let u : X ⟶ P.unit := Over.homMk (X.scheme.hom ≫ P.unitIso.inv) (by
    rw [P.unit_base, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  obtain ⟨s, hs⟩ := (hc X).2 (𝟙 X, u ≫ A.zero d)
  have sp : s.left ≫ G.projection.left = 𝟙 _ :=
    congrArg (fun a : X ⟶ X => a.left) (congrArg Prod.fst hs)
  have sf : s.left ≫ f.left = u.left ≫ (A.zero d).left :=
    congrArg (fun a : X ⟶ A.affine d => a.left) (congrArg Prod.snd hs)
  have zp : G.zero.left ≫ G.projection.left = 𝟙 _ := by
    change (G.total.zero ≫ G.totalIso.inv) ≫ G.totalIso.hom ≫ G.total.projection = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, G.total.zero_projection]
  have square : G.complementInclusion.left ≫ f.left = cφ.map.left ≫
      (A.complementInclusion d).left :=
    congrArg (fun a : G.complement ⟶ A.affine d => a.left) cφ.square
  have zero_eq (x : X.scheme.left) : G.zero.left x = s.left x := by
    have h : s.left x ∈ Set.range G.zero.left := by
      by_contra hn
      have hm : s.left x ∈ Set.range G.complementInclusion.left := G.complement_eq.symm ▸ hn
      obtain ⟨y, hy⟩ := hm
      have ha : (A.zero d).left (u.left x) ∈ Set.range (A.complementInclusion d).left := by
        refine ⟨cφ.map.left y, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← square, Scheme.Hom.comp_apply, hy,
          ← Scheme.Hom.comp_apply, sf, Scheme.Hom.comp_apply]
      rw [A.complement_eq] at ha
      exact ha ⟨u.left x, rfl⟩
    obtain ⟨y, hy⟩ := h
    have he := congrArg (fun z => G.projection.left z) hy
    change G.projection.left (G.zero.left y) = G.projection.left (s.left x) at he
    rw [← Scheme.Hom.comp_apply, zp, ← Scheme.Hom.comp_apply, sp] at he
    have hyx : y = x := he
    exact hyx ▸ hy
  refine ⟨hc, ?_⟩
  intro T v z he
  have hv : z.left ≫ (A.complementInclusion d).left = v.left ≫ f.left :=
    congrArg (fun a : T ⟶ A.affine d => a.left) he
  have hr : Set.range v.left ⊆ Set.range G.complementInclusion.left := by
    rw [G.complement_eq]
    rintro _ ⟨y, rfl⟩ ⟨x, hx⟩
    change G.zero.left x = v.left y at hx
    rw [zero_eq] at hx
    have ha : (A.complementInclusion d).left (z.left y) ∈ Set.range (A.zero d).left := by
      rw [← Scheme.Hom.comp_apply, hv, Scheme.Hom.comp_apply, ← hx,
        ← Scheme.Hom.comp_apply, sf, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    exact (show (A.complementInclusion d).left (z.left y) ∈ (Set.range (A.zero d).left)ᶜ by
      rw [← A.complement_eq]; exact ⟨_, rfl⟩) ha
  let w := IsOpenImmersion.lift G.complementInclusion.left v.left hr
  have hw : w ≫ G.complementInclusion.left = v.left := IsOpenImmersion.lift_fac _ _ _
  have hb : w ≫ G.complement.scheme.hom = T.scheme.hom := by
    rw [← Over.w G.complementInclusion, ← Category.assoc, hw, Over.w]
  exact ⟨Over.homMk w hb, Over.OverMorphism.ext hw⟩

/- On the total space of a framed bundle, record both the base and the frame coordinates. -/
def framedQuotient : smash W G.thom ⟶
    smash (smash W (representedPointed X)) (affineThomSphere A d) :=
  Δ.map W ≫ smashMap (𝟙 _) (frameThomMap A G φ cφ)

private theorem frame_total (v : U.unop ⟶ G.smoothTotal) :
    ((frameThomMap A G φ cφ).right.app U).app n (totalThomSection G n U v) =
    fiberPoint n U (A.complementInclusion d) (v ≫ frameMap A G φ (nativeFrameOver A G φ)) := by
  have h : (cofiberQuotient (representedMap G.complementInclusion)).right ≫
      (frameThomMap A G φ cφ).right =
      (representedMap (frameMap A G φ (nativeFrameOver A G φ))).right ≫
        (cofiberQuotient (representedMap (A.complementInclusion d))).right := by
    simp [cofiberQuotient, frameThomMap, cofiberMap, pushout.map]
  exact congrArg (fun f => (f.app U).app n (representedSection G.smoothTotal n U v)) h

private theorem framedQuotient_total (w : vals n U W) (v : U.unop ⟶ G.smoothTotal) :
    ((framedQuotient A G Δ W φ cφ).right.app U).app n
      (smashSection W G.thom n U w (totalThomSection G n U v)) =
    smashSection (smash W (representedPointed X)) (affineThomSphere A d) n U
      (smashSection W (representedPointed X) n U w (representedSection X n U (v ≫ G.projection)))
      (fiberPoint n U (A.complementInclusion d) (v ≫ frameMap A G φ (nativeFrameOver A G φ))) := by
  change ((smashMap (𝟙 (smash W (representedPointed X))) (frameThomMap A G φ cφ)).right.app U).app n
    (((Δ.map W).right.app U).app n _) = _
  rw [Δ.normalization, smashSection_map, frame_total]
  rfl

omit [HasSheafify (NisnevichTransferModels.nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
theorem pointwise_iso {R S : PointedSpaces (k := k)} (a : R ⟶ S)
    (ha : ∀ (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ),
      Function.Bijective (((a.right.app U).app n))) : IsIso a := by
  have h (U : (SmoothScheme k)ᵒᵖ) (n : SimplexCategoryᵒᵖ) : IsIso ((a.right.app U).app n) :=
    (isIso_iff_bijective _).2 (ha n U)
  have h' (U : (SmoothScheme k)ᵒᵖ) : IsIso (a.right.app U) := NatIso.isIso_of_isIso_app _
  have : IsIso ((Under.forget _).map a) := NatIso.isIso_of_isIso_app a.right
  exact isIso_of_reflects_iso a (Under.forget _)

private theorem framedQuotient_surj (h : FrameCoordinates A G φ) :
    Function.Surjective (((framedQuotient A G Δ W φ cφ).right.app U).app n) := by
  intro z
  by_cases hz : z = pt n U (smash (smash W (representedPointed X)) (affineThomSphere A d))
  · exact ⟨pt n U (smash W G.thom), (at_base _ n U PUnit.unit).trans hz.symm⟩
  obtain ⟨b, a, hb, ha, rfl⟩ := smash_nonbase n U hz
  obtain ⟨w, x, _, hx, rfl⟩ := smash_nonbase n U hb
  obtain ⟨f, rfl⟩ := section_nonbase n U hx
  obtain ⟨y, _, rfl⟩ := fiber_nonbase n U (A.complementInclusion d) ha
  obtain ⟨v, hv⟩ := (h.coordinates U.unop).2 (f, y)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
  exact ⟨_, framedQuotient_total n U A G Δ W φ cφ w v⟩

private theorem framedQuotient_inj_off_pt (h : FrameCoordinates A G φ)
    {z : vals n U (smash W G.thom)} (hz : z ≠ pt n U (smash W G.thom)) :
    ∀ z' : vals n U (smash W G.thom),
      ((framedQuotient A G Δ W φ cφ).right.app U).app n z =
      ((framedQuotient A G Δ W φ cφ).right.app U).app n z' → z = z' := by
  obtain ⟨w, a, hw, ha, rfl⟩ := smash_nonbase n U hz
  obtain ⟨v, hv, rfl⟩ := fiber_nonbase n U G.complementInclusion ha
  let f := frameMap A G φ (nativeFrameOver A G φ)
  have he : ¬ ∃ y : U.unop ⟶ A.complement d, y ≫ A.complementInclusion d = v ≫ f := by
    rintro ⟨y, hy⟩
    exact hv (h.reflects U.unop v y hy)
  have ha' := fiber_inj n U (A.complementInclusion d) (v ≫ f) he
  have hx := smash_inj n U W (representedPointed X) w
    (representedSection X n U (v ≫ G.projection)) hw (by intro e; cases e)
  have hi := smash_inj n U (smash W (representedPointed X)) (affineThomSphere A d) _ _ hx.2 ha'.2
  intro z' e
  change ((framedQuotient A G Δ W φ cφ).right.app U).app n
    (smashSection W G.thom n U w (totalThomSection G n U v)) = _ at e
  rw [framedQuotient_total] at e
  have hz' : z' ≠ pt n U (smash W G.thom) := by
    rintro rfl
    exact hi.2 (e.trans (at_base _ n U PUnit.unit))
  obtain ⟨w', a', _, ha₂, rfl⟩ := smash_nonbase n U hz'
  obtain ⟨v', _, rfl⟩ := fiber_nonbase n U G.complementInclusion ha₂
  change _ = ((framedQuotient A G Δ W φ cφ).right.app U).app n
    (smashSection W G.thom n U w' (totalThomSection G n U v')) at e
  rw [framedQuotient_total] at e
  obtain ⟨h₁, h₂⟩ := hi.1 _ _ e
  obtain ⟨rfl, h₃⟩ := hx.1 _ _ h₁
  have h₄ : v ≫ G.projection = v' ≫ G.projection := congrArg ULift.down (Option.some.inj h₃)
  have h₅ : v = v' := (h.coordinates U.unop).1 (Prod.ext h₄ (ha'.1 _ h₂))
  subst v'
  rfl

/- The scheme-level frame properties suffice even before sheafification. -/
theorem framedQuotient_iso (h : FrameCoordinates A G φ) : IsIso (framedQuotient A G Δ W φ cφ) := by
  apply pointwise_iso
  intro n U
  refine ⟨?_, framedQuotient_surj n U A G Δ W φ cφ h⟩
  intro z z' e
  by_cases hz : z = pt n U (smash W G.thom)
  · by_cases hz' : z' = pt n U (smash W G.thom)
    · exact hz.trans hz'.symm
    · exact (framedQuotient_inj_off_pt n U A G Δ W φ cφ h hz' z e.symm).symm
  exact framedQuotient_inj_off_pt n U A G Δ W φ cφ h hz z' e

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
