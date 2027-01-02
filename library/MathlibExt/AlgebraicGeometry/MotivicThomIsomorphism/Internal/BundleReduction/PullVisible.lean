/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.PullTotal
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.Squares
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundlePullback

/-!
# Restriction of a bundle to an open part of the base

A bundle geometry on `X` restricts along an open immersion `j : Y ⟶ X` to one of the pulled back
bundle (`restricted`): its total space and its complement of the zero section are the parts of the
given ones over `Y`. The maps back to the given geometry are open immersions
(`restriction_open`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Restriction
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GeneralModuleTotalSpaces Coordinates
open FiniteTransferCycleModels MotivicBundleModels

variable {k : Type} [Field k] {X Y : SmoothScheme k}

/- Open subschemes remain in the finite type smooth site. -/
def asSmooth (X : SmoothScheme k) {V : Scheme.{0}} (j : V ⟶ X.scheme.left)
    [IsOpenImmersion j] : SmoothScheme k := by
  have : TopologicalSpace.NoetherianSpace V := j.isOpenEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian V := isLocallyNoetherian_of_isOpenImmersion j
  have : CompactSpace V := TopologicalSpace.NoetherianSpace.compactSpace _
  have : IsNoetherian V := {}
  exact { scheme := Over.mk (j ≫ X.scheme.hom)
          finiteType := inferInstanceAs (LocallyOfFiniteType (j ≫ X.scheme.hom))
          quasiCompact := inferInstanceAs (QuasiCompact (j ≫ X.scheme.hom))
          noetherian := this
          smooth := inferInstanceAs (Smooth (j ≫ X.scheme.hom))
          separated := inferInstanceAs (IsSeparated (j ≫ X.scheme.hom)) }

def incl (X : SmoothScheme k) {V : Scheme.{0}} (j : V ⟶ X.scheme.left) [IsOpenImmersion j] :
    asSmooth X j ⟶ X := Over.homMk j rfl

theorem frame_over {A B : Scheme.{0}} {M : B.Modules} {d : ℕ} (j : A ⟶ B)
    (V : B.Opens) (hr : Set.range j ⊆ V)
    (h : Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ CurveVectorBundles.trivialBundle V d)) :
    Nonempty ((Scheme.Modules.pullback j).obj M ≅ CurveVectorBundles.trivialBundle A d) := by
  have h' : Set.range j ⊆ Set.range V.ι := by rw [V.range_ι]; exact hr
  let i := IsOpenImmersion.lift V.ι j h'
  have hi : i ≫ V.ι = j := IsOpenImmersion.lift_fac _ _ _
  exact ⟨(cmp M i V.ι j hi).symm ≪≫ (Scheme.Modules.pullback i).mapIso h.some ≪≫
    CurveVectorBundles.Internal.pullbackTrivialBundleIso i d⟩

variable {M : X.scheme.left.Modules} {d : ℕ} (G : BundleGeometry X M d)
  (j : Y ⟶ X) [IsOpenImmersion j.left]

abbrev totalOpen : pullback G.total.projection j.left ⟶ G.smoothTotal.scheme.left :=
  pullback.fst G.total.projection j.left ≫ G.totalIso.inv

abbrev openTotal : SmoothScheme k := asSmooth G.smoothTotal (totalOpen G j)

abbrev compOpen : pullback G.complementInclusion.left (totalOpen G j) ⟶ G.complement.scheme.left :=
  pullback.fst _ _

abbrev openComplement : SmoothScheme k := asSmooth G.complement (compOpen G j)

abbrev compIncl : openComplement G j ⟶ openTotal G j :=
  Over.homMk (pullback.snd G.complementInclusion.left (totalOpen G j)) (by
    change _ ≫ totalOpen G j ≫ G.smoothTotal.scheme.hom = compOpen G j ≫ G.complement.scheme.hom
    rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w])

omit [IsOpenImmersion j.left] in
theorem proj_eq : totalOpen G j ≫ G.projection.left =
    pullback.snd G.total.projection j.left ≫ j.left := by
  change (_ ≫ G.totalIso.inv) ≫ G.totalIso.hom ≫ G.total.projection = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.condition]

omit [IsOpenImmersion j.left] in
theorem smooth_base : totalOpen G j ≫ G.smoothTotal.scheme.hom =
    pullback.snd G.total.projection j.left ≫ Y.scheme.hom := by
  rw [← Over.w G.projection, ← Category.assoc, proj_eq, Category.assoc, Over.w]

private theorem open_total_range : Set.range (totalOpen G j) =
    G.projection.left ⁻¹' Set.range j.left := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, congrArg (fun a => a w) (proj_eq G j).symm⟩
  · intro h
    have hx : G.totalIso.hom x ∈ Set.range (pullback.fst G.total.projection j.left) := by
      rw [IsOpenImmersion.range_pullbackFst]
      exact h
    obtain ⟨w, hw⟩ := hx
    exact ⟨w, by rw [totalOpen, Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply,
      Iso.hom_inv_id]; rfl⟩

theorem open_zero_range : Set.range (baseChange G.total j.left).zero =
    (totalOpen G j) ⁻¹' Set.range G.zero.left := by
  have he : (baseChange G.total j.left).zero ≫ totalOpen G j = j.left ≫ G.zero.left := by
    rw [totalOpen, ← Category.assoc, baseChange_zero, Category.assoc]; rfl
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, congrArg (fun a => a w) he.symm⟩
  · rintro ⟨v, hv⟩
    have h : v ∈ Set.range j.left := by
      have hx := congrArg (fun z => G.projection.left z) hv
      have hp : G.zero.left ≫ G.projection.left = 𝟙 _ := by
        change (G.total.zero ≫ G.totalIso.inv) ≫ G.totalIso.hom ≫ G.total.projection = _
        simp
      change G.projection.left (G.zero.left v) = G.projection.left (totalOpen G j x) at hx
      rw [← Scheme.Hom.comp_apply, hp, ← Scheme.Hom.comp_apply, proj_eq] at hx
      exact ⟨_, hx.symm⟩
    obtain ⟨w, rfl⟩ := h
    refine ⟨w, (totalOpen G j).isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun a => a w) he).trans hv

theorem zero_closed : IsClosedImmersion (baseChange G.total j.left).zero := by
  let p := (baseChange G.total j.left).projection
  have : IsSeparated (p ≫ Y.scheme.hom) := by
    change IsSeparated (pullback.snd G.total.projection j.left ≫ Y.scheme.hom)
    rw [← smooth_base]
    infer_instance
  have : IsSeparated p := IsSeparated.of_comp p Y.scheme.hom
  have : IsClosedImmersion ((baseChange G.total j.left).zero ≫ p) := by
    rw [show (baseChange G.total j.left).zero ≫ p = 𝟙 _ from
      (baseChange G.total j.left).zero_projection]
    infer_instance
  exact IsClosedImmersion.of_comp _ p

/- The original total space restricted by an open base map, including its genuine
zero complement, presents the pullback bundle. -/
def restricted : BundleGeometry Y ((Scheme.Modules.pullback j.left).obj M) d where
  locallyFree := CurveVectorBundles.Internal.vb_pullback j.left G.locallyFree
  total := baseChange G.total j.left
  smoothTotal := openTotal G j
  totalIso := Iso.refl _
  base_eq := by
    rw [Iso.refl_hom, Category.id_comp]
    exact smooth_base G j
  closedZero := by
    erw [Iso.refl_inv, Category.comp_id]
    exact zero_closed G j
  complement := openComplement G j
  complementInclusion := compIncl G j
  openComplement := inferInstanceAs (IsOpenImmersion
    (pullback.snd G.complementInclusion.left (totalOpen G j)))
  complement_eq := by
    erw [Iso.refl_inv, Category.comp_id, open_zero_range]
    change Set.range (pullback.snd G.complementInclusion.left (totalOpen G j)) = _
    rw [IsOpenImmersion.range_pullbackSnd]
    change (totalOpen G j) ⁻¹' Set.range G.complementInclusion.left = _
    rw [G.complement_eq]
    rfl

def restrictionMap : PairOver (restricted G j) G j where
  total := incl G.smoothTotal (totalOpen G j)
  openMap := incl G.complement (compOpen G j)
  over := by
    apply Over.OverMorphism.ext
    change totalOpen G j ≫ G.projection.left = (𝟙 _ ≫ pullback.snd G.total.projection j.left)
        ≫ j.left
    rw [Category.id_comp, proj_eq]
  square := by
    apply Over.OverMorphism.ext
    exact (pullback.condition (f := G.complementInclusion.left) (g := totalOpen G j)).symm

theorem restriction_open : OpenPair (restrictionMap G j) where
  baseOpen := inferInstance
  totalOpen := inferInstanceAs (IsOpenImmersion (totalOpen G j))
  openOpen := inferInstanceAs (IsOpenImmersion (compOpen G j))
  totalRange := open_total_range G j
  openRange := by
    change Set.range (pullback.fst G.complementInclusion.left (totalOpen G j)) = _
    rw [IsOpenImmersion.range_pullbackFst]
    change G.complementInclusion.left ⁻¹' Set.range (totalOpen G j) = _
    rw [open_total_range]
    rfl

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Restriction
