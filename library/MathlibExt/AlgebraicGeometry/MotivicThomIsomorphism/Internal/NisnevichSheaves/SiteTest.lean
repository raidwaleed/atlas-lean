/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.SiteSieve

/-!
# Testing on irreducible schemes

A section of a Nisnevich sheaf is determined by its pullbacks to irreducible smooth schemes
(`irred_ext`). Every point of `X` lies in the image of an étale map from an irreducible smooth
scheme that belongs to a given Nisnevich covering sieve (`cover_point`). A map to `X` and an étale
map to `X` whose images meet have a common irreducible smooth scheme over both (`common_test`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open Restriction

variable {k : Type} [Field k] (G₀ : GraphSystem k) {X Y Z : SmoothScheme k}

def componentOpen (X : SmoothScheme k) (x : X.scheme.left) : X.scheme.left.Opens :=
  ⟨irreducibleComponent x, component_open G₀ (X := X)
    ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩⟩

theorem component_irred (X : SmoothScheme k) (x : X.scheme.left) :
    IrreducibleSpace (asSmooth X (componentOpen G₀ X x).ι).scheme.left := by
  let U := componentOpen G₀ X x
  change IrreducibleSpace U.toScheme
  rw [irreducibleSpace_def]
  have he : (⊤ : Set U.toScheme) = U.ι ⁻¹' irreducibleComponent x := by
    refine Set.Subset.antisymm (fun y _ => ?_) (Set.subset_univ _)
    exact (show U.ι y ∈ (U : Set X.scheme.left) from U.range_ι.le ⟨y, rfl⟩)
  rw [he]
  refine isIrreducible_irreducibleComponent.preimage U.ι.isOpenEmbedding ?_
  rw [U.range_ι]
  exact ⟨x, mem_irreducibleComponent, mem_irreducibleComponent⟩

include G₀ in
theorem irred_ext (F : NisModules (k := k)) (s t : F.obj.obj (op X))
    (h : ∀ (Y : SmoothScheme k) (_ : IrreducibleSpace Y.scheme.left) (f : Y ⟶ X),
      F.obj.map f.op s = F.obj.map f.op t) : s = t := by
  let U := componentOpen G₀ X
  have hcov := openFamily_mem (X := X) U (fun x => ⟨x, mem_irreducibleComponent⟩)
  have hf : Presieve.IsSheaf nisnevichTopology (F.obj ⋙ forget _) :=
    (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose _ (forget _)).obj F).property
  apply (hf.isSeparated _ hcov).ext
  rintro Y f ⟨x, hx⟩
  obtain ⟨a, ha⟩ := factor_open f (incl X (U x).ι)
    (inferInstanceAs (IsOpenImmersion (U x).ι)) (by
      change _ ⊆ Set.range (U x).ι; rw [(U x).range_ι]; exact hx)
  change F.obj.map f.op s = F.obj.map f.op t
  rw [← ha, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, h _ (component_irred G₀ X x)]

/- Restrict a large étale source to a smooth affine test object containing a given point. -/
theorem etale_affine {W : Scheme.{0}} (f : W ⟶ X.scheme.left) [Etale f] (w : W) :
    ∃ (V : SmoothScheme k) (a : V.scheme.left ⟶ W), IsOpenImmersion a ∧
      w ∈ Set.range a ∧ V.scheme.hom = (a ≫ f) ≫ X.scheme.hom := by
  obtain ⟨R, j, hj, hw, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := w) (U := ⊤) (by simp)
  let p := (j ≫ f) ≫ X.scheme.hom
  have ht : LocallyOfFiniteType p := by dsimp [p]; infer_instance
  have hl := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian (Spec R) := {}
  let V : SmoothScheme k := { scheme := Over.mk p
                              finiteType := ht
                              quasiCompact := inferInstanceAs (QuasiCompact p)
                              noetherian := this
                              smooth := inferInstanceAs (Smooth p)
                              separated := inferInstanceAs (IsSeparated p) }
  exact ⟨V, j, hj, hw, rfl⟩

include G₀ in
theorem cover_point {S : Sieve X} (hs : S ∈ nisnevichTopology X) (x : X.scheme.left) :
    ∃ (W : SmoothScheme k) (f : W ⟶ X), IrreducibleSpace W.scheme.left ∧
      Etale f.left ∧ S f ∧ x ∈ Set.range f.left := by
  let K := MathlibExt.NisSource.AlgebraicGeometry.Scheme.nisnevichTopology.{0}
  have he := (CoverPreserving.of_isContinuous (schemeFunctor (k := k))
    (schemeFunctor.inducedTopology K) K).cover_preserve hs
  obtain ⟨R, hR, hle⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp he
  rw [MathlibExt.NisSource.AlgebraicGeometry.Scheme.mem_nisnevichPrecoverage_iff] at hR
  obtain ⟨W, f, hf, w, hw, _⟩ := hR.2 x
  have ht : Etale f := hR.1 _ hf
  obtain ⟨Y, a, b, ha, hab⟩ := hle _ _ hf
  obtain ⟨V, e, ho, ⟨y, hy⟩, hv⟩ := etale_affine (X := X) f w
  have hb : (e ≫ b) ≫ Y.scheme.hom = V.scheme.hom :=
    calc
      (e ≫ b) ≫ Y.scheme.hom = (e ≫ b) ≫ (a.left ≫ X.scheme.hom) :=
        congrArg ((e ≫ b) ≫ ·) (Over.w a).symm
      _ = ((e ≫ b) ≫ a.left) ≫ X.scheme.hom := (Category.assoc _ _ _).symm
      _ = (e ≫ (b ≫ a.left)) ≫ X.scheme.hom :=
        congrArg (· ≫ X.scheme.hom) (Category.assoc _ _ _)
      _ = V.scheme.hom := (congrArg (fun g => (e ≫ g) ≫ X.scheme.hom) hab.symm).trans hv.symm
  let u : V ⟶ Y := Over.homMk (e ≫ b) hb
  let v : V ⟶ X := u ≫ a
  have hv' : v.left = e ≫ f := by erw [hab]; exact Category.assoc _ _ _
  have het : Etale v.left := by rw [hv']; infer_instance
  let U := componentOpen G₀ V y
  obtain ⟨z, hz⟩ := (show y ∈ Set.range U.ι by rw [U.range_ι]; exact mem_irreducibleComponent)
  refine ⟨_, incl V U.ι ≫ v, component_irred G₀ V y, inferInstanceAs (Etale (U.ι ≫ v.left)),
    S.downward_closed (S.downward_closed ha u) _, z, ?_⟩
  change v.left (U.ι z) = x
  rw [hz, hv', Scheme.Hom.comp_apply, hy]
  exact hw

include G₀ in
theorem common_test (f : Y ⟶ X) (g : Z ⟶ X) (hg : Etale g.left)
    (h : (Set.range f.left ∩ Set.range g.left).Nonempty) :
    ∃ (W : SmoothScheme k) (a : W ⟶ Y) (b : W ⟶ Z), IrreducibleSpace W.scheme.left ∧
      a ≫ f = b ≫ g := by
  obtain ⟨_, ⟨y, rfl⟩, z, hz⟩ := h
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback y z hz.symm
  let p := pullback.fst f.left g.left
  let q := pullback.snd f.left g.left
  obtain ⟨V, e, _, ⟨v, _⟩, he⟩ := etale_affine (X := Y) p w
  let i := incl V (componentOpen G₀ V v).ι
  let a : V ⟶ Y := Over.homMk (e ≫ p) he.symm
  let b : V ⟶ Z := Over.homMk (e ≫ q) (by
    rw [he, ← Over.w f, ← Over.w g, ← Category.assoc, ← Category.assoc,
      Category.assoc e q, Category.assoc e p, pullback.condition])
  refine ⟨_, i ≫ a, i ≫ b, component_irred G₀ V v, ?_⟩
  rw [Category.assoc, Category.assoc]
  apply congrArg (i ≫ ·)
  apply Over.OverMorphism.ext
  change (e ≫ p) ≫ f.left = (e ≫ q) ≫ g.left
  rw [Category.assoc, Category.assoc, pullback.condition]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
