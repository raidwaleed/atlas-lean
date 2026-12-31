/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
import MathlibExt.AlgebraicGeometry.PerfectoidRelativeLift
import MathlibExt.AlgebraicGeometry.PerfectoidRationalModelTilting
import Mathlib.CategoryTheory.Sites.CoverPreserving

/-!
# Continuity of relative tilting

Test covering sieves after pullback to affine untilts equipped with a map to the base field.
Lifting an overlap gives both the covering condition for the generators and compatibility
of families on arbitrary presieves in the slice.

This result is due to P. Scholze, *Perfectoid spaces*, arXiv:1111.4914 (not read; unverified), and
*Étale cohomology of diamonds*, arXiv:1709.07343 (not read; unverified).
-/

noncomputable section

open CategoryTheory MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite

namespace MathlibExt.AlgebraicGeometry.PerfectoidRelativeLift

open TopologicalSpace PerfectoidRationalModelTilting.Internal

variable {p : ℕ} [Fact p.Prime] {K : AffineUntilting p}

private theorem tilt_cover {ι : Type 1} {P : AffineUntilting p} {U : ι → AffineUntilting p}
    (f : ∀ i, U i ⟶ P) (hf : IsOriginalVCover p P U f) :
    IsVCover p P.tilt.pair (fun i ↦ (U i).tilt.pair) (fun i ↦ (f i).tilted) := by
  intro W hW
  let e := P.points.homeomorph
  let V : Opens P.pair.toHuberPair.Space := ⟨e ⁻¹' W, W.isOpen.preimage e.continuous⟩
  obtain ⟨J, A, hA, ha⟩ := hf V (e.isCompact_preimage.mpr hW)
  refine ⟨J, fun i ↦ ⟨(U i).points.homeomorph '' A i,
    (U i).points.homeomorph.isOpenMap _ (A i).isOpen⟩, ?_, ?_⟩
  · exact fun i hi ↦ (hA i hi).image (U i).points.homeomorph.continuous
  · ext x
    constructor
    · intro hx
      have hx' : e.symm x ∈ (V : Set _) := by
        change e (e.symm x) ∈ (W : Set _)
        rwa [e.apply_symm_apply]
      rw [ha] at hx'
      obtain ⟨i, hi, y, hy, he⟩ := Set.mem_iUnion₂.mp hx'
      exact Set.mem_iUnion₂.mpr ⟨i, hi, _, ⟨y, hy, rfl⟩,
        (homeomorph_spa (f i) y).symm.trans ((congrArg e he).trans (e.apply_symm_apply x))⟩
    · intro hx
      obtain ⟨i, hi, _, ⟨y, hy, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp hx
      have hv : (f i).original.spa y ∈ (V : Set _) :=
        ha.symm ▸ Set.mem_iUnion₂.mpr ⟨i, hi, y, hy, rfl⟩
      change P.points.homeomorph ((f i).original.spa y) ∈ (W : Set _) at hv
      rwa [homeomorph_spa] at hv

/-- Test a sieve after each base change to an object admitting a map to K. -/
private def tests (K : AffineUntilting p) : GrothendieckTopology (AffineUntilting p) where
  sieves P := {S | ∀ (X : AffineUntilting p) (_ : X ⟶ K) (u : X ⟶ P),
    (S.pullback u).functorPushforward (tiltFunctor p) ∈ topology p X.tilt.pair}
  top_mem' _ := by
    intro X _ u
    rw [Sieve.pullback_top, Sieve.functorPushforward_top]
    exact (topology p).top_mem _
  pullback_stable' := by
    intro P Q S f hS X r u
    rw [← Sieve.pullback_comp]
    exact hS X r (u ≫ f)
  transitive' := by
    intro P S hS R hR X r u
    refine (topology p).transitive (hS X r u) _ ?_
    rintro T _ ⟨V, b, z, hb, rfl⟩
    have hr := hR (Y := V) (f := b ≫ u) hb V (b ≫ r) (𝟙 V)
    rw [Sieve.pullback_id, Sieve.pullback_comp] at hr
    erw [Sieve.pullback_comp (f := (tiltFunctor p).map b) (g := z)]
    exact (topology p).pullback_stable z ((topology p).superset_covering
      (Sieve.functorPushforward_pullback_le (tiltFunctor p) b (R.pullback u)) hr)

private theorem original_le_tests (hK : IsField K.pair.ring) : originalVTopology p ≤ tests K := by
  apply sInf_le
  intro ι P U f hf X r u
  have hcov := cover_mem p _ _ _ (tilt_cover f hf)
  refine (topology p).superset_covering ?_ ((topology p).pullback_stable u.tilted hcov)
  intro C g hg
  obtain ⟨i, g', e⟩ := (Sieve.mem_ofArrows_iff _ _ (g ≫ u.tilted)).mp hg
  obtain ⟨Z, a, b, j, h, ha, _⟩ := lift_overlap hK r u (f i) g g' e
  exact ⟨Z, a, j, (Sieve.mem_ofArrows_iff U f _).mpr ⟨i, b, h⟩, ha.symm⟩

private theorem covers (hK : IsField K.pair.ring) :
    CoverPreserving (relativeVTopology p K) ((topology p).over K.tilt.pair)
      (relativeTilting p K) where
  cover_preserve {X} S hs := by
    rw [relativeVTopology, GrothendieckTopology.mem_over_iff] at hs
    have h := original_le_tests hK _ hs X.left X.hom (𝟙 _)
    rw [Sieve.pullback_id] at h
    rw [relativeTilting, GrothendieckTopology.mem_over_iff]
    erw [Sieve.overEquiv_functorPushforward_post (tiltFunctor p)]
    exact h

private theorem compatible_families (hK : IsField K.pair.ring) :
    CompatiblePreserving.{1} ((topology p).over K.tilt.pair) (relativeTilting p K) := by
  constructor
  intro G Z R x hx X Y W g g' u v hu hv e
  obtain ⟨T, a, b, j, he, ha, hb⟩ := lift_overlap hK X.hom u.left v.left g.left g'.left
    (congrArg Over.Hom.left e)
  let V : Over K := Over.mk (a ≫ X.hom)
  let l : V ⟶ X := Over.homMk a rfl
  have he' : b ≫ Y.hom = a ≫ X.hom := by
    rw [← Over.w u, ← Over.w v, ← Category.assoc, ← Category.assoc, he]
  let m : V ⟶ Y := Over.homMk b he'
  have hcomp : l ≫ u = m ≫ v := Over.OverMorphism.ext he
  let F := relativeTilting p K
  have hj : j ≫ (F.obj V).hom = W.hom := by
    change j ≫ (a.tilted ≫ X.hom.tilted) = _
    rw [← Category.assoc, ha]
    exact Over.w g
  let i : W ⟶ F.obj V := Over.homMk j hj
  have hg : i ≫ F.map l = g := Over.OverMorphism.ext ha
  have hg' : i ≫ F.map m = g' := Over.OverMorphism.ext hb
  rw [← hg, ← hg', op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg (G.obj.map i.op) (hx l m hu hv hcomp)

end MathlibExt.AlgebraicGeometry.PerfectoidRelativeLift

namespace WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting

open MathlibExt.AlgebraicGeometry.PerfectoidRelativeLift

/-- Relative tilting is continuous for the v-topologies: let $p$ be a prime and $K$ an affine
perfectoid untilt whose ring is a field. Then the relative tilting functor, from affine perfectoid
untilts over $K$, with the v-topology of covers of their original spaces, to affine perfectoid pairs
of characteristic $p$ over the tilt of $K$, with the v-topology, is continuous. -/
public theorem relativeTiltingContinuous (p : ℕ) [Fact p.Prime]
    (K : AffineUntilting p) (_hK : IsField K.pair.ring) :
    (relativeTilting p K).IsContinuous (relativeVTopology p K)
      ((topology p).over K.tilt.pair) :=
  Functor.isContinuous_of_coverPreserving (compatible_families _hK) (covers _hK)

end WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting
