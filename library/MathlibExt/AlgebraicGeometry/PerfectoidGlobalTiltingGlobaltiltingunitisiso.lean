/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.Equivalence
import MathlibExt.AlgebraicGeometry.AffineUntiltingFibration
import MathlibExt.AlgebraicGeometry.PerfectoidAffineSections
import MathlibExt.AlgebraicGeometry.PerfectoidRationalModelTilting
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact

/-!
# The tilting unit is an isomorphism

Let `K` be an affine perfectoid untilt. By the lifting properties of the tilting functor
(`tiltFunctor_isGroupoidFibration`), relative tilting is an equivalence from affine perfectoid
untilts over `K` to affine perfectoid pairs of characteristic `p` over the tilt of `K`. The
homeomorphisms between the point spaces of an untilt and of its tilt are natural, so a sieve whose
image under tilting is a v-cover contains a finite family jointly surjective on original points,
and is a v-cover. If relative tilting is continuous, it therefore preserves and reflects covering
sieves, restriction of sheaves along it is an equivalence, and so is its left adjoint. Hence the
unit of the adjunction is an isomorphism. The proof does not use that the ring of `K` is a field.

Reference: P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, Theorem 3.12 and
Definition 8.1.
-/

namespace WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting

open CategoryTheory
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open MathlibExt.AlgebraicGeometry.PerfectoidRationalModelTilting.Internal
open MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
open MathlibExt.RingTheory.CompleteHuberPairModels

/-- A sieve containing a finite family that is jointly surjective on original points is a cover for
the original v-topology. -/
private theorem mem_originalVTopology_of_finite {p : ℕ} [Fact p.Prime] {X : AffineUntilting p}
    {S : Sieve X} {I : Type 1} [Finite I] (U : I → AffineUntilting p) (f : ∀ i, U i ⟶ X)
    (hS : ∀ i, S (f i)) (h : ∀ x : X.pair.toHuberPair.Space,
      ∃ (i : I) (y : (U i).pair.toHuberPair.Space), (f i).original.spa y = x) :
    S ∈ originalVTopology p X := by
  rw [originalVTopology, GrothendieckTopology.mem_sInf]
  intro J hJ
  refine J.superset_covering ?_ (hJ I X U f ?_)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hS i
  · have := Fintype.ofFinite I
    intro W hW
    refine ⟨Finset.univ, fun i ↦ ⟨(f i).original.spa ⁻¹' W,
      W.isOpen.preimage (f i).original.continuous_spa⟩,
      fun i _ ↦ (f i).original.isCompact_preimage_spa W.isOpen hW, Set.ext fun x ↦ ?_⟩
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      obtain ⟨i, y, rfl⟩ := h x
      exact ⟨i, Finset.mem_univ _, y, hx, rfl⟩
    · rintro ⟨i, _, y, hy, rfl⟩
      exact hy

/-- Tilting reflects covering sieves: a sieve on an affine untilt whose image under tilting is a
v-cover of the tilt is a cover for the original v-topology. -/
private theorem mem_originalVTopology_of_functorPushforward {p : ℕ} [Fact p.Prime]
    {X : AffineUntilting p} {S : Sieve X}
    (h : S.functorPushforward (tiltFunctor p) ∈ topology p X.tilt.pair) :
    S ∈ originalVTopology p X := by
  obtain ⟨I, _, U, f, hf, hc⟩ := finiteOnPoints_of_mem p h
  choose Z g k hg he using hf
  refine mem_originalVTopology_of_finite Z g hg fun x ↦ ?_
  obtain ⟨i, y, hy⟩ := hc (X.points.homeomorph x)
  let z : Space p (Z i).tilt.pair := spaceMap p (k i) y
  refine ⟨i, (Z i).points.homeomorph.symm z, X.points.homeomorph.injective ?_⟩
  refine (homeomorph_spa (g i) _).trans
    ((congrArg (g i).tilted.spa ((Z i).points.homeomorph.apply_symm_apply z)).trans ?_)
  rw [← hy, he i]
  rfl

/-- Relative tilting is an equivalence of categories. -/
private theorem isEquivalence_relativeTilting {p : ℕ} [Fact p.Prime] (K : AffineUntilting p) :
    (relativeTilting p K).IsEquivalence where
  faithful := ⟨fun {A B f g} h ↦ by
    obtain ⟨k, -, hk⟩ := (tiltFunctor_isGroupoidFibration p).existsUnique_hom A.hom B.hom
      ((relativeTilting p K).map f).left (Over.w ((relativeTilting p K).map f))
    exact Over.OverMorphism.ext ((hk _ ⟨rfl, Over.w f⟩).trans
      (hk _ ⟨congrArg CommaMorphism.left h.symm, Over.w g⟩).symm)⟩
  full := ⟨fun {A B} h ↦ by
    obtain ⟨k, ⟨hk, hw⟩, -⟩ := (tiltFunctor_isGroupoidFibration p).existsUnique_hom A.hom B.hom
      h.left (Over.w h)
    exact ⟨Over.homMk k hw, Over.OverMorphism.ext hk⟩⟩
  essSurj := ⟨fun Y ↦ by
    obtain ⟨V, e, f, hf⟩ := (tiltFunctor_isGroupoidFibration p).exists_lift Y.hom
    exact ⟨Over.mk f, ⟨Over.isoMk e hf.symm⟩⟩⟩

/-- If relative tilting is continuous for the v-topologies, it is a dense subsite: an equivalence of
categories under which a sieve covers exactly when its image does. -/
private theorem isDenseSubsite_relativeTilting {p : ℕ} [Fact p.Prime] (K : AffineUntilting p)
    [(relativeTilting p K).IsContinuous (relativeVTopology p K) ((topology p).over K.tilt.pair)] :
    (relativeTilting p K).IsDenseSubsite (relativeVTopology p K)
      ((topology p).over K.tilt.pair) := by
  have := isEquivalence_relativeTilting K
  refine ⟨inferInstance, inferInstance, inferInstance, fun {X S} ↦ ⟨fun h ↦ ?_,
    (CoverPreserving.of_isContinuous _ _ _).cover_preserve⟩⟩
  rw [GrothendieckTopology.mem_over_iff] at h
  rw [relativeVTopology, GrothendieckTopology.mem_over_iff]
  refine mem_originalVTopology_of_functorPushforward ?_
  rw [← Sieve.overEquiv_functorPushforward_post]
  exact h

/-- The tilting unit is an isomorphism: let $p$ be a prime and $K$ an affine perfectoid untilt whose
ring is a field, and assume the relative tilting functor continuous for the v-topologies and
restriction of sheaves along it (`untiltSheaves`) a right adjoint, with left adjoint `tiltSheaves`.
Then for every v-sheaf of sets $F$ on affine perfectoid untilts over $K$, the unit
$F \to \mathrm{untilt}(\mathrm{tilt}\,F)$ of this adjunction is an isomorphism. -/
public theorem globalTiltingUnitIsIso (p : ℕ) [Fact p.Prime]
    (K : AffineUntilting p) (_hK : IsField K.pair.ring)
    [(relativeTilting p K).IsContinuous (relativeVTopology p K)
      ((topology p).over K.tilt.pair)]
    [(untiltSheaves p K).IsRightAdjoint]
    (F : Sheaf (relativeVTopology p K) (Type 1)) : IsIso ((tiltingUnit p K).app F) := by
  have := isDenseSubsite_relativeTilting K
  have : (untiltSheaves p K).IsEquivalence :=
    inferInstanceAs ((relativeTilting p K).sheafPushforwardContinuous (Type 1)
      (relativeVTopology p K) ((topology p).over K.tilt.pair)).IsEquivalence
  have : (tiltSheaves p K).IsEquivalence :=
    (tiltingAdjunction p K).isEquivalence_left_of_isEquivalence_right
  unfold tiltingUnit
  infer_instance

end WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting
