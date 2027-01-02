/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
import MathlibExt.AlgebraicGeometry.AffineUntiltingFibration
import MathlibExt.AlgebraicGeometry.AffineUntiltingLifts

/-!
# Relative tilting is an equivalence

For an affine perfectoid untilt `K`, relative tilting is an equivalence from the category of affine
untilts over `K` to the category of affine perfectoid pairs of characteristic `p` over the tilt of
`K` (`relativeTilting_isEquivalence`). It is faithful because a morphism of untilts is determined by
its tilt, full because morphisms of tilts over the tilt of `K` lift, and essentially surjective
because every affine perfectoid pair over the tilt of `K` is isomorphic to the tilt of an untilt
over `K`.

Reference: P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, Theorem 3.13, p. 17.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry

/-- For a prime `p` and every affine perfectoid untilt `K`, relative tilting is an equivalence of
categories from affine perfectoid untilts over `K` to affine perfectoid pairs of characteristic `p`
over the tilt of `K`. -/
theorem relativeTilting_isEquivalence (p : ℕ) [Fact p.Prime] (K : AffineUntilting p) :
    (relativeTilting p K).IsEquivalence where
  faithful := ⟨fun {V W f g} h => Over.OverMorphism.ext
    (AffineUntilting.hom_ext_of_tilted (congrArg CommaMorphism.left h))⟩
  full := ⟨fun {V W} h => by
    obtain ⟨k, hk⟩ := AffineUntilting.exists_hom_tilted_eq V.hom W.hom h.left (Over.w h)
    have hw : k ≫ W.hom = V.hom := AffineUntilting.hom_ext_of_tilted (by
      change k.tilted ≫ W.hom.tilted = V.hom.tilted
      rw [hk]
      exact Over.w h)
    exact ⟨Over.homMk k hw, Over.OverMorphism.ext hk⟩⟩
  essSurj := ⟨fun P => by
    obtain ⟨V, e, f, hf⟩ := K.exists_untilt P.hom
    exact ⟨Over.mk f, ⟨Over.isoMk e hf.symm⟩⟩⟩

end MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry

namespace WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting

open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry

/-- The tilting equivalence over a perfectoid field: let $p$ be a prime and $K$ an affine perfectoid
untilt whose ring is a field. Then there is an equivalence of categories, from affine perfectoid
untilts over $K$ to affine perfectoid pairs of characteristic $p$ over the tilt of $K$, whose
functor is relative tilting (`relativeTilting`). -/
def relativeTiltingEquivalence (p : ℕ) [Fact p.Prime]
    (K : AffineUntilting p) (_hK : IsField K.pair.ring) :
    {e : RelativeAffine p K ≌ Over K.tilt.pair // e.functor = relativeTilting p K} :=
  haveI := relativeTilting_isEquivalence p K
  ⟨(relativeTilting p K).asEquivalence, rfl⟩

end WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting
