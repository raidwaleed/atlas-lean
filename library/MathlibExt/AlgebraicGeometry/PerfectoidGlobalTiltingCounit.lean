/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
import MathlibExt.AlgebraicGeometry.AffineUntiltingFibration
import MathlibExt.AlgebraicGeometry.PerfectoidGlobalTiltingGlobaltiltingunitisiso

/-!
# The tilting counit is an isomorphism

Let `K` be an affine perfectoid untilt whose ring is a field. If relative tilting over `K` is
continuous for the v-topologies and restriction of sheaves along it has a left adjoint, then the
counit of this adjunction is an isomorphism at every v-sheaf of sets on affine perfectoid pairs of
characteristic `p` over the tilt of `K` (`globalTiltingCounitIsIso`). The result for the unit is
`globalTiltingUnitIsIso`.

Reference: P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, Theorem 3.12 and
Definition 8.1.
-/

namespace WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting

open CategoryTheory
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite

/-- The tilting counit is an isomorphism: let $p$ be a prime and $K$ an affine perfectoid untilt
whose ring is a field, and assume the relative tilting functor continuous for the v-topologies and
restriction of sheaves along it (`untiltSheaves`) a right adjoint, with left adjoint `tiltSheaves`.
Then for every v-sheaf of sets $F$ on affine perfectoid pairs of characteristic $p$ over the tilt of
$K$, the counit $\mathrm{tilt}(\mathrm{untilt}\,F) \to F$ of this adjunction is an isomorphism. -/
public theorem globalTiltingCounitIsIso (p : ℕ) [Fact p.Prime]
    (K : AffineUntilting p) (_hK : IsField K.pair.ring)
    [(relativeTilting p K).IsContinuous (relativeVTopology p K)
      ((topology p).over K.tilt.pair)]
    [(untiltSheaves p K).IsRightAdjoint]
    (F : Sheaf ((topology p).over K.tilt.pair) (Type 1)) :
    IsIso ((tiltingCounit p K).app F) := by
  -- The restriction of the counit is a retraction of the unit, which is an isomorphism.
  have : IsIso ((tiltingAdjunction p K).unit.app ((untiltSheaves p K).obj F)) :=
    globalTiltingUnitIsIso p K _hK _
  have : IsIso ((untiltSheaves p K).map ((tiltingCounit p K).app F)) :=
    IsIso.of_isIso_fac_left ((tiltingAdjunction p K).right_triangle_components F)
  -- Every object over the tilt of `K` is isomorphic to the tilt of an untilt over `K`.
  rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _), NatTrans.isIso_iff_isIso_app]
  intro Y
  obtain ⟨V, e, f, h⟩ := AffineUntilting.exists_untilt K Y.unop.hom
  let i : (relativeTilting p K).obj (Over.mk f) ≅ Y.unop := Over.isoMk e h.symm
  rw [NatTrans.isIso_app_iff_of_iso _ i.op]
  exact inferInstanceAs
    (IsIso (((untiltSheaves p K).map ((tiltingCounit p K).app F)).hom.app (.op (Over.mk f))))

end WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting
