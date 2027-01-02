/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidRelativeContinuity

/-! # Restriction of v-sheaves along relative tilting -/

open CategoryTheory MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting

variable {p : ℕ} [Fact p.Prime] (K : AffineUntilting p) (hK : IsField K.pair.ring)

include hK in
example (G : Sheaf ((topology p).over K.tilt.pair) (Type 1)) :
    Presieve.IsSheaf (relativeVTopology p K) ((relativeTilting p K).op ⋙ G.obj) := by
  have := relativeTiltingContinuous p K hK
  exact (relativeTilting p K).op_comp_isSheaf_of_types _ _ G
