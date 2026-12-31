/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.SimplicialSet.NormalizedShuffleRetraction

open CategoryTheory MonoidalCategory
open scoped Simplicial

-- The two standard 1-simplices give a strict split on normalized chains over the integers.
example :
    SSet.normalizedChainShuffle ℤ (Δ[1] : SSet) (Δ[1] : SSet) ≫
      SSet.normalizedChainAlexanderWhitney ℤ (Δ[1] : SSet) (Δ[1] : SSet) = 𝟙 _ :=
  SSet.normalizedChainShuffle_comp_alexanderWhitney ℤ _ _
