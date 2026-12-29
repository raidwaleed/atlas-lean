/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NoncrossingPartition.Mobius

open IncidenceAlgebra NoncrossingPartition

attribute [local instance] Fintype.toLocallyFiniteOrder

open Classical in
example : mu ℤ (⊥ : NoncrossingPartition 1) ⊤ = 1 := by
  rw [mu_bot_top 1 (by decide)]
  simp

-- Four points are the first case where forbidding crossings changes the Möbius number.
open Classical in
example : mu ℤ (⊥ : NoncrossingPartition 4) ⊤ = -5 := by
  rw [mu_bot_top 4 (by decide), catalan_eq_centralBinom_div]
  decide
