/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RankOneWords

/-! # Products of powers separated by rank-one matrices -/

open MathlibExt Matrix

-- Two interior powers give two scalar pairings, leaving the outside powers in order.
example {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (l j k r : ℕ) :
    let A := vecMulVec u v
    B ^ l * A * B ^ j * A * B ^ k * A * B ^ r =
      ((v ⬝ᵥ (B ^ j *ᵥ u)) * (v ⬝ᵥ (B ^ k *ᵥ u))) • (B ^ l * A * B ^ r) := by
  simpa [mul_assoc] using collapse_rankOne_runs_real hn B u v hu hv l r [j, k]

-- An adjacent pair kills the whole word if the corresponding pairing vanishes.
example {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (h : v ⬝ᵥ u = 0)
    (l j r : ℕ) :
    let A := vecMulVec u v
    B ^ l * A * A * B ^ j * A * B ^ r = 0 := by
  simpa [h, mul_assoc] using collapse_rankOne_runs B u v l r [0, j]
