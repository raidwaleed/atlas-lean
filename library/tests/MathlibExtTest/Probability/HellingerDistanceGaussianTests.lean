/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HellingerDistanceGaussian
import Mathlib.Tactic

/-!
# Tests for the Hellinger distance between Gaussian laws

* Two Gaussian laws with the same mean are at Hellinger distance $0$, read off the formula. This
  example assumes a variance $v > 0$.
* For $N(0, 1)$ and $N(2, 1)$, twice the squared distance is $2 (1 - e^{-1/2})$, and it is at most
  $1$. This example assumes nothing: the laws are given explicitly.
* Pairing with a fixed observation keeps the distance. This example assumes two finite measures on
  $\mathbb R$.
-/

namespace MathlibExtTest.HellingerDistanceGaussian

open MeasureTheory ProbabilityTheory MathlibExt.Probability.HellingerDistance
open scoped NNReal

/-- For a real number $a$ and a variance $v > 0$, the squared Hellinger distance between $N(a, v)$
and itself is $0$, by the formula $1 - e^{-(a - a)^2/(8 v)}$. -/
example (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hellingerDist (gaussianReal a v) (gaussianReal a v) ^ 2 = 0 := by
  simp [hellingerDist_gaussianReal_sq a a hv]

/-- Twice the squared Hellinger distance between $N(0, 1)$ and $N(2, 1)$ is $2 (1 - e^{-1/2})$,
and it is at most $1$. -/
example : 2 * hellingerDist (gaussianReal 0 1) (gaussianReal 2 1) ^ 2 = 2 * (1 - Real.exp (-1 / 2))
    ∧ 2 * hellingerDist (gaussianReal 0 1) (gaussianReal 2 1) ^ 2 ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [hellingerDist_gaussianReal_sq 0 2 one_ne_zero]
    norm_num
  · have h := two_mul_hellingerDist_sq_gaussianReal_le 0 2 (v := 1) one_ne_zero
    norm_num at h ⊢
    exact h

/-- For two finite measures on $\mathbb R$, pairing every point with a fixed observation keeps their
Hellinger distance. -/
example (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerDist (μ.map fun x => (x, ())) (ν.map fun x => (x, ())) = hellingerDist μ ν :=
  hellingerDist_map (measurableEmbedding_prod_mk_right ()) μ ν

end MathlibExtTest.HellingerDistanceGaussian
