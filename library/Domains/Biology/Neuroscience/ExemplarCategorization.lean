/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exemplar categorization with attention-weighted similarity

Nosofsky's exemplar model (the generalized context model) classifies a probe by comparing it with
remembered exemplars. Distances in the psychological space are weighted Minkowski distances, in
which attention weights stretch or shrink the axes; similarity decays exponentially (or as a
Gaussian) in distance; and the probe is put into a category with probability proportional to the
biased summed similarity to that category's exemplars.

## Main definitions

* `Parameters`: the Minkowski exponent `r ≥ 1`, the sensitivity `c > 0`, attention weights in
  `(0, 1)` summing to one and the similarity exponent `p ∈ {1, 2}`.
* `Parameters.distance`, `Parameters.similarity` and `Parameters.choiceProb`.

## Main results

* `Parameters.choiceProb_smul_bias`: multiplying every response bias by the same positive
  constant leaves the classification probabilities unchanged.

## References

* R. M. Nosofsky, *Attention, similarity, and the identification–categorization relationship*,
  Journal of Experimental Psychology: General 115 (1986), 39–57.
* D. L. Medin and M. M. Schaffer, *Context theory of classification learning*, Psychological
  Review 85 (1978), 207–238.
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Neuroscience.ExemplarCategorization

open Finset

/-- **Parameters of the attention-weighted exemplar model** on an `N`-dimensional psychological
space: a Minkowski exponent `r ≥ 1`, a scale (sensitivity) parameter `c > 0`, attention weights
`0 < w k < 1` with `∑ k, w k = 1`, and a similarity exponent `p ∈ {1, 2}` (exponential decay for
`p = 1`, Gaussian for `p = 2`). -/
structure Parameters (N : ℕ) where
  /-- The Minkowski exponent. -/
  r : ℝ
  /-- The scale (sensitivity) parameter. -/
  c : ℝ
  /-- The attention weights of the coordinates. -/
  w : Fin N → ℝ
  /-- The similarity exponent. -/
  p : ℕ
  one_le_r : 1 ≤ r
  c_pos : 0 < c
  w_pos : ∀ k, 0 < w k
  w_lt_one : ∀ k, w k < 1
  sum_w : ∑ k, w k = 1
  p_mem : p = 1 ∨ p = 2

namespace Parameters

variable {N : ℕ} (P : Parameters N)

/-- The **attention-weighted distance** `c (∑ₖ wₖ |xₖ - yₖ|^r)^{1/r}` between two points of the
psychological space. -/
def distance (x y : Fin N → ℝ) : ℝ :=
  P.c * (∑ k, P.w k * |x k - y k| ^ P.r) ^ (1 / P.r)

/-- The **similarity** `exp(-d^p)` of two points at attention-weighted distance `d`. -/
def similarity (x y : Fin N → ℝ) : ℝ :=
  Real.exp (-(P.distance x y ^ P.p))

/-- The **probability that the probe `s` is classified in category `J`**:
`b_J ∑_{j ∈ C_J} η(s, x_j) / ∑_K b_K ∑_{k ∈ C_K} η(s, x_k)`, for response biases `b` (positive
in the model; the formula is defined for any real biases), stored exemplars indexed by a finite
type `E` at positions `x j`, and the partition of the exemplars into the categories `C_K` given
by their labels `cat j`. -/
def choiceProb {E : Type*} [Fintype E] {m : ℕ} (b : Fin m → ℝ) (x : E → Fin N → ℝ)
    (cat : E → Fin m) (s : Fin N → ℝ) (J : Fin m) : ℝ :=
  b J * (∑ j ∈ univ.filter (fun j => cat j = J), P.similarity s (x j)) /
    ∑ K, b K * ∑ j ∈ univ.filter (fun j => cat j = K), P.similarity s (x j)

/-- **Bias scaling.** Multiplying every response bias by the same positive constant leaves the
classification probabilities unchanged. -/
theorem choiceProb_smul_bias {E : Type*} [Fintype E] {m : ℕ} (b : Fin m → ℝ)
    (x : E → Fin N → ℝ) (cat : E → Fin m) (s : Fin N → ℝ) (J : Fin m) {a : ℝ} (ha : 0 < a) :
    P.choiceProb (fun K => a * b K) x cat s J = P.choiceProb b x cat s J := by
  unfold choiceProb
  rw [show (∑ K, a * b K * ∑ j ∈ univ.filter (fun j => cat j = K), P.similarity s (x j)) =
      a * ∑ K, b K * ∑ j ∈ univ.filter (fun j => cat j = K), P.similarity s (x j) by
    rw [mul_sum]
    exact sum_congr rfl fun K _ => mul_assoc _ _ _]
  rw [mul_assoc, mul_div_mul_left _ _ ha.ne']

end Parameters

end Domains.Biology.Neuroscience.ExemplarCategorization
