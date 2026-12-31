/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.WeightedConformal
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Non-exchangeable weighted conformal coverage bound via total variation

For arbitrary (not necessarily exchangeable) data `Z₁, …, Z_{n+1}` and split conformal scores
from a fixed score function, the weighted conformal prediction set with fixed weights covers the
test response with probability at least `1 - α` minus the weighted sum of the total variation
distances between the score vector and its swaps with the test point. For exchangeable data
these distances vanish and the `1 - α` bound is recovered. Main's
`MathlibExt.Probability.Statistics.WeightedConformal.weightedQuantile` is the quantile of
`∑ᵢ w̃ᵢ δ_{Rᵢ} + w̃_{n+1} δ_{+∞}`.

## Main statement

* `coverage_ge_sub_weighted_tvDist`.

## References

* Rina Foygel Barber, Emmanuel J. Candès, Aaditya Ramdas and Ryan J. Tibshirani, *Conformal
  prediction beyond exchangeability*, Annals of Statistics 51(2) (2023), 816–845, Theorem 2
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.TotalVariationDistance

namespace MathlibExt.Probability.Statistics.WeightedConformal

/-- **Non-exchangeable weighted conformal coverage bound via total variation** (Barber, Candès,
Ramdas and Tibshirani 2023, Theorem 2). Let `n ≥ 1` and let `μ` be any probability law of the data
`Z = (Z₁, …, Z_{n+1})`, `Zᵢ = (Xᵢ, Yᵢ) ∈ 𝒳 × 𝒴` (indexed by `Fin (n + 1)`, the test point last),
not necessarily exchangeable. Let `s : 𝒳 × 𝒴 → ℝ` be a fixed measurable score function and
`R(Z) = (s(Z₁), …, s(Z_{n+1}))`. Fix weights `w₁, …, wₙ ∈ [0, 1]` and `w_{n+1} = 1`, normalized
as `w̃ᵢ = wᵢ / (∑ⱼ wⱼ + 1)`. For `0 < α < 1`, the weighted conformal prediction set at the test
covariate keeps the `y` with `s(X_{n+1}, y) ≤ Q_{1-α}(∑ᵢ w̃ᵢ δ_{Rᵢ} + w̃_{n+1} δ_{+∞})`
(`weightedQuantile`), so it covers `Y_{n+1}` exactly when `R_{n+1}` is at most that quantile.
Let `Z⁽ⁱ⁾` swap `Zᵢ` and `Z_{n+1}`. Then

1. `Pr(Y_{n+1} ∈ Ĉₙ(X_{n+1})) ≥ 1 - α - ∑ᵢ w̃ᵢ d_TV(R(Z), R(Z⁽ⁱ⁾))`, with `d_TV` the total
   variation distance `sup_A |P(A) - Q(A)|` of the laws of the two score vectors
   (`totalVariationDist`);
2. if `Z` is exchangeable (`μ` is invariant under every permutation of the coordinates), every
   `d_TV(R(Z), R(Z⁽ⁱ⁾))` is `0` and `Pr(Y_{n+1} ∈ Ĉₙ(X_{n+1})) ≥ 1 - α`. -/
theorem_wanted coverage_ge_sub_weighted_tvDist {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (n : ℕ) (hn : 1 ≤ n) (μ : Measure (Fin (n + 1) → 𝒳 × 𝒴))
    [IsProbabilityMeasure μ] {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let w' : Fin n → ℝ := fun i => w i / (∑ j, w j + 1)
    let R : (Fin (n + 1) → 𝒳 × 𝒴) → Fin (n + 1) → ℝ := fun Z k => s (Z k)
    let swapTest : Fin n → (Fin (n + 1) → 𝒳 × 𝒴) → Fin (n + 1) → 𝒳 × 𝒴 :=
      fun i Z => Z ∘ Equiv.swap i.castSucc (Fin.last n)
    let covered : Set (Fin (n + 1) → 𝒳 × 𝒴) :=
      {Z | (s (Z (Fin.last n)) : WithTop ℝ) ≤
        weightedQuantile (1 - α) (fun i : Fin n => s (Z i.castSucc)) w'}
    (1 - α - ∑ i, w' i * totalVariationDist (μ.map R) (μ.map (R ∘ swapTest i)) ≤
      (μ covered).toReal) ∧
    ((∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun Z => Z ∘ σ) = μ) →
      (∀ i, totalVariationDist (μ.map R) (μ.map (R ∘ swapTest i)) = 0) ∧
        1 - α ≤ (μ covered).toReal)

end MathlibExt.Probability.Statistics.WeightedConformal
