/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.SplitConformal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Joint-horizon conformal trajectory regions for safe planning

Calibrating the maximum over time of normalized trajectory prediction errors on `n` exchangeable
rollouts gives error balls `‖y_t - ŷ_t‖ ≤ r_t` that hold simultaneously over the whole horizon
with probability at least `1 - α`, and an open-loop plan keeping a margin `r_t` from the
predicted trajectory under a `1`-Lipschitz safety function is then safe at every step with the
same probability. Main's `MathlibExt.Probability.Statistics.SplitConformal.splitConformalThreshold`
is the calibration quantile, and main's
`ofReal_one_sub_le_measure_coe_le_splitConformalThreshold` is split conformal coverage for one
real score.

## Main statement

* `trajectory_conformal_coverage_and_safe_planning`.

## References

* M. Cleaveland, I. Lee, G. J. Pappas and L. Lindemann, *Conformal prediction regions for time
  series using linear complementarity programming*, Proceedings of the AAAI Conference on
  Artificial Intelligence 38(19) (2024), 20984–20992, Section 3 (not read; unverified).
* L. Lindemann, M. Cleaveland, G. Shim and G. J. Pappas, *Safe planning in dynamic environments
  using conformal prediction*, IEEE Robotics and Automation Letters 8(8) (2023), 5116–5123,
  Theorem 1 and Proposition 1 (not read; unverified).
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Probability.Statistics.SplitConformal

/-- **Joint-horizon conformal trajectory regions for safe planning.** Let `H ≥ 1`, `n ≥ 1`,
`α ∈ (0, 1)` and `E = ℝ^d` with the Euclidean norm. The data are `n + 1` pairs `(Yⁱ, Ŷⁱ)` of
trajectories `Yⁱ = (yⁱ_1, …, yⁱ_H)` and fixed-model predictions `Ŷⁱ = (ŷⁱ_1, …, ŷⁱ_H)` in `E^H`,
indexed by `Fin (n + 1)` with the test pair last, and they are exchangeable: their law `μ` is a
probability measure invariant under every permutation of the `n + 1` pairs. Fix per-step
normalization constants `σ_t > 0` and the trajectory nonconformity score
`R = max_t ‖y_t - ŷ_t‖ / σ_t`. Let `q` be the `⌈(1 - α)(n + 1)⌉`-th smallest calibration score
(`splitConformalThreshold`, which is `+∞` when `⌈(1 - α)(n + 1)⌉ > n`) and `r_t = σ_t q`
(`+∞` when `q = +∞`).

1. (Simultaneous horizon coverage.) With probability at least `1 - α`, the test pair satisfies
   `‖y_t - ŷ_t‖ ≤ r_t` for every `t`.
2. (Safe planning transfer.) Let `c : X → E → ℝ` be `1`-Lipschitz in its second argument, and
   let the controller commit to an open-loop plan `(x_1, …, x_H)` computed from the calibration
   data and the test prediction `Ŷⁿ⁺¹` only, so independent of the unobserved test trajectory
   `Yⁿ⁺¹` given them (the plan is a function `plan` of those two inputs). If the plan keeps the
   safety margin `c(x_t, ŷ_t) ≥ r_t` at every step (almost surely), then the true safety
   constraint `c(x_t, y_t) ≥ 0` holds at every step with probability at least `1 - α`. -/
theorem_wanted trajectory_conformal_coverage_and_safe_planning {d H n : ℕ} (hH : 1 ≤ H)
    (hn : 1 ≤ n)
    (μ : Measure (Fin (n + 1) → (Fin H → EuclideanSpace ℝ (Fin d)) ×
      (Fin H → EuclideanSpace ℝ (Fin d)))) [IsProbabilityMeasure μ]
    (hμ : ∀ π : Equiv.Perm (Fin (n + 1)), μ.map (fun ω => ω ∘ π) = μ)
    (σ : Fin H → ℝ) (hσ : ∀ t, 0 < σ t) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let score : (Fin H → EuclideanSpace ℝ (Fin d)) × (Fin H → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p => ⨆ t, ‖p.1 t - p.2 t‖ / σ t
    let q : (Fin (n + 1) → (Fin H → EuclideanSpace ℝ (Fin d)) ×
        (Fin H → EuclideanSpace ℝ (Fin d))) → WithTop ℝ :=
      fun ω => splitConformalThreshold ⌈(1 - α) * (n + 1)⌉₊ (fun i => score (ω i))
    let r : Fin H → (Fin (n + 1) → (Fin H → EuclideanSpace ℝ (Fin d)) ×
        (Fin H → EuclideanSpace ℝ (Fin d))) → WithTop ℝ :=
      fun t ω => (q ω).map (fun x => σ t * x)
    ENNReal.ofReal (1 - α) ≤
        μ {ω | ∀ t, (‖(ω (Fin.last n)).1 t - (ω (Fin.last n)).2 t‖ : WithTop ℝ) ≤ r t ω} ∧
      ∀ {X : Type*} (c : X → EuclideanSpace ℝ (Fin d) → ℝ), (∀ x, LipschitzWith 1 (c x)) →
        ∀ plan : (Fin n → (Fin H → EuclideanSpace ℝ (Fin d)) ×
            (Fin H → EuclideanSpace ℝ (Fin d))) → (Fin H → EuclideanSpace ℝ (Fin d)) →
              Fin H → X,
          (∀ᵐ ω ∂μ, ∀ t, r t ω ≤
            (c (plan (fun i => ω i.castSucc) (ω (Fin.last n)).2 t) ((ω (Fin.last n)).2 t) :
              WithTop ℝ)) →
          ENNReal.ofReal (1 - α) ≤
            μ {ω | ∀ t, 0 ≤ c (plan (fun i => ω i.castSucc) (ω (Fin.last n)).2 t)
              ((ω (Fin.last n)).1 t)}

end MathlibExt.Probability.Statistics.SplitConformal
