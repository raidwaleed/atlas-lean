/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.StrongConvergenceAtLowerExponents

/-!
# Test for strong convergence below the exponent of weak convergence

On the unit interval, a sequence that converges weakly in `L⁴` and almost everywhere to the same
function converges to it in `L²`.
-/

@[expose] public section

namespace MathlibExtTest.MeasureTheory.StrongConvergenceAtLowerExponents

open Filter _root_.MeasureTheory
open scoped ENNReal Topology

private instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

example (u : ℕ → Lp ℝ 4 (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1)))
    (f : Lp ℝ 4 (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1)))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp ℝ 4 (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))),
      Tendsto (fun j => ℓ (u j)) atTop (𝓝 (ℓ f)))
    (hae : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1),
      Tendsto (fun j => u j x) atTop (𝓝 (f x))) :
    Tendsto (fun j => eLpNorm (fun x => u j x - f x) 2
      (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))) atTop (𝓝 0) :=
  tendsto_eLpNorm_sub_of_weak_tendsto_of_ae_tendsto measurableSet_Icc.nullMeasurableSet
    isCompact_Icc.measure_lt_top (by norm_num) (by norm_num) hweak hae 2 (by norm_num) (by norm_num)

end MathlibExtTest.MeasureTheory.StrongConvergenceAtLowerExponents
