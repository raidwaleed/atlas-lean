/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Positivity
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Lower comparison with zero diffusion and drift

With neither diffusion nor drift, the lower comparison is the positivity of a solution of
`u' ≥ -K u` that starts from positive values.
-/

open Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

example {n : ℕ} (M : EntropyModel n) {u : E n → ℝ → ℝ} (hu : IsC21 M.Ω u) {K T : ℝ} (hK : 0 ≤ K)
    (hi : ∀ x ∈ closure M.Ω, 0 < u x 0)
    (hz : ∀ x ∈ frontier M.Ω, ∀ s ∈ Ioo 0 T, normalDeriv M.Ω M.ρ (fun y => u y s) x = 0)
    (hd : ∀ x ∈ M.Ω, ∀ s ∈ Ioo 0 T, -K * u x s ≤ deriv (u x) s) :
    ∀ x ∈ closure M.Ω, ∀ t ∈ Icc 0 T, 0 < u x t := by
  have h₀ (x : E n) : M.divField (fun _ _ => 0) x = 0 := by
    simp [EntropyModel.divField, EntropyModel.dx]
  refine M.neumann_pos (K := K) (a := fun _ _ => 0) (b := fun _ _ _ => 0) hu
    (fun _ _ => ⟨contDiffOn_const, fun _ _ => le_rfl⟩)
    (fun _ _ => ⟨fun _ => contDiffOn_const, fun _ _ => by simp [EntropyModel.normalField],
      fun x _ => by simpa only [h₀] using neg_nonpos.mpr hK⟩) hi hz fun x hx s hs => ?_
  simpa only [zero_mul, h₀, Finset.sum_const_zero, zero_add, zero_sub, neg_mul] using hd x hx s hs
