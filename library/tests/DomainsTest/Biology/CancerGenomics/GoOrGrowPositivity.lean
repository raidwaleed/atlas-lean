/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CancerGenomics.GoOrGrowPositivity
import DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis

/-!
# Positive regularized solutions on the one-dimensional unit ball

The constant steady state satisfies the hypotheses of the positivity theorem. With constant-one
data and unit parameters, the bounds `1`, `1` and `2` hold for every classical solution of the
regularized problem.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
open DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis

example : ∀ x ∈ closure ball1, ∀ t : ℝ, 0 ≤ t →
    0 < (1 / 4 : ℝ) ∧ 0 < (1 / 4 : ℝ) ∧ 0 < (1 / 4 : ℝ) :=
  isClassicalSolutionReg_steady.pos isSmoothBoundedDomain_ball1 diffusivityAssumption_one
    (by norm_num) (by norm_num) fun _ _ => by norm_num

example : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ m p v : E 1 → ℝ → ℝ,
    IsClassicalSolutionReg ball1 ballFn P₁ (fun _ _ _ => 1) 3 ε (fun _ => 1) (fun _ => 1)
      (fun _ => 1) m p v →
    ∀ t, 0 ≤ t → (∀ x ∈ closure ball1, p x t ≤ 1 ∧ v x t ≤ 1) ∧ (∫ x in ball1, m x t) ≤ 2 := by
  obtain ⟨hn, hΩ, hD, h₀, hθ, hε, hb, hm, hd, hs⟩ := wanted_hypotheses_satisfiable
  have h := (exists_globalWeakSolution_and_regularized_bounds hn.1 hn.2 hΩ P₁ hD h₀ hθ hε hb hb hm
    one_pos hd hs).2
  simpa only [pBound_one, vBound_one, massBound_one] using h
