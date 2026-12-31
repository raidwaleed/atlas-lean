/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1048.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Analysis.ErdosProblem1048.PositiveLeOne
import MathlibExt.Analysis.ErdosProblem1048.SmallDiameter

/-!
# The large-component claim of Erdős problem 1048 fails

The historical claim `conjecture` says that for every real `r` with `0 < r < 2`, every monic complex
polynomial of positive degree with all its roots in the closed disc of radius `r` about `0` has a
component of its strict unit sublevel set `{z : ‖f z‖ < 1}` of diameter greater than `2 - r`
(diameters in `[0, ∞]`). `conjecture_refuted` proves its negation with `r = 3 / 2` and
`f = zⁿ - (3 / 2)ⁿ` for a large `n ≥ 1`, a monic polynomial of degree `n` whose roots all have
modulus `3 / 2`: every component of the strict sublevel set lies in a component of the closed
sublevel set `{z : ‖f z‖ ≤ 1}`, and by `smallDiameter_holds` those have diameter less than
`1 / 2 = 2 - r`.
-/

@[expose] public section

open Filter Polynomial

namespace MathlibExt.Analysis.ErdosProblem1048Wanted

/-- The historical large-diameter component claim. -/
def conjecture : Prop :=
  ∀ (r : ℝ) (f : ℂ[X]), 0 < r → r < 2 → f.Monic → f.degree ≥ 1 →
    (∀ z ∈ f.roots, ‖z‖ ≤ r) →
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet f) z)

/-- Its disproof (companion). -/
def disprovedConjecture : Prop := ¬ conjecture

/--
**Negative form of Erdős problem #1048.** This is the statement that for some real `r` with
`0 < r < 2` some monic polynomial `f` of positive degree whose roots `z` all satisfy `‖z‖ ≤ r` has
every connected component of its strict unit sublevel set `{z : ‖f z‖ < 1}` of diameter at most
`2 - r`. Erdős Problems, Problem #1048, records the problem as disproved. Source: Pommerenke [Po61],
per erdosproblems.com/1048, https://www.erdosproblems.com/1048. Moved from
`OpenConjectures/Analysis/ErdosProblem1048`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨n, hsmall, hn⟩ := ((smallDiameter_holds (3 / 2) (by norm_num) (1 / 2)
    (by norm_num)).and (eventually_ge_atTop 1)).exists
  have hn0 : n ≠ 0 := by omega
  have hmonic : ((X : ℂ[X]) ^ n - C (((3 / 2 : ℝ) : ℂ) ^ n)).Monic := monic_X_pow_sub_C _ hn0
  have hdeg : ((X : ℂ[X]) ^ n - C (((3 / 2 : ℝ) : ℂ) ^ n)).degree ≥ 1 := by
    rw [degree_X_pow_sub_C (by omega)]
    exact_mod_cast hn
  have hroots : ∀ z ∈ ((X : ℂ[X]) ^ n - C (((3 / 2 : ℝ) : ℂ) ^ n)).roots, ‖z‖ ≤ 3 / 2 := by
    intro z hz
    rw [mem_roots hmonic.ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C,
      sub_eq_zero] at hz
    have hnorm := congrArg norm hz
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hnorm
    exact ((pow_left_inj₀ (norm_nonneg z) (by norm_num) hn0).1 hnorm).le
  obtain ⟨z, hz, hlt⟩ := h (3 / 2) _ (by norm_num) (by norm_num) hmonic hdeg hroots
  have hsub : openLevelSet ((X : ℂ[X]) ^ n - C (((3 / 2 : ℝ) : ℂ) ^ n)) ⊆
      levelSet ((X : ℂ[X]) ^ n - C (((3 / 2 : ℝ) : ℂ) ^ n)) := fun w hw => by
    simp only [openLevelSet, levelSet, Set.mem_ofPred_eq] at hw ⊢
    exact hw.le
  have hclosed := hsmall _ rfl z (hsub hz)
  have hmono := Metric.ediam_mono (connectedComponentIn_mono z hsub)
  rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num] at hlt
  exact (hlt.trans_le hmono).not_gt hclosed

end MathlibExt.Analysis.ErdosProblem1048Wanted
