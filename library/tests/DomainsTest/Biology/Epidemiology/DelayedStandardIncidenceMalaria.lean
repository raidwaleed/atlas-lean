/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DelayedStandardIncidenceMalaria
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tests for `Domains.Biology.Epidemiology.DelayedStandardIncidenceMalaria`: the constant path
at the disease-free equilibrium is a solution of the delayed malaria model, so the stability
notions are not vacuous, and the basic reproduction number is below `1` exactly when
$c k b < m^2 n$. -/

namespace DomainsTest.Biology.Epidemiology.DelayedStandardIncidenceMalaria

open Set
open Domains.Biology.Epidemiology.DelayedMalaria
open Domains.Biology.Epidemiology.DelayedStandardIncidenceMalaria

variable (p : Parameters)

/-- The constant path at the disease-free equilibrium solves the model with itself as history. -/
example : p.Solution (fun _ ↦ diseaseFree p) (fun _ ↦ diseaseFree p) := by
  have hm := p.hm.ne'
  have hn := p.hn.ne'
  have hfield : p.field (diseaseFree p) (diseaseFree p) = 0 := by
    funext i
    fin_cases i <;>
      simp [Parameters.field, Parameters.hostFlow, Parameters.vectorFlow, fraction, total,
        diseaseFree, Parameters.H, Parameters.K] <;> field_simp <;> ring
  refine ⟨⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ ?_⟩, fun _ _ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · change HasDerivWithinAt (fun _ : ℝ ↦ diseaseFree p) (p.field (diseaseFree p) (diseaseFree p))
      _ _
    rw [hfield]
    exact hasDerivWithinAt_const _ _ _
  · have := p.H_pos.le
    have := p.K_pos.le
    fin_cases i <;> simp [diseaseFree] <;> assumption
  · simpa [total, diseaseFree] using p.K_pos

/-- The basic reproduction number is below `1` exactly when $c k b < m^2 n$. -/
example : p.R₀ < 1 ↔ p.c * p.k * p.b < p.m ^ 2 * p.n := by
  have := p.hm
  have := p.hn
  rw [Parameters.R₀, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]

end DomainsTest.Biology.Epidemiology.DelayedStandardIncidenceMalaria
