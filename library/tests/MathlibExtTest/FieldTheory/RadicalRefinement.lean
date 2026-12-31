/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.RadicalRefinement
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

/-! # Tests for prime-exponent refinement of radical towers -/

open IntermediateField RadicalRefinement

-- For exponent one the witness itself has no steps.
example {F L : Type*} [Field F] [Field L] [Algebra F L]
    (K : IntermediateField F L) (u : L) (hu : u ∈ K) :
    ∃ S : RadicalTower K L, S.K (Fin.last S.m) = adjoin K {u} ∧ S.m = 0 := by
  obtain ⟨S, hS, hm, -⟩ := (prime_refinement (F := F) (L := L)).1 K u 1 one_pos
    (by simpa only [pow_one] using hu)
  exact ⟨S, hS, hm rfl⟩

-- A fourth-power step adjoining i over ℝ can be refined even though i² is already real.
example : ∃ S : RadicalTower ℝ ℂ, S.K (Fin.last S.m) = adjoin ℝ {Complex.I} ∧
    ∀ i, (S.n i).Prime ∧ ∃ j : ℕ, 0 < j ∧ S.u i = Complex.I ^ j := by
  let T : RadicalTower ℝ ℂ := {
    m := 1
    K := ![⊥, adjoin ℝ {Complex.I}]
    u := fun _ => Complex.I
    n := fun _ => 4
    K_zero := rfl
    u_mem := fun i => by fin_cases i; exact mem_adjoin_simple_self ℝ Complex.I
    n_pos := fun _ => by decide
    K_succ := fun i => by
      fin_cases i
      change adjoin ℝ {Complex.I} =
        adjoin ℝ (insert Complex.I ((⊥ : IntermediateField ℝ ℂ) : Set ℂ))
      rw [← Set.union_singleton, adjoin_union, adjoin_self, bot_sup_eq]
    pow_mem := fun i => by
      fin_cases i
      change Complex.I ^ 4 ∈ (⊥ : IntermediateField ℝ ℂ)
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq, neg_sq, one_pow]
      exact one_mem _ }
  obtain ⟨S, hS, hs⟩ := (prime_refinement (F := ℝ) (L := ℂ)).2 T
  refine ⟨S, hS, fun i => ?_⟩
  obtain ⟨hp, _, j, hj, he⟩ := hs i
  exact ⟨hp, j, hj, he⟩
