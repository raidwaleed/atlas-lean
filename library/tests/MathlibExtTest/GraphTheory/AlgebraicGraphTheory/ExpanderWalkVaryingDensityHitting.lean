/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AlgebraicGraphTheory.ExpanderWalkVaryingDensityHitting
import Mathlib.Tactic

/-! # The product hitting bound on a two-vertex perfect mixer

The complete graph with loops on two vertices, with the label `b` at `v` leading to `v xor b`,
has normalized walk equal to the mean, so its spectral expansion is `0`. The product bound then
gives `√β₀ · ∏ √βᵢ` for varying targets and `β ^ ((t + 1) / 2)` for a single target. The last
example uses the generic choice `λ' = 1`, valid for every regular multigraph. -/

open Finset MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open scoped BigOperators

/-- Two vertices; label `b` at `v` leads to `v xor b` and carries label `b` there. -/
private def mixer : RotationMap Bool Bool where
  rot p := (xor p.1 p.2, p.2)
  rot_rot := by rintro ⟨u, b⟩; cases u <;> cases b <;> rfl

private lemma mixer_walkLambda : mixer.walkLambda = 0 := by
  have hb : mixer.IsWalkBound 0 := by
    refine ⟨le_rfl, fun f hf => ?_⟩
    have hW : ∀ v, mixer.normalizedWalk f v = 0 := by
      have hs : f true + f false = 0 := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool] at hf
        simpa using hf
      intro v
      cases v <;> simp [normalizedWalk, mixer] <;> linarith
    simp [hW]
  exact le_antisymm (mixer.walkLambda_le_of_bound hb) mixer.walkLambda_mem_unitInterval.1

/-- Exactly one of the eight two-step trajectories stays in `{true}`: probability `1/8`. -/
example : (Finset.univ.filter fun p : Bool × (Fin 2 → Bool) =>
    ∀ i : Fin 3, mixer.walkEnd p.1 ((List.ofFn p.2).take i) ∈ ({true} : Finset Bool)).card = 1 := by
  decide

/-- Varying targets `V`, `{true}`, `{false}`: the bound is `1 · √(1/2) · √(1/2) = 1/2`. -/
example : ((Finset.univ.filter fun p : Bool × (Fin 2 → Bool) =>
    ∀ i : Fin 3, mixer.walkEnd p.1 ((List.ofFn p.2).take i) ∈
      (![Finset.univ, {true}, {false}] : Fin 3 → Finset Bool) i).card : ℝ) /
      Fintype.card (Bool × (Fin 2 → Bool)) ≤ 1 / 2 := by
  have h := (mixer.walkEnd_forall_mem_prob_le 2).1 ![Finset.univ, {true}, {false}]
  refine h.trans_eq ?_
  rw [mixer_walkLambda, Fin.prod_univ_two]
  norm_num
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- A single target `{true}` of density `1/2` over three visits, with `λ' = λ = 0`. -/
example : ((Finset.univ.filter fun p : Bool × (Fin 2 → Bool) =>
    ∀ i : Fin 3, mixer.walkEnd p.1 ((List.ofFn p.2).take i) ∈ ({true} : Finset Bool)).card : ℝ) /
      Fintype.card (Bool × (Fin 2 → Bool)) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
  have h := (mixer.walkEnd_forall_mem_prob_le 2).2 {true} 0 mixer_walkLambda.le
  refine h.trans_eq ?_
  norm_num

/-- For any regular multigraph of positive degree, `λ' = 1` is admissible. -/
example {V L : Type*} [Fintype V] [Nonempty V] [Fintype L] [Nonempty L] [DecidableEq V]
    (G : RotationMap V L) (t : ℕ) (B : Finset V) :
    ((Finset.univ.filter fun p : V × (Fin t → L) =>
        ∀ i : Fin (t + 1), G.walkEnd p.1 ((List.ofFn p.2).take i) ∈ B).card : ℝ) /
        Fintype.card (V × (Fin t → L)) ≤
      ((B.card : ℝ) / Fintype.card V + 1) ^ (((t : ℝ) + 1) / 2) := by
  have h := (G.walkEnd_forall_mem_prob_le t).2 B 1 G.walkLambda_mem_unitInterval.2
  simpa using h
