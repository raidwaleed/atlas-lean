/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.MeanPayoffExpression
import CSLibExt.Computability.Automata.NA.MeanPayoffEmptyAlphabet
import CSLibExt.Computability.Games.MeanPayoffDeterminacy
import Mathlib.Tactic.NormNum

/-! # Occurrence order and negation of mean-payoff expressions -/

namespace CSLibExtTest.MeanPayoffExpression

open Cslib.Automata.MeanPayoff

variable {a : ℕ}

-- The outer sum uses both copies of x, with y between them.
example (x y : Leaf a) :
    ((Expr.maximum (.atom x) (.atom y)).sum (.atom x)).leaves = [x, y, x] := by
  rfl

example (x y : Leaf a) :
    ((Expr.maximum (.atom x) (.atom y)).sum (.atom x)).fold
      (![2, 5, -1] : Fin 3 → ℝ) = 4 := by
  change max (2 : ℝ) 5 + -1 = 4
  norm_num

example (x y : Leaf a) (w : ℕ → Fin a) :
    let e := (Expr.minimum (.atom x) (.atom y)).sum (.atom x)
    e.fold (e.vector w) = min (x.machine.language x.mode w) (y.machine.language y.mode w) +
      x.machine.language x.mode w := by
  intro e
  rw [Expr.fold_vector]
  rfl

private def loop : Leaf 1 where
  q := 0
  machine := {
    initial := 0
    weight := fun _ _ _ => some (-2 / 3)
    total := fun _ _ => ⟨0, rfl⟩ }
  deterministic := ⟨fun _ _ s t _ _ =>
    Fin.ext ((Fin.val_eq_zero s).trans (Fin.val_eq_zero t).symm)⟩
  mode := .limInfAvg

-- The original rational is negative. Its dual has the opposite weight in the same code.
example : encodeWeight (loop.dual.machine.weight 0 0 0) = encodeWeight (some (2 / 3)) := by
  congr 1
  change some (-(-2 / 3 : ℚ)) = some (2 / 3)
  norm_num

example (w : ℕ → Fin 1) : (Expr.atom loop).dual.language w = 2 / 3 := by
  rw [Expr.language_dual]
  let r : loop.machine.Run w := ⟨fun _ => 0, rfl, fun _ => rfl⟩
  have h : r.weights = fun _ => (-2 / 3 : ℝ) := by
    funext i
    change ((-2 / 3 : ℚ) : ℝ) = -2 / 3
    norm_num
  change -loop.machine.language loop.mode w = _
  apply EReal.coe_injective
  rw [EReal.coe_neg, Automaton.coe_language,
    Automaton.score_deterministic _ loop.deterministic _ _ r, h,
    show loop.mode = .limInfAvg from rfl, Cslib.Games.meanPayoffInf_const, ← EReal.coe_neg]
  norm_num

private def alternating : Leaf 1 where
  q := 1
  machine := {
    initial := 0
    weight := fun s _ t => if t = s + 1 then some (if s = 0 then 1 else -3) else none
    total := fun s _ => ⟨s + 1, by simp⟩ }
  deterministic := by
    constructor
    intro s l t u ht hu
    simp [Automaton.toNA] at ht hu
    exact ht.trans hu.symm
  mode := .limSupAvg

-- Only the two alternating edges exist. The dual reads the same run in the lower mode.
example : alternating.dual.machine.weight 0 0 0 = none ∧
    alternating.dual.mode = .limInfAvg ∧
    ∃ r : alternating.dual.machine.Run (fun _ => 0),
      r.weights 0 = -1 ∧ r.weights 1 = 3 ∧ r.weights 2 = -1 := by
  let states : ℕ → Fin 2 := Nat.rec (motive := fun _ => Fin 2) 0 (fun _ s => s + 1)
  refine ⟨rfl, rfl, ⟨states, rfl, ?_⟩, ?_⟩
  · intro i
    have present (s : Fin 2) :
        (alternating.dual.machine.weight s 0 (s + 1 : Fin 2)).isSome = true := by
      change ((if s + 1 = s + 1 then some (if s = 0 then (1 : ℚ) else -3) else none).map
        Neg.neg).isSome = true
      simp
    exact present (states i)
  · change ((-1 : ℚ) : ℝ) = -1 ∧ ((-(-3) : ℚ) : ℝ) = 3 ∧ ((-1 : ℚ) : ℝ) = -1
    norm_num

example (e : Expr 0) (ν : ℚ) : ¬ e.language.ThresholdNonemptyAtLeast ν :=
  (QuantitativeLanguage.decisionProblems_of_isEmpty_alphabet e.language e.language ν).1

example (e : Expr a) : e.dual.dual.language = e.language ∧
    e.dual.dual.leaves.length = e.leaves.length := by
  constructor
  · funext w
    simp
  · simp only [Expr.leaves_dual, List.length_map]

end CSLibExtTest.MeanPayoffExpression
