/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.WeightedAutomaton
import CSLibExt.Computability.Languages.CopyPumpSeparation
import CSLibExt.MachineLearning.GraphicalModels.BucketEliminationCSP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs

/-!
# Tests for weighted automata over a semiring

Any semiring: the behavior on the words of length `0` and `1`, no states, the order of the factors
in the weight of a path, and states in a higher universe. The natural numbers and the min-plus
semiring: several paths with the same label. The Boolean semiring and the field with two elements:
the criterion by the support, and a series that is not recognizable.
-/

namespace Cslib.Automata.WeightedAutomaton.Test

open FreeMonoid

/-- Letters `a` and `b`. -/
inductive Letter
  | a
  | b
  deriving DecidableEq

open Letter

/-! ### Any semiring -/

section General

variable {S Sig Q : Type*} [Semiring S] [Fintype Q] (A : WeightedAutomaton S Sig Q)

/-- A path with the empty label only enters and leaves a state. -/
example : A.behavior.coeff 1 = ∑ q, A.inWeight q * A.outWeight q :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) Q) _ _ fun q => by simp [pathWeight]

example (l : Sig) : A.behavior.coeff (of l) =
    ∑ p, ∑ q, A.inWeight p * A.transWeight p l q * A.outWeight q := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finTwoArrowEquiv Q) _ _ fun q => by simp [pathWeight]; rfl

/-- Without states there is no path, not even with the empty label. -/
example [IsEmpty Q] : A.behavior = 0 := by
  ext w
  simp [behavior]

/-- An automaton with one state: `x` for entering, `y` for `a`, `z` for `b`, `u` for leaving. -/
def oneState (x y z u : S) : WeightedAutomaton S Letter Unit where
  inWeight _ := x
  transWeight _ l _ := match l with
    | a => y
    | b => z
  outWeight _ := u

/-- The factors keep the order of the path, also when they do not commute. -/
example (x y z u : S) :
    (oneState x y z u).behavior.coeff (ofList [a, b]) = x * (y * z) * u := by
  simp [behavior, pathWeight, oneState]

example (A : WeightedAutomaton S Sig (ULift.{1} Q)) : A.behavior.IsRecognizable :=
  A.isRecognizable_behavior

end General

/-! ### Several paths with the same label -/

/-- An automaton that counts the letters `a`: a path moves to state `1` with one of them. -/
def countA : WeightedAutomaton ℕ Letter (Fin 2) where
  inWeight := ![1, 0]
  transWeight p l q := if p = q ∨ p = 0 ∧ l = a then 1 else 0
  outWeight := ![0, 1]

example : countA.pathWeight [a, b, a] ![0, 1, 1, 1] = 1 := by decide
example : countA.pathWeight [a, b, a] ![0, 0, 1, 1] = 0 := by decide
example : countA.behavior.coeff (ofList [a, b, a]) = 2 := by decide
example : countA.behavior.coeff (ofList [b, b]) = 0 := by decide
example : countA.behavior.coeff 1 = 0 := by decide

open MinTropical in
/-- Over the min-plus semiring, the behavior is the least cost of a path. The letters `a` and `b`
cost `1` and `5` in state `0`, and `3` and `2` in state `1`. No path changes the state. -/
def leastCost : WeightedAutomaton (MinTropical (WithTop ℕ)) Letter (Fin 2) where
  inWeight _ := trop 0
  transWeight p l q := trop <| if p = q then ![![1, 5], ![3, 2]] p (if l = a then 0 else 1) else ⊤
  outWeight _ := trop 0

example : leastCost.behavior.coeff (ofList [a, b]) = MinTropical.trop 5 := by decide
example : leastCost.behavior.coeff (ofList [a, a]) = MinTropical.trop 2 := by decide

/-! ### Semirings with the elements `0` and `1` only -/

open MachineLearning.GraphicalModels.BucketEliminationCSP (BoolSemiring)

private theorem eq_zero_or_one : ∀ s : BoolSemiring, s = 0 ∨ s = 1
  | ⟨false⟩ => .inl rfl
  | ⟨true⟩ => .inr rfl

example (r : FormalSeries BoolSemiring Letter) :
    r.IsRecognizable ↔ Language.IsRegular {x : List Letter | ofList x ∈ r.support} :=
  FormalSeries.isRecognizable_iff_isRegular_support eq_zero_or_one r

example (r : FormalSeries (ZMod 2) Letter) :
    r.IsRecognizable ↔ Language.IsRegular {x : List Letter | ofList x ∈ r.support} :=
  FormalSeries.isRecognizable_iff_isRegular_support (by decide) r

open Classical in
/-- The words `t t` over two letters form no regular language, so their characteristic series over
the Boolean semiring is not recognizable. -/
example : ¬ (FormalSeries.charSeries {w | ∃ t, w.toList = t ++ t} :
    FormalSeries BoolSemiring Bool).IsRecognizable := by
  have : Nontrivial BoolSemiring := ⟨0, 1, by decide⟩
  rw [FormalSeries.isRecognizable_iff_isRegular_support eq_zero_or_one,
    FormalSeries.support_charSeries]
  exact CopyPump.early_pump.2

end Cslib.Automata.WeightedAutomaton.Test
