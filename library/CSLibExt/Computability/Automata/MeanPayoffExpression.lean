/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.NA.MeanPayoff
public import Mathlib.Data.List.OfFn
import CSLibExt.Computability.Games.MeanPayoffDeterminacy

/-!
# Mean-payoff automaton expressions

Each occurrence of an automaton has its own position in the vector of values on a word,
even when the same automaton occurs more than once. The expression combines these values
by maximum, minimum and addition. Its dual computes the negative language.

## References

* [K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou,
  *Mean-Payoff Automaton Expressions* (CONCUR 2010, pp. 269–283)][chatterjee2010meanpayoff]
  (not read; unverified). Page numbers below refer to arXiv:1006.1492v1.
-/

@[expose] public section

namespace Cslib.Automata.MeanPayoff

/-- A leaf over `Fin a` consists of a deterministic, total finite automaton with rational
weights and a choice of lower or upper limit of prefix averages. `Automaton.encode` uses
binary integers for the numerator and denominator of each present weight.

Source: [K. Chatterjee et al., *Mean-Payoff Automaton Expressions* (§2,
pp. 4, 6)][chatterjee2010meanpayoffArxiv] (not read; unverified). -/
structure Leaf (a : ℕ) where
  /-- The state set is `Fin (q + 1)`. -/
  q : ℕ
  /-- The weighted machine, including its initial state and totality proof. -/
  machine : Automaton q a
  /-- On each letter a state has at most one successor. -/
  deterministic : machine.toNA.toLTS.Deterministic
  /-- Which of the two limit averages to take. -/
  mode : Mode

variable {a : ℕ}

/-- Keep the states and transitions, negate each present weight, and exchange the lower
and upper mean-payoff modes. -/
def Leaf.dual (x : Leaf a) : Leaf a where
  q := x.q
  machine := {
    initial := x.machine.initial
    weight := fun s l t => (x.machine.weight s l t).map Neg.neg
    total := by simpa only [Option.isSome_map] using x.machine.total }
  deterministic := by simpa only [Automaton.toNA, Option.isSome_map] using x.deterministic
  mode := match x.mode with
    | .limInfAvg => .limSupAvg
    | .limSupAvg => .limInfAvg

/-- On every infinite word the dual of a deterministic leaf gives the negative of the
original value, whether or not the prefix averages converge. -/
theorem Leaf.language_dual (x : Leaf a) (w : ℕ → Fin a) :
    x.dual.machine.language x.dual.mode w = -x.machine.language x.mode w := by
  obtain ⟨r⟩ := x.machine.run_nonempty w
  let s : x.dual.machine.Run w := ⟨r.val, r.property.start, fun i => by
    simp only [Automaton.toNA, dual, Option.isSome_map]
    exact r.property.trans i⟩
  have hw : s.weights = fun i => -r.weights i := by
    funext i
    have h (v : Option ℚ) : (v.map Neg.neg).getD 0 = -v.getD 0 := by
      simpa using Option.getD_map Neg.neg 0 v
    simp only [Automaton.Run.weights, s, dual, h, Rat.cast_neg]
  -- `coe_language` uses the finite score bounds before comparing the two runs in EReal.
  apply EReal.coe_injective
  rw [EReal.coe_neg, Automaton.coe_language, Automaton.coe_language,
    Automaton.score_deterministic _ x.dual.deterministic _ _ s,
    Automaton.score_deterministic _ x.deterministic _ _ r, hw]
  simp only [dual]
  cases x.mode with
  | limInfAvg =>
    simpa only [neg_neg] using Games.meanPayoffSup_eq_neg_meanPayoffInf_neg (fun i => -r.weights i)
  | limSupAvg =>
    rw [Games.meanPayoffSup_eq_neg_meanPayoffInf_neg, neg_neg]

/-- A mean-payoff automaton expression over the alphabet `Fin a`. Every leaf is a
deterministic weighted automaton in one of the two mean-payoff modes. The binary operations
act pointwise on the two subexpressions' quantitative languages.

Source: [K. Chatterjee et al., *Mean-Payoff Automaton Expressions* (§2,
p. 6)][chatterjee2010meanpayoffArxiv] (not read; unverified). -/
inductive Expr (a : ℕ) where
  /-- A single machine in its chosen mode. -/
  | atom (x : Leaf a)
  /-- Pointwise maximum. -/
  | maximum (left right : Expr a)
  /-- Pointwise minimum. -/
  | minimum (left right : Expr a)
  /-- Pointwise sum. -/
  | sum (left right : Expr a)

namespace Expr

/-- The real value of an expression on each infinite word, with an atom evaluated by
`Automaton.language` in its own mode. -/
noncomputable def language : Expr a → QuantitativeLanguage a
  | .atom x => x.machine.language x.mode
  | .maximum l r => fun w => max (l.language w) (r.language w)
  | .minimum l r => fun w => min (l.language w) (r.language w)
  | .sum l r => fun w => l.language w + r.language w

/-- A maximum expression takes the larger value on the same word. -/
@[simp] theorem language_maximum (l r : Expr a) (w : ℕ → Fin a) :
    (l.maximum r).language w = max (l.language w) (r.language w) := rfl

/-- A minimum expression takes the smaller value on the same word. -/
@[simp] theorem language_minimum (l r : Expr a) (w : ℕ → Fin a) :
    (l.minimum r).language w = min (l.language w) (r.language w) := rfl

/-- A sum expression adds the two values on the same word. -/
@[simp] theorem language_sum (l r : Expr a) (w : ℕ → Fin a) :
    (l.sum r).language w = l.language w + r.language w := rfl

/-- Number of leaf occurrences, counting identical subexpressions separately. -/
def arity : Expr a → ℕ
  | .atom _ => 1
  | .maximum l r | .minimum l r | .sum l r => l.arity + r.arity

/-- The machine and mode at a zero-based occurrence index. The left subtree precedes the
right subtree at each internal node. -/
def leafAt : (e : Expr a) → Fin e.arity → Leaf a
  | .atom x => fun _ => x
  | .maximum l r | .minimum l r | .sum l r => Fin.append l.leafAt r.leafAt

/-- The list of automata with their modes, from left to right and without deduplication. -/
def leaves (e : Expr a) : List (Leaf a) := List.ofFn e.leafAt

/-- The real vector of leaf values on `w`, indexed by occurrences rather than machines. -/
noncomputable def vector (e : Expr a) (w : ℕ → Fin a) : Fin e.arity → ℝ :=
  fun i => (e.leafAt i).machine.language (e.leafAt i).mode w

/-- Evaluate the expression tree on an arbitrary real vector with one coordinate per leaf.
At a binary operation the first `l.arity` coordinates belong to its left child `l`. -/
noncomputable def fold : (e : Expr a) → (Fin e.arity → ℝ) → ℝ
  | .atom _, v => v (0 : Fin 1)
  | .maximum l r, v => max (l.fold fun i => v (i.castAdd r.arity))
      (r.fold fun i => v (i.natAdd l.arity))
  | .minimum l r, v => min (l.fold fun i => v (i.castAdd r.arity))
      (r.fold fun i => v (i.natAdd l.arity))
  | .sum l r, v => (l.fold fun i => v (i.castAdd r.arity)) +
      (r.fold fun i => v (i.natAdd l.arity))

/-- Folding the ordered leaf values of a word gives that word's expression value. -/
theorem fold_vector (e : Expr a) (w : ℕ → Fin a) : e.fold (e.vector w) = e.language w := by
  let value (x : Leaf a) := x.machine.language x.mode w
  change e.fold (fun i => value (e.leafAt i)) = _
  induction e with
  | atom => rfl
  | maximum l r hl hr | minimum l r hl hr | sum l r hl hr =>
    simp only [fold, leafAt, Fin.append_left, Fin.append_right, hl, hr, language]

/-- The dual exchanges maximum and minimum, keeps sums and dualizes every leaf. -/
def dual : Expr a → Expr a
  | .atom x => .atom x.dual
  | .maximum l r => .minimum l.dual r.dual
  | .minimum l r => .maximum l.dual r.dual
  | .sum l r => .sum l.dual r.dual

/-- Dualizing an expression dualizes its occurrences in their original order. -/
theorem leaves_dual (e : Expr a) : e.dual.leaves = e.leaves.map Leaf.dual := by
  unfold leaves
  induction e with
  | atom => rfl
  | maximum l r hl hr | minimum l r hl hr | sum l r hl hr =>
    change List.ofFn (Fin.append l.dual.leafAt r.dual.leafAt) =
      (List.ofFn (Fin.append l.leafAt r.leafAt)).map Leaf.dual
    rw [List.ofFn_fin_append, List.ofFn_fin_append, List.map_append, hl, hr]

/-- The expression obtained by swapping maximum and minimum, keeping sums and negating the
weights and exchanging the limit modes of all leaves has the negative value on every word.

Source: [K. Chatterjee et al., *Mean-Payoff Automaton Expressions* (§2,
pp. 4, 6)][chatterjee2010meanpayoffArxiv] (not read; unverified). -/
@[simp] theorem language_dual (e : Expr a) (w : ℕ → Fin a) :
    e.dual.language w = -e.language w := by
  induction e with
  | atom x => exact x.language_dual w
  | maximum l r hl hr | minimum l r hl hr | sum l r hl hr =>
    simp only [dual, language, hl, hr, min_neg_neg, max_neg_neg, neg_add]

end Expr

end Cslib.Automata.MeanPayoff
