/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.LocalTwoHopPresburger
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for local two-hop counting formulas -/

namespace CSLibExtTest.MachineLearning.NeuralNetworks.LocalTwoHopPresburger

open Cslib.MachineLearning.AggregateCombineGNN
open Cslib.MachineLearning.AggregateCombineGNN.LocalTwoHop
open Cslib.Modal.Tense (directionRel)

-- Both vertices point to true. Only true is colored.
private def graph : NGraph 1 Bool where
  Adj _ y := y = true
  color _ := {true}

-- The two intermediates include the endpoint itself.
example : 2 ≤ (Guard.two .past .future).count graph true (Formula.Holds graph (.color 0)) :=
  two_le_count_of_ne (z := false) (w := true) (y := true) (by decide)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl

private theorem univ_bool_prod :
    (Finset.univ : Finset (Bool × Bool)) =
      {(false, false), (false, true), (true, false), (true, true)} := by decide

-- A color test on the intermediate would lose one contribution.
example : Formula.Holds graph
    (.count 1 (fun _ => -2) (fun _ => .two .past .future)
      (fun _ => .conj .top (.color 0)) .eq false (-4)) true := by
  simp [Formula.Holds, compareCounts, Guard.count, directionRel, flip, graph, univ_bool_prod,
    Finset.filter_insert, Finset.filter_singleton]

-- Only the uncolored endpoint survives after the forward and backward steps.
example : Formula.Holds graph
    (.count 1 (fun _ => 1) (fun _ => .two .future .past)
      (fun _ => .neg (.color 0)) .eq false 1) false := by
  simp [Formula.Holds, compareCounts, Guard.count, directionRel, flip, graph, univ_bool_prod,
    Finset.filter_insert, Finset.filter_singleton]

-- At false there is one outgoing edge and no incoming edge.
example : Formula.Holds graph
    (.count 2 (fun i => if i = 0 then 1 else -1)
      (fun i => .one (if i = 0 then .future else .past))
      (fun _ => .top) .le true 0) false := by
  simp [Formula.Holds, compareCounts, Guard.count, directionRel, flip, graph, Fintype.univ_bool,
    Finset.filter_insert, Finset.filter_singleton]

-- The outgoing neighbor of false has two incoming edges. The start vertex has none.
example : Formula.Holds graph
    (.count 1 (fun _ => 1) (fun _ => .one .future)
      (fun _ => .count 1 (fun _ => 1) (fun _ => .one .past) (fun _ => .top) .eq false 2)
      .eq true 0) false := by
  simp [Formula.Holds, compareCounts, Guard.count, directionRel, flip, graph, Fintype.univ_bool,
    Finset.filter_insert, Finset.filter_singleton]

example : Formula.Holds graph
    (.count 0 Fin.elim0 Fin.elim0 Fin.elim0 .lt true 0) true := by
  simp [Formula.Holds, compareCounts]

end CSLibExtTest.MachineLearning.NeuralNetworks.LocalTwoHopPresburger
