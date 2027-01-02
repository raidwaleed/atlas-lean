/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # SAT reduces to HAMILTONIAN PATH IN LINE GRAPHS: tests -/

namespace CSLibExtTest.Complexity.NPComplete.LineGraphHamiltonianPathHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath
open MonotoneThreeSat (MonotoneThreeSatInstance)

-- Two edges meet at a common end, in either direction.
example : Meet (0, 1) (2, 1) ∧ Meet (0, 1) (1, 2) ∧ ¬Meet (0, 1) (2, 3) := by
  simp [Meet, On]

-- Without clauses the graph consists of the two pendant paths at the hub.
example : toInstance (0, []) =
    (code (14, (0, true), 0), [(code (tip 0), code (tip 2)), (code (tip 2), code (hub 0)),
      (code (tip 1), code (tip 3)), (code (tip 3), code (hub 0))]) := by decide

-- One variable and one clause: `4` edges at the tips, `3` on the link of the variable, and `9` for
-- each of the two literals.
example : (toInstance (1, [[(0, true), (0, true), (0, true)]])).2.length = 25 := by decide

private theorem dec_eq {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    lineGraphHamiltonianPathDec (bitEncode (toInstance i)) = true ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  simp [lineGraphHamiltonianPathDec, toInstance_wellFormed hw, toInstance_feasible_iff hw]

-- The clause `x ∨ x ∨ x` is satisfiable, and the edges of its graph can be ordered.
example : lineGraphHamiltonianPathDec
    (bitEncode (toInstance (1, [[(0, true), (0, true), (0, true)]]))) = true :=
  (dec_eq (by unfold MonotoneThreeSat.WellFormed; decide)).2 ⟨[true], rfl, by simp⟩

-- Together with `¬x ∨ ¬x ∨ ¬x` it is not satisfiable.
example : lineGraphHamiltonianPathDec (bitEncode (toInstance (1, [[(0, true), (0, true), (0, true)],
    [(0, false), (0, false), (0, false)]]))) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_eq (by unfold MonotoneThreeSat.WellFormed; decide)]
  rintro ⟨a, -, ha⟩
  simp at ha

-- SAT reduces to HAMILTONIAN PATH IN LINE GRAPHS, so the problem is NP-hard.
example : Cslib.Complexity.NPHard lineGraphHamiltonianPathDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_lineGraphHamiltonianPath

end CSLibExtTest.Complexity.NPComplete.LineGraphHamiltonianPathHardness
