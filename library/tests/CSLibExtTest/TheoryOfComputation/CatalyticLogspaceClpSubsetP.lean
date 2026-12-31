/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.CatalyticLogspaceClpSubsetP
import CSLibExtTest.Computability.Complexity.CatalyticLogspaceTests

/-!
# Tests for `Cslib.CatalyticLogspaceWanted.clp_subset_p`

The decision problem `startsWithTrue` (is the first input bit `true`?) lies in `CLP` by
`CSLibExtTest.Computability.Complexity.CatalyticLogspace.startsWithTrue_mem_CLP`: its machine
negates the catalytic bit under its head and negates it back, so it changes the catalytic tape and
must restore it. The inclusion puts the language of `startsWithTrue` in the multi-tape class `P`.
A machine deciding it within a polynomial number of steps outputs `[true]` on `[true, false]` and
`[false]` on `[false, true]`. The inclusion `CLP ⊆ PSPACE` follows for every problem.
-/

namespace CSLibExtTest.TheoryOfComputation.CatalyticLogspaceClpSubsetP

open Cslib.Complexity.Catalytic Cslib.Complexity.Classes Cslib.CatalyticLogspaceWanted
open CSLibExtTest.Computability.Complexity.CatalyticLogspace

/-- The language of `startsWithTrue`, decided catalytically by a machine that changes and restores
its catalytic tape, is in polynomial time on multi-tape machines. -/
example : langOf startsWithTrue ∈ Cslib.Turing.MultiTapeTM.Classes.P :=
  clp_subset_p startsWithTrue_mem_CLP

/-- A multi-tape machine decides the language of `startsWithTrue` within the time bound
`c₁ n ^ d + c₂` on inputs of length `n`: it outputs `[true]` on `[true, false]`, whose first bit is
`true`, and `[false]` on `[false, true]`, whose first bit is `false`. -/
example : ∃ (c₁ c₂ d k : ℕ) (State : Type) (_ : Finite State)
    (tm : _root_.Turing.MultiTapeTM k Bool State),
    (∀ w, tm.Computes w [_root_.Turing.MultiTapeTM.indicator (langOf startsWithTrue) w]) ∧
      (∀ w, tm.RunsInTime w (c₁ * w.length ^ d + c₂)) ∧
      tm.Computes [true, false] [true] ∧ tm.Computes [false, true] [false] := by
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp (clp_subset_p startsWithTrue_mem_CLP)
  obtain ⟨c₁, c₂, k, State, hS, tm, hdec, ht, -⟩ := Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mp hd
  refine ⟨c₁, c₂, d, k, State, hS, tm, hdec, ht, ?_, ?_⟩
  · simpa [_root_.Turing.MultiTapeTM.indicator, langOf, startsWithTrue] using hdec [true, false]
  · simpa [_root_.Turing.MultiTapeTM.indicator, langOf, startsWithTrue] using hdec [false, true]

/-- Every problem in `CLP` is in `PSPACE`. -/
example : CLP ⊆ PSPACE := fun _ hL =>
  Cslib.Turing.MultiTapeTM.Classes.P_subset_PSPACE (clp_subset_p hL)

end CSLibExtTest.TheoryOfComputation.CatalyticLogspaceClpSubsetP
