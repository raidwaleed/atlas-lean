/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FunctionFamiliesWithNoCommonZero

/-! The family containing the constant function one vanishes at no point; the empty family on a
nonempty set vanishes somewhere. -/

open WantedExt.Topology.FunctionFamiliesWithNoCommonZeroWanted

example (X : Type*) : (VanishesAtNoPoint X).1 {fun _ => 1} :=
  ((VanishesAtNoPoint X).2 _).2 fun _ => ⟨fun _ => 1, rfl, one_ne_zero⟩

example : ¬ (VanishesAtNoPoint Unit).1 ∅ := fun h => by
  obtain ⟨f, hf, -⟩ := ((VanishesAtNoPoint Unit).2 ∅).1 h ()
  simp at hf
