/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.LoopFreeSafety

/-!
# Test for the induction over loop-free paths

A finite system in which every state has a successor is `P`-safe from `I` exactly when no path from
`I` to a state outside `P` has a length that is at most the number of states.
-/

open Cslib

example {State : Type*} [Finite State] (T : LTS State Unit)
    (htotal : Relator.LeftTotal T.UnlabelledTr) (I P : Set State) :
    T.IsPSafe I P ↔ ∀ i ≤ Nat.card State, ∀ s, T.FiniteRun s i → s 0 ∈ I → s i ∈ P := by
  constructor
  · intro h i _ s hs h0
    exact LTS.isPSafe_iff_forall_finiteRun.1 h s i h0 hs
  · intro h
    obtain ⟨-, ⟨i, hi, -, ⟨result, hresult⟩, hsafe, -⟩, -⟩ :=
      LTS.loopFree_induction_decides_safety T htotal I P
    cases result with
    | none => exact hsafe.1 hresult
    | some s => exact absurd (h i hi s hresult.2.1 hresult.2.2.1) hresult.2.2.2
