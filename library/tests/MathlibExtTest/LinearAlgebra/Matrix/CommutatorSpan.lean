/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CommutatorSpan
import Mathlib.Data.ZMod.Basic

open MathlibExt Matrix

/-- In dimension one the commutator span is zero. -/
example {K : Type*} [Field K] [IsAlgClosed K] :
    Submodule.span K {C | ∃ X Y : Matrix (Fin 1) (Fin 1) K, C = X * Y - Y * X} = ⊥ := by
  rw [commutator_span_eq_trace_ker 1 Nat.one_pos]
  refine eq_bot_iff.mpr fun A hA ↦ ?_
  change A.trace = 0 at hA
  rw [trace_fin_one] at hA
  change A = 0
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact hA

/-- When the characteristic divides the dimension, even the identity can lie in the span. -/
example :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
      Submodule.span (ZMod 2) {C | ∃ X Y : Matrix (Fin 2) (Fin 2) (ZMod 2), C = X * Y - Y * X} := by
  rw [commutator_span_eq_trace_ker_of_commRing (ZMod 2) 2 (by decide)]
  change trace (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0
  rw [trace_one, Fintype.card_fin, ZMod.natCast_self]
