/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.LindelofHypothesisHardyLittlewoodUpperBoundHolds

@[expose] public section

namespace MathlibExt.NumberTheory.LindelofHypothesisWanted

open Filter Asymptotics

noncomputable section

/-- The Lindelöf hypothesis: on the critical line, `ζ(1/2 + it)` grows more
slowly than any positive power of `t` as `t → +∞`. -/
def conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖) =o[atTop]
      (fun t : ℝ ↦ Real.rpow t ε)

/-- The source's equivalence between the Lindelöf hypothesis and `C₆₂ₐ = 0`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def conjecture_iff_C62a_eq_zero : Prop :=
  conjecture ↔ C62a = 0

/-- The trivial lower bound `0 ≤ C₆₂ₐ`. -/
def zeroLowerBound : Prop :=
  0 ≤ C62a

end

end MathlibExt.NumberTheory.LindelofHypothesisWanted
