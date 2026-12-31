/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.ChaneyTrade

/-!
# Tests of Chaney's model of trade

The model predicate unfolds to its specification, the specification determines it, and data
forming a model satisfy the threshold assumption.
-/

namespace DomainsTest.Economics.Trade.ChaneyTrade

open WantedExt.Economics.ChaneyTradeWanted

-- The model predicate is, by definition, the right-hand side of its specification.
example (N H : ℕ) (d : ModelData N H) :
    (chaneyTradeModel N H).1 d ↔
      countrySectorConditions N H d ∧ preferenceConditions N H d ∧
      homogeneousConditions N H d ∧ barrierConditions N H d ∧ firmConditions N H d ∧
      fundConditions N H d ∧ thresholdConditions N H d :=
  Iff.rfl

-- The specification determines the model predicate.
example (N H : ℕ) (P : ModelData N H → Prop)
    (hP : ∀ d, P d ↔
      countrySectorConditions N H d ∧ preferenceConditions N H d ∧
      homogeneousConditions N H d ∧ barrierConditions N H d ∧ firmConditions N H d ∧
      fundConditions N H d ∧ thresholdConditions N H d) :
    P = (chaneyTradeModel N H).1 := by
  funext d
  exact propext ((hP d).trans ((chaneyTradeModel N H).2 d).symm)

-- Data forming a model satisfy the threshold assumption.
example (N H : ℕ) (d : ModelData N H) (h : (chaneyTradeModel N H).1 d) :
    thresholdConditions N H d :=
  (((chaneyTradeModel N H).2 d).1 h).2.2.2.2.2.2

end DomainsTest.Economics.Trade.ChaneyTrade
