/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Risk.StructuralModelWithDoubleExponentialJumps

/-!
# Tests of the structural credit model with double exponential jumps

The bundle has the fields its specification names, and the specification determines the bundle.
-/

namespace DomainsTest.Economics.Risk.StructuralModelWithDoubleExponentialJumps

open MeasureTheory ProbabilityTheory
open WantedExt.Economics.StructuralModelWithDoubleExponentialJumpsWanted

variable (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
  (d : ModelData Ω) (hd : IsModelData Ω Q d) (hfinite : HasFiniteValues Ω Q d)

-- The asset process and the maturity law of the bundle are the defining ones.
example :
    (structuralModelWithDoubleExponentialJumpsAndEndogenousDefault Ω Q d hd hfinite).1.asset =
      asset Ω Q d :=
  rfl

example :
    (structuralModelWithDoubleExponentialJumpsAndEndogenousDefault Ω Q d hd
      hfinite).1.maturityLaw = expMeasure d.m :=
  rfl

-- The specification determines the bundle.
example (model : StructuralModel Ω)
    (h : model.asset = asset Ω Q d ∧
      model.maturityLaw = expMeasure d.m ∧
      model.remainingPrincipal = remainingPrincipal Ω d ∧
      model.issuanceRate = issuanceRate Ω d ∧
      model.defaultTime = defaultTime Ω Q d ∧
      model.firmValue = firmValue Ω Q d ∧
      model.debtValue = debtValue Ω Q d ∧
      model.equityValue = equityValue Ω Q d ∧
      model.limitedLiability = limitedLiability Ω Q d ∧
      model.endogenousBarriers = endogenousBarriers Ω Q d ∧
      model.optimalCapitalStructures = optimalCapitalStructures Ω Q d) :
    model =
      (structuralModelWithDoubleExponentialJumpsAndEndogenousDefault Ω Q d hd hfinite).1 := by
  cases model
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

end DomainsTest.Economics.Risk.StructuralModelWithDoubleExponentialJumps
