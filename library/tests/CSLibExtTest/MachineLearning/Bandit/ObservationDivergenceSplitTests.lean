/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ObservationDivergenceSplit
import Mathlib.Tactic

/-!
# Tests for the divergence of the observation split over the action played

* The split for any law in product form with matching marginals.
* With two actions, the split has two terms.

Both examples assume a probability measure $\kappa$ on draws of the action played, the optimal
action and the outcome vector, with a finite set of actions with measurable singletons, such that
$\kappa$ is the product of its law of the action played and its law of the rest, and the action
played has under $\kappa$ the law of the optimal action. The second example takes the two Boolean
values as actions.
-/

namespace CSLibExtTest.ObservationDivergenceSplit

open MeasureTheory ProbabilityTheory InformationTheory
open Cslib.MachineLearning.PosteriorInformationRatio

/-- For a finite set of actions with measurable singletons, a measurable space of outcomes and a
probability measure $\kappa$ on draws of the action played, the optimal action and the outcome
vector that is the product of its law of the action played and its law of the rest, and under which
the action played has the law of the optimal action, the divergence of the observation given the
optimal action splits over the action played. -/
example {𝒜 𝒴 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    [MeasurableSingletonClass 𝒜] (κ : Measure (𝒜 × 𝒜 × (𝒜 → 𝒴))) [IsProbabilityMeasure κ]
    (hprod : κ = (κ.map Prod.fst).prod (κ.map Prod.snd))
    (hmatch : κ.map Prod.fst = κ.map fun x => x.2.1) (b : 𝒜) :
    klDiv ((κ[|{x | x.2.1 = b}]).map drawObs) (κ.map drawObs) =
      ∑ a, κ {x | x.2.1 = a} *
        klDiv ((κ[|{x | x.2.1 = b}]).map fun x => x.2.2 a) (κ.map fun x => x.2.2 a) :=
  klDiv_map_drawObs_cond κ hprod hmatch b

/-- With the two Boolean values as actions, a measurable space of outcomes and a probability measure
$\kappa$ on draws of the action played, the optimal action and the outcome vector that is the
product of its law of the action played and its law of the rest, and under which the action played
has the law of the optimal action, the split of the divergence of the observation given the optimal
action has two terms. -/
example {𝒴 : Type*} [MeasurableSpace 𝒴] (κ : Measure (Bool × Bool × (Bool → 𝒴)))
    [IsProbabilityMeasure κ] (hprod : κ = (κ.map Prod.fst).prod (κ.map Prod.snd))
    (hmatch : κ.map Prod.fst = κ.map fun x => x.2.1) :
    klDiv ((κ[|{x | x.2.1 = true}]).map drawObs) (κ.map drawObs) =
      κ {x | x.2.1 = false} *
          klDiv ((κ[|{x | x.2.1 = true}]).map fun x => x.2.2 false) (κ.map fun x => x.2.2 false) +
        κ {x | x.2.1 = true} *
          klDiv ((κ[|{x | x.2.1 = true}]).map fun x => x.2.2 true) (κ.map fun x => x.2.2 true) := by
  rw [klDiv_map_drawObs_cond κ hprod hmatch true, Fintype.sum_bool, add_comm]

end CSLibExtTest.ObservationDivergenceSplit
