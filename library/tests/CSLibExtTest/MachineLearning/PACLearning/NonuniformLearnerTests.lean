/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PACLearning.NonuniformLearner

/-!
# Tests for nonuniform learners

The learner returning a fixed measurable classifier $f$ is a nonuniform learner for the
class $\{f\}$, from one example on, so $\{f\}$ and its subclasses are nonuniformly learnable.

The examples assume that $f$ is measurable; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.NonuniformLearnerTests

open MeasureTheory Cslib.MachineLearning.PACLearning

-- The constant learner is a nonuniform learner for its own classifier.
private theorem isNonuniformLearner_const {X : Type*} [MeasurableSpace X] (f : X → Bool)
    (hf : Measurable f) : IsNonuniformLearner (fun _ _ ↦ f) {f} := by
  refine ⟨fun _ _ _ ↦ hf, fun h hh ε δ ↦ ⟨1, le_rfl, fun m _ D _ ↦ ?_⟩⟩
  rw [Set.mem_singleton_iff] at hh
  subst hh
  have huniv : {S : LabeledSample X Bool m | error D h ≤ error D h + ε} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ show error D h ≤ error D h + _ from le_self_add
  rw [huniv, measure_univ]
  exact ⟨MeasurableSet.univ, tsub_le_self⟩

/-- The constant learner is a nonuniform learner for the class of its classifier. -/
example {X : Type*} [MeasurableSpace X] (f : X → Bool) (hf : Measurable f) :
    IsNonuniformLearner (fun _ _ ↦ f) {f} :=
  isNonuniformLearner_const f hf

/-- Every subclass of the class of one measurable classifier is nonuniformly learnable. -/
example {X : Type*} [MeasurableSpace X] (f : X → Bool) (hf : Measurable f)
    (H : ConceptClass X Bool) (hH : H ⊆ {f}) : IsNonuniformlyLearnable H :=
  IsNonuniformlyLearnable.mono ⟨_, isNonuniformLearner_const f hf⟩ hH

end CSLibExtTest.MachineLearning.NonuniformLearnerTests
