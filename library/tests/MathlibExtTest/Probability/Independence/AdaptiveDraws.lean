/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Independence.AdaptiveDraws

/-!
# Tests for adaptive draws from a source of independent draws

The examples take probability laws on a measurable space:

* reading the first entry of a sequence of independent draws gives a draw of the law, independent
  of the rest of the sequence, which has the law of the sequence;
* reading a column of a table, with no past, gives the law of the column times the law of the
  table;
* a source with an independent second factor is read in the first factor.
-/

namespace MathlibExt.Probability.AdaptiveDrawsTest

open MeasureTheory ProbabilityTheory MathlibExt.Probability

/-- The first entry of a sequence of independent draws of law $\nu$ and the rest of the sequence
have the law $\nu \otimes \nu^{\mathbb N}$. -/
example {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun I ↦ (I 0, fun m ↦ I (m + 1))) =
      ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  (isDrawSource_sequence (C := Unit) ν).2 ()

/-- With a past that carries no information, reading column $c$ of a table gives a draw of law
$\nu_c$ independent of the rest of the table. -/
example {C X : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    [DecidableEq C] [MeasurableSpace X] (ν : C → Measure X) [∀ c, IsProbabilityMeasure (ν c)]
    (c : C) :
    (Measure.infinitePi fun i : C × ℕ ↦ ν i.1).map
      (fun T ↦ (T (c, 0), fun i ↦ T (i.1, i.2 + if i.1 = c then 1 else 0))) =
      (ν c).prod (Measure.infinitePi fun i : C × ℕ ↦ ν i.1) :=
  (isDrawSource_table ν).2 c

/-- A sequence of independent draws together with an independent second factor is a source of
independent draws, read in the sequence. -/
example {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (ν : Measure X)
    [IsProbabilityMeasure ν] (τ : Measure Z) [IsProbabilityMeasure τ] :
    IsDrawSource ((Measure.infinitePi fun _ : ℕ ↦ ν).prod τ) (fun _ : Unit ↦ ν)
      (fun _ ω ↦ (ω.1 0, ((fun m ↦ ω.1 (m + 1)), ω.2))) :=
  (isDrawSource_sequence ν).prod_left τ

end MathlibExt.Probability.AdaptiveDrawsTest
