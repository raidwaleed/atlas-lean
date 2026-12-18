/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Probability.WordValues
public import Mathlib.RingTheory.Algebraic.Defs
public import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesExistsTranscendentalLimAvg
public import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesExistsTranscendentalSum
public import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesNullMeasurableLimAvgValue
public import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesSumNegativePartLtTop
public import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesSumExpectationEqTopIff
public import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesSumExpectationMemIcc

/-!
# Weighted word values under Markov sources

Michaliszyn and Otop, *Non-deterministic weighted automata evaluated over Markov chains*,
JCSS 108 (2020), 118–136; corrected version arXiv:1908.04625v2, §2.1 and Theorem 6.
The two transcendence assertions concern different objects: a CDF height for finite
words, but a **location** of mass one for infinite words.

Proved, for discrete word measurability, in
`CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesSumExpectationMemIcc`:
`sum_expectation_mem_Icc`. Its assumption `MeasurableSingletonClass (List α)` is part of the
statement: the bound can fail on a word space that merges words of different length into one
measurable atom.

Proved and moved to
`CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesExistsTranscendentalSum`:
`exists_transcendental_sum`.
Proved and moved to
`CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesExistsTranscendentalLimAvg`:
`exists_transcendental_limAvg`.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory
open scoped ENNReal

variable {α Q S : Type*} [Fintype α] [Fintype Q] [Fintype S]

section FiniteWords
variable [MeasurableSpace (List α)] [MeasurableSingletonClass (List α)]

/-- Such a stopping time has a finite mean, even without a positive one-step chance
of stopping from the initial state. -/
theorem_wanted expectedLength_lt_top (M : StoppingSource α S) : M.expectedLength < ⊤

end FiniteWords

section InfiniteWords
variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace S] [MeasurableSingletonClass S]

end InfiniteWords

end Cslib.Automata.WordProbability
