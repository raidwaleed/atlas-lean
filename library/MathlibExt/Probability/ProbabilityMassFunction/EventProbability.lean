/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Probabilities of events under a probability mass function

For a probability mass function `p`, the probability `p.toOuterMeasure s` of every set `s` is at
most `1`.

* `PMF.toOuterMeasure_le_one`: `p.toOuterMeasure s ≤ 1`.
-/

@[expose] public section

namespace PMF

open scoped ENNReal

/-- **A probability is at most one: for a type $\Omega$, a probability mass function $p$ on
$\Omega$ and a set $s \subseteq \Omega$, the probability of $s$ under $p$ is at most $1$.**

Source: derived here. -/
lemma toOuterMeasure_le_one (Ω : Type*) (p : PMF Ω) (s : Set Ω) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact tsum_le_tsum fun a => Set.indicator_le_self s p a

end PMF
