/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.Defs

/-!
# Nonuniform learners for binary classification

Let $X$ be a measurable space, with the binary labels $\{0, 1\}$ carrying the discrete
$\sigma$-algebra. A learner $A$ maps each sample $S$ of each size $m$ of labelled examples to a
binary classifier $A(S)$, not necessarily in the class $\mathcal H$. For a probability law $D$ on
$X \times \{0, 1\}$ and a classifier $g$, $L_D(g)$ is the probability that $g(x) \ne y$ under
$D$, CSLib's error.

* $A$ is a nonuniform learner for $\mathcal H$ (`IsNonuniformLearner`) if its outputs on samples of
  size $m \ge 1$ are measurable and, for all $\varepsilon, \delta \in (0, 1)$ and every comparator
  $h \in \mathcal H$, there is a threshold $M \ge 1$ such that, for every $m \ge M$ and every
  probability law $D$, the event $L_D(A(S)) \le L_D(h) + \varepsilon$ is measurable and has
  probability at least $1 - \delta$ under $m$ independent draws $S$ from $D$. The same learner and
  thresholds serve every law, but the guarantee is for each fixed comparator separately.
* $\mathcal H$ is nonuniformly learnable (`IsNonuniformlyLearnable`) if it admits such a learner.
* A nonuniform learner for a class is one for each subclass (`IsNonuniformLearner.mono`,
  `IsNonuniformlyLearnable.mono`), and its failure events $L_D(A(S)) > L_D(h) + \varepsilon$ have
  probability at most $\delta$ from the threshold on (`IsNonuniformLearner.measure_lt_le`).

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

variable {X : Type*} [MeasurableSpace X]

/-- **Nonuniform learner: a learner $A$ is a nonuniform learner for a class $\mathcal H$ of binary
classifiers on $X$ if its outputs on samples of size $m \ge 1$ are measurable classifiers and, for
all $\varepsilon, \delta \in (0, 1)$ and every $h \in \mathcal H$, there is $M \ge 1$ such that
for every $m \ge M$ and every probability law $D$ on $X \times \{0, 1\}$ the event
$L_D(A(S)) \le L_D(h) + \varepsilon$ is measurable and has probability at least $1 - \delta$ under
$m$ independent draws $S$ from $D$.** Here $L_D(g)$ is the probability that $g(x) \ne y$.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
def IsNonuniformLearner (A : (m : ℕ) → Learner X Bool m) (H : ConceptClass X Bool) : Prop :=
  (∀ m, m ≠ 0 → ∀ S, Measurable (A m S)) ∧
    ∀ h ∈ H, ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∃ M : ℕ, 1 ≤ M ∧ ∀ m, M ≤ m →
      ∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D],
        MeasurableSet {S : LabeledSample X Bool m | error D (A m S) ≤ error D h + ε} ∧
          1 - (δ : ℝ≥0∞) ≤
            (Measure.pi fun _ : Fin m ↦ D) {S | error D (A m S) ≤ error D h + ε}

/-- **Nonuniform learnability: a class of binary classifiers is nonuniformly learnable if it admits
a nonuniform learner.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
def IsNonuniformlyLearnable (H : ConceptClass X Bool) : Prop :=
  ∃ A : (m : ℕ) → Learner X Bool m, IsNonuniformLearner A H

/-- **A nonuniform learner for a class $\mathcal H$ of binary classifiers is a nonuniform learner
for every subclass of $\mathcal H$.**

Source: derived here. -/
theorem IsNonuniformLearner.mono {A : (m : ℕ) → Learner X Bool m} {H H' : ConceptClass X Bool}
    (hA : IsNonuniformLearner A H) (hH' : H' ⊆ H) : IsNonuniformLearner A H' :=
  ⟨hA.1, fun h hh ↦ hA.2 h (hH' hh)⟩

/-- **Every subclass of a nonuniformly learnable class of binary classifiers is nonuniformly
learnable.**

Source: derived here. -/
theorem IsNonuniformlyLearnable.mono {H H' : ConceptClass X Bool}
    (hH : IsNonuniformlyLearnable H) (hH' : H' ⊆ H) : IsNonuniformlyLearnable H' :=
  hH.imp fun _ hA ↦ hA.mono hH'

/-- **Failure events of a nonuniform learner: let $A$ be a nonuniform learner for a class
$\mathcal H$ of binary classifiers on $X$, $h \in \mathcal H$ and $\varepsilon, \delta \in (0, 1)$.
Then there is $M \ge 1$ such that for every $m \ge M$ and every probability law $D$ on
$X \times \{0, 1\}$, $L_D(A(S)) > L_D(h) + \varepsilon$ has probability at most $\delta$ under
$m$ independent draws $S$ from $D$.** Here $L_D(g)$ is the probability that $g(x) \ne y$.

Source: derived here. -/
theorem IsNonuniformLearner.measure_lt_le {A : (m : ℕ) → Learner X Bool m}
    {H : ConceptClass X Bool} (hA : IsNonuniformLearner A H) {h : X → Bool} (hh : h ∈ H)
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m, M ≤ m → ∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D],
      (Measure.pi fun _ : Fin m ↦ D) {S | error D h + ε < error D (A m S)} ≤ δ := by
  obtain ⟨M, hM1, hM⟩ := hA.2 h hh ε δ
  refine ⟨M, hM1, fun m hm D _ ↦ ?_⟩
  obtain ⟨hmeas, hprob⟩ := hM m hm D
  have hset : {S : LabeledSample X Bool m | error D h + ε < error D (A m S)} =
      {S | error D (A m S) ≤ error D h + ε}ᶜ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hset, prob_compl_eq_one_sub hmeas]
  exact tsub_le_iff_tsub_le.1 hprob

end Cslib.MachineLearning.PACLearning
