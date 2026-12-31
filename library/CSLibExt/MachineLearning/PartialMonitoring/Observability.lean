/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PartialMonitoring.Cells

/-!
# Signal matrices and observability in partial monitoring

A learner in a partial-monitoring game sees signals, which need not reveal its losses. Which
differences of losses can the signals reveal? The signal matrix $S_c$ of an action $c$ maps an
outcome law $u$ to the law $S_c u$ of the signal that $c$ receives, a linear map, and the
conditions below ask whether a loss difference lies in the span of the rows of these matrices.

* `Game.signalMatrix`: the signal matrix $S_c$ of action $c$, with entry $1$ at row $\sigma$ and
  column $i$ when $\Phi_{c i} = \sigma$ and $0$ otherwise.
* `Game.signalSpan`: the span $V_D$ of the rows of the signal matrices of a set $D$ of actions.
* `Game.IsGloballyObservablePair`, `Game.IsLocallyObservablePair`: a pair $a, b$ with
  $\ell_a - \ell_b \in V_{[k]}$, or $\ell_a - \ell_b \in V_{N_{ab}}$.
* `Game.IsGloballyObservable`, `Game.IsLocallyObservable`: every pair of neighbours is globally,
  or locally, observable.
* `Game.signalSpan_mono`, `Game.IsLocallyObservable.isGloballyObservable`: enlarging the set of
  actions cannot decrease the span, so local observability implies global observability.
* `Game.one_mem_signalSpan`: the vector of ones lies in $V_D$ for every nonempty $D$, since the
  rows of each signal matrix for the signals that occur sum to it.

**Reading.** The rows of $S_c$ are the indicator vectors of the outcomes that give action $c$ each
signal; a loss difference is observable when it is a linear combination of such indicators.

## Conventions

Vectors of $\mathbb R^d$ are indexed by the outcomes $0, \dots, d - 1$; a row of a signal matrix is
such a vector. The conditions hold vacuously for a game without neighbours. The signal matrices,
and every statement about them, take an alphabet with decidable equality, to compare a signal with
$\Phi_{c i}$; the alphabet may be infinite.

## References

* [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.2, §37.4)][lattimore2020banditonline],
  authors’ free online edition.
* [T. Lattimore and C. Szepesvári, *Cleaning up the neighborhood: A full classification for
  adversarial partial monitoring* (Appendix C)][lattimore2019cleaning], ALT 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.PartialMonitoring

namespace Game

variable {k d : ℕ} {Sig : Type} [DecidableEq Sig]

/-- **The signal matrix of an action in a partial-monitoring game: for a game with $d$ outcomes,
feedback table $\Phi$ and a signal alphabet $\Sigma$ with decidable equality, the signal matrix
$S_c$ of action $c$ has rows indexed by $\sigma \in \Sigma$ and columns by the outcomes $i$, with
entry $(S_c)_{\sigma i} = 1$ when $\Phi_{c i} = \sigma$ and $0$ otherwise.** For an outcome law
$u$, the entry $(S_c u)_\sigma$ is the probability that action $c$ receives the signal $\sigma$.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.2)][lattimore2020banditonline].
-/
def signalMatrix (G : Game k d Sig) (c : Fin k) : Matrix Sig (Fin d) ℝ :=
  fun σ i ↦ if G.feedback c i = σ then 1 else 0

/-- **The signal span of a set of actions in a partial-monitoring game: for a game with $d$
outcomes, a signal alphabet with decidable equality and a set $D$ of actions,
$V_D = \operatorname{span}_{\mathbb R}\{(S_c)_{\sigma, \cdot} : c \in D,\ \sigma \in \Sigma\}$,
the subspace of $\mathbb R^d$ spanned by the rows of the signal matrices $S_c$ of the actions of
$D$.**

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.4)][lattimore2020banditonline].
-/
def signalSpan (G : Game k d Sig) (D : Set (Fin k)) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ {v | ∃ c ∈ D, ∃ σ, v = G.signalMatrix c σ}

/-- **A globally observable pair of actions in a partial-monitoring game whose signal alphabet has
decidable equality: actions $a$ and $b$ whose loss difference lies in the span of the rows of the
signal matrices of all actions, $\ell_a - \ell_b \in V_{[k]}$.**

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.2)][lattimore2020banditonline].
-/
def IsGloballyObservablePair (G : Game k d Sig) (a b : Fin k) : Prop :=
  G.loss a - G.loss b ∈ G.signalSpan Set.univ

/-- **A locally observable pair of actions in a partial-monitoring game whose signal alphabet has
decidable equality: actions $a$ and $b$ whose loss difference lies in the span of the rows of the
signal matrices of the actions incident to the pair, $\ell_a - \ell_b \in V_{N_{ab}}$, where
$N_{ab}$ is the set of actions whose cell contains $C_a \cap C_b$.**

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.2)][lattimore2020banditonline].
-/
def IsLocallyObservablePair (G : Game k d Sig) (a b : Fin k) : Prop :=
  G.loss a - G.loss b ∈ G.signalSpan (G.incident a b)

/-- **A globally observable partial-monitoring game, with a signal alphabet with decidable
equality: a game in which every pair of neighbours
$a, b$ satisfies $\ell_a - \ell_b \in V_{[k]}$, the span of the rows of the signal matrices of all
actions.** A game without neighbours is globally observable.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.2)][lattimore2020banditonline].
-/
def IsGloballyObservable (G : Game k d Sig) : Prop :=
  ∀ a b, G.AreNeighbours a b → G.IsGloballyObservablePair a b

/-- **A locally observable partial-monitoring game, with a signal alphabet with decidable
equality: a game in which every pair of neighbours $a, b$
satisfies $\ell_a - \ell_b \in V_{N_{ab}}$, the span of the rows of the signal matrices of the
actions whose cell contains $C_a \cap C_b$.** A game without neighbours is locally observable.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.2)][lattimore2020banditonline].
-/
def IsLocallyObservable (G : Game k d Sig) : Prop :=
  ∀ a b, G.AreNeighbours a b → G.IsLocallyObservablePair a b

/-- **In a partial-monitoring game whose signal alphabet has decidable equality, enlarging the set
of actions cannot decrease the signal span: for sets
$D \subseteq D'$ of actions, $V_D \subseteq V_{D'}$.**

Source: derived here. -/
theorem signalSpan_mono (G : Game k d Sig) {D D' : Set (Fin k)} (h : D ⊆ D') :
    G.signalSpan D ≤ G.signalSpan D' :=
  Submodule.span_mono fun _ ⟨c, hc, σ, hv⟩ ↦ ⟨c, h hc, σ, hv⟩

/-- **A locally observable partial-monitoring game, with a signal alphabet with decidable equality,
is globally observable: if every pair of
neighbours $a, b$ satisfies $\ell_a - \ell_b \in V_{N_{ab}}$, then every pair of neighbours
satisfies $\ell_a - \ell_b \in V_{[k]}$.** The span of the rows of the signal matrices of the
incident actions lies in that of all actions.

Source: derived here. -/
theorem IsLocallyObservable.isGloballyObservable {G : Game k d Sig}
    (h : G.IsLocallyObservable) : G.IsGloballyObservable :=
  fun a b hab ↦ G.signalSpan_mono (Set.subset_univ _) (h a b hab)

/-- **In a partial-monitoring game whose signal alphabet has decidable equality, the vector of ones
lies in the signal span $V_D$ of every set
$D$ of actions that contains an action $c$: the rows of the signal matrix $S_c$ for the signals
that $c$ receives at some outcome sum to the vector of ones, since each outcome gives $c$ exactly
one signal.** The alphabet may be infinite.

Source: derived here. -/
theorem one_mem_signalSpan (G : Game k d Sig) {D : Set (Fin k)} {c : Fin k}
    (hc : c ∈ D) : (fun _ ↦ (1 : ℝ)) ∈ G.signalSpan D := by
  have hmem : ∑ σ ∈ Finset.univ.image (G.feedback c), (G.signalMatrix c σ : Fin d → ℝ) ∈
      G.signalSpan D :=
    Submodule.sum_mem _ fun σ _ ↦ Submodule.subset_span ⟨c, hc, σ, rfl⟩
  convert hmem using 1
  funext i
  rw [Finset.sum_apply i _ fun σ ↦ G.signalMatrix c σ,
    Finset.sum_eq_single (G.feedback c i)]
  · simp [signalMatrix]
  · intro σ _ hσ
    simp [signalMatrix, Ne.symm hσ]
  · exact fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) h

end Game

end Cslib.MachineLearning.PartialMonitoring
