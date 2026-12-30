/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IrreducibilityPetiteSetsAperiodicity
public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Process.HittingTime

/-!
# Harris recurrence on a general state space

Let `κ` be a Markov kernel on a measurable space `α` with a countably generated σ-algebra, and let
`P_x` be the law of the canonical Markov chain `(Xₙ)` with transition kernel `κ` started at `x`
(`MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure κ (Measure.dirac x)`).

## Main definitions

* `IsMaxIrreducibilityMeasure κ ψ`: `ψ` is a maximal irreducibility measure of `κ`: a σ-finite
  measure for which `κ` is irreducible and which dominates every σ-finite measure for which `κ`
  is irreducible.
* `returnTime A`: the first time `n ≥ 1` at which a path is in `A`, `⊤` if there is none.
* `numVisits A`: the number of times `n ≥ 1` at which a path is in `A`, in `ℕ∞`.
* `IsHarrisRecurrent κ ψ`: for every measurable `A` with `ψ(A) > 0` and every `x`, the chain
  started at `x` visits `A` infinitely often `P_x`-almost surely.
* `IsPositiveHarrisRecurrent κ ψ`: a Harris recurrent chain with an invariant probability
  measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction

namespace MathlibExt.Probability.HarrisRecurrence

variable {α : Type*} [MeasurableSpace α]

/-- **Maximal irreducibility measure.** Let $P$ be a Markov transition kernel on a measurable
space $(\mathcal X, \mathcal B)$ with countably generated $\mathcal B$. The chain is
$\varphi$-irreducible for a nontrivial $\sigma$-finite measure $\varphi$ if whenever
$\varphi(A) > 0$, every $x \in \mathcal X$ admits an integer $n \ge 1$ with $P^n(x, A) > 0$. A
measure $\psi$ is a maximal irreducibility measure if it is a $\sigma$-finite measure for which
the chain is $\psi$-irreducible and it dominates every such $\varphi$: $\varphi \ll \psi$.

Irreducibility is the field `phiIrreducible` of main's bundle
`MarkovChain.irreducibilityPetiteSetsAperiodicity`: $\varphi \ne 0$, and for every measurable $A$
with $\varphi(A) > 0$ and every $x$ the chain started at $x$ is in $A$ at some time $n \ge 1$
with positive probability. The bundle's own `maximalIrreducibilityMeasure` is a different
notion: it asks for a probability measure $\psi$ and, with no $\sigma$-finiteness, that a nonzero
measure be an irreducibility measure exactly when it is absolutely continuous with respect to
$\psi$; this definition keeps the page's $\sigma$-finite measures and its domination condition.

The page takes $P$ on a space whose $\sigma$-algebra is countably generated; this hypothesis is an
argument of the definition, and its formula does not use it.

Source: as defined on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`harris-recurrence-general-state-space.md`, which credits [S. P. Meyn and R. L. Tweedie,
*Markov Chains and Stochastic Stability* (Chapter 4 (§4.2), Chapter 9 (§9.1, Theorem 9.1.4), and
Chapter 10 (§10.4))][meyn2009markov] (not read; unverified) and [R. Douc, E. Moulines,
P. Priouret and P. Soulier, *Markov Chains* (Chapter 10)][douc2018markov] (not read;
unverified). -/
def IsMaxIrreducibilityMeasure (κ : Kernel α α) [IsMarkovKernel κ]
    [_hcg : MeasurableSpace.CountablyGenerated α] (ψ : Measure α) : Prop :=
  SigmaFinite ψ ∧ (MarkovChain.irreducibilityPetiteSetsAperiodicity α κ).1.phiIrreducible ψ ∧
    ∀ φ : Measure α, SigmaFinite φ →
      (MarkovChain.irreducibilityPetiteSetsAperiodicity α κ).1.phiIrreducible φ → φ ≪ ψ

/-- **Return time to a set.** For a measurable set $A$ and a path $(X_n)_{n \ge 0}$, the time
$\tau_A = \inf\{n \ge 1 : X_n \in A\}$, which is $\infty$ when the path is in $A$ at no time
$n \ge 1$. This is Mathlib's hitting time `MeasureTheory.hittingAfter` of $A$ by the coordinate
process after time $1$, the same formula as the field `returnTime` of main's bundle
`MarkovChain.irreducibilityPetiteSetsAperiodicity`.

The page takes $A$ measurable, in a space whose $\sigma$-algebra is countably generated; these
hypotheses are arguments of the definition, and its formula does not use them.

Source: as defined on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`harris-recurrence-general-state-space.md`, which credits [S. P. Meyn and R. L. Tweedie,
*Markov Chains and Stochastic Stability* (Chapter 4 (§4.2), Chapter 9 (§9.1, Theorem 9.1.4), and
Chapter 10 (§10.4))][meyn2009markov] (not read; unverified) and [R. Douc, E. Moulines,
P. Priouret and P. Soulier, *Markov Chains* (Chapter 10)][douc2018markov] (not read;
unverified). -/
noncomputable def returnTime [_hcg : MeasurableSpace.CountablyGenerated α] (A : Set α)
    (_hA : MeasurableSet A) : (ℕ → α) → WithTop ℕ :=
  hittingAfter (fun n ω => ω n) A 1

/-- **Number of visits to a set.** For a measurable set $A$ and a path $(X_n)_{n \ge 0}$, the
number $\eta_A = \sum_{n=1}^\infty \mathbf 1_A(X_n)$ of times $n \ge 1$ at which the path is in
$A$, an element of $\mathbb N \cup \{\infty\}$.

The page takes $A$ measurable, in a space whose $\sigma$-algebra is countably generated; these
hypotheses are arguments of the definition, and its formula does not use them.

Source: as defined on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`harris-recurrence-general-state-space.md`, which credits [S. P. Meyn and R. L. Tweedie,
*Markov Chains and Stochastic Stability* (Chapter 4 (§4.2), Chapter 9 (§9.1, Theorem 9.1.4), and
Chapter 10 (§10.4))][meyn2009markov] (not read; unverified) and [R. Douc, E. Moulines,
P. Priouret and P. Soulier, *Markov Chains* (Chapter 10)][douc2018markov] (not read;
unverified). -/
noncomputable def numVisits [_hcg : MeasurableSpace.CountablyGenerated α] (A : Set α)
    (_hA : MeasurableSet A) (ω : ℕ → α) : ℕ∞ :=
  {n : ℕ | 1 ≤ n ∧ ω n ∈ A}.encard

/-- **Harris recurrence.** Let $P$ be a Markov transition kernel on a measurable space
$(\mathcal X, \mathcal B)$ with countably generated $\mathcal B$, let $\mathbb P_x$ be the law of
the canonical Markov chain $(X_n)_{n \ge 0}$ with $X_0 = x$, and let $\psi$ be a maximal
irreducibility measure of the chain. The chain is Harris recurrent if for every $A \in \mathcal B$
with $\psi(A) > 0$ and every $x \in \mathcal X$,

$$\mathbb P_x(\eta_A = \infty) = 1,$$

where $\eta_A = \sum_{n=1}^\infty \mathbf 1_A(X_n)$ is the number of visits to $A$ after time
$0$. Here $\mathbb P_x$ is `markovChainMeasure κ (Measure.dirac x)` on the path space.

The page defines Harris recurrence for a $\psi$-irreducible chain, $\psi$ a maximal
irreducibility measure, on a space whose $\sigma$-algebra is countably generated; these hypotheses
are arguments of the definition, and its formula does not use them.

Source: as defined on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`harris-recurrence-general-state-space.md`, which credits [S. P. Meyn and R. L. Tweedie,
*Markov Chains and Stochastic Stability* (Chapter 4 (§4.2), Chapter 9 (§9.1, Theorem 9.1.4), and
Chapter 10 (§10.4))][meyn2009markov] (not read; unverified) and [R. Douc, E. Moulines,
P. Priouret and P. Soulier, *Markov Chains* (Chapter 10)][douc2018markov] (not read;
unverified). -/
def IsHarrisRecurrent (κ : Kernel α α) [IsMarkovKernel κ]
    [MeasurableSpace.CountablyGenerated α] (ψ : Measure α)
    (_hψ : IsMaxIrreducibilityMeasure κ ψ) : Prop :=
  ∀ A : Set α, ∀ hA : MeasurableSet A, 0 < ψ A → ∀ x : α,
    markovChainMeasure κ (Measure.dirac x) {ω | numVisits A hA ω = ⊤} = 1

/-- **Positive Harris recurrence.** Let $P$ be a Markov transition kernel on a measurable space
$(\mathcal X, \mathcal B)$ with countably generated $\mathcal B$, and let the chain be Harris
recurrent for a maximal irreducibility measure $\psi$. The chain is positive Harris recurrent if
it admits an invariant probability measure $\pi$: $\pi P = \pi$, where $\pi P$ is the measure
$A \mapsto \int P(x, A)\, \pi(dx)$ (Mathlib's `ProbabilityTheory.Kernel.Invariant`). The body is
the formula of the field `invariantProbability` of main's bundle
`MarkovChain.irreducibilityPetiteSetsAperiodicity`, whose `positiveRecurrent` is
$\psi$-irreducibility together with an invariant probability measure: positive Harris recurrence
is that positive recurrence with Harris recurrence in place of $\psi$-irreducibility.

The page phrases positivity through the invariant measure $\pi$ of the Harris recurrent chain,
unique up to a positive factor among $\sigma$-finite invariant measures, as
$\pi(\mathcal X) < \infty$, in which case $\pi$ normalizes to an invariant probability measure;
given that uniqueness, which the page states, this is the existence of an invariant probability
measure.

The page defines positive Harris recurrence for a Harris recurrent chain, $\psi$ a maximal
irreducibility measure, on a space whose $\sigma$-algebra is countably generated; these hypotheses
are arguments of the definition, and its formula does not use them.

Source: as defined on the repository page `graph/roadmap/Probability/markov-chains/`
`foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/`
`harris-recurrence-general-state-space.md`, which credits [S. P. Meyn and R. L. Tweedie,
*Markov Chains and Stochastic Stability* (Chapter 4 (§4.2), Chapter 9 (§9.1, Theorem 9.1.4), and
Chapter 10 (§10.4))][meyn2009markov] (not read; unverified) and [R. Douc, E. Moulines,
P. Priouret and P. Soulier, *Markov Chains* (Chapter 10)][douc2018markov] (not read;
unverified). -/
def IsPositiveHarrisRecurrent (κ : Kernel α α) [IsMarkovKernel κ]
    [MeasurableSpace.CountablyGenerated α] (ψ : Measure α)
    (hψ : IsMaxIrreducibilityMeasure κ ψ) (_hH : IsHarrisRecurrent κ ψ hψ) : Prop :=
  ∃ π : Measure α, IsProbabilityMeasure π ∧ Kernel.Invariant κ π

end MathlibExt.Probability.HarrisRecurrence
