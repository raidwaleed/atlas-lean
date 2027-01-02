/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.BindingNeuron

/-! # Memory in the observed interspike intervals of an inhibitory binding neuron -/

public section

namespace WantedExt.Biology.Neuroscience.BindingNeuronWanted

open MeasureTheory Domains.Biology.Neuroscience.BindingNeuron

/-- **No finite Markov order for the stationary interspike intervals.** On a probability
space with law $P$, let $T_0,T_1,\ldots$ be stationary output intervals of a threshold-two
binding neuron with Poisson input of rate $r>0$, storage time $\tau$ and inhibitory feedback
delay $0<\Delta<\tau$. Each excitatory input expires at age $\tau$. Two stored inputs cause
a spike and clear the store. The spike enters the line for time $\Delta$ if the line is empty
and is ignored otherwise. When the inhibitory impulse arrives it clears the store before any
simultaneous input. The initial remaining delay lies in $(0,\Delta]$ and is independent of all
future input gaps.

For every $n\ge 0$ there is a Borel set $B$ of next-interval values for which no measurable
$k:\mathbb R^n\to[0,1]$ satisfies

$$
\int_A k(T_1,\ldots,T_n)\,dP=P(A\cap\{T_{n+1}\in B\})
$$

for every event $A$ defined by a Borel set of histories $(T_0,\ldots,T_n)$. Thus the conditional
law given the full history cannot discard $T_0$, even up to null sets. For $n=0$ this rules
out a constant conditional probability for that event.

Source: the roadmap page *Non-Markovian interspike intervals of an inhibitory binding neuron
with delayed feedback* credits K. G. Kravchuk and A. K. Vidybida, *Firing statistics of
inhibitory neuron with delayed feedback. II: Non-Markovian behavior*, Biosystems 112 (2013),
pp. 233–248 (not read; unverified), and the preprint arXiv:1210.3229 (2012), binding neuron
model, feedback line and main theorem (not read; unverified). -/
theorem_wanted not_finite_order {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r τ Δ : ℝ) :
    0 < r → 0 < Δ → Δ < τ → ∀ T : ℕ → Ω → ℝ,
      Nonempty (StationaryOutput P r τ Δ T) → ∀ n : ℕ, usesFirst P T n

end WantedExt.Biology.Neuroscience.BindingNeuronWanted
