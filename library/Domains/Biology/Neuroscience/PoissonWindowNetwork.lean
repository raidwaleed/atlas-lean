/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.SpikingNetworkErgodicity
public import MathlibExt.Probability.Distributions.PoissonVoid
public import MathlibExt.Probability.MarkovChain.LyapunovReturn

/-!
**Feedback spiking network on binned histories.** The state $z_i$ counts neuron $i$'s spikes in
the last window. Conditional on $z$, independent Poisson clocks with rates $r_i(z)$ generate the
next window of duration $\tau$. When all clocks are silent the entire history is replaced by zero.

Source: construction derived here as a discrete-time example of [S. Habenschuss, Z. Jonke and
W. Maass, *Stochastic computations in cortical microcircuit models*
(Methods, Lemma 2)][habenschuss2013stochastic] (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Domains.Biology.Neuroscience.SpikingNetworkErgodicity

namespace Domains.Biology.Neuroscience.PoissonWindowNetwork

variable {J : Type*} [Fintype J]

/-- **Transition law of the window counts.** Given the counts $z$ in the preceding window,
$K(z,\cdot)=\bigotimes_i\operatorname{Poisson}(r_i(z)\tau)$. Thus the rates may depend on the
spiking history of every neuron, but stay constant within the next window.

Source: the binned feedback model is defined here as an example for [S. Habenschuss, Z. Jonke and
W. Maass, *Stochastic computations in cortical microcircuit models*
(Methods, Lemma 2)][habenschuss2013stochastic] (not read; unverified). -/
noncomputable def windowKernel (τ : ℝ≥0) (rate : (J → ℕ) → J → ℝ≥0) : Kernel (J → ℕ) (J → ℕ) :=
  ⟨fun z ↦ Measure.pi fun i ↦ poissonMeasure (rate z i * τ), Measurable.of_discrete⟩

/-- **The window transition has total mass one.** For every history $z$, $K(z,\Omega)=1$.

Source: normalization is derived here for the binned example of the network setting in
[S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit models*
(Methods, Lemma 2)][habenschuss2013stochastic] (not read; unverified). -/
instance instMarkovWindowKernel (τ : ℝ≥0) (rate : (J → ℕ) → J → ℝ≥0) :
    IsMarkovKernel (windowKernel τ rate) where
  isProbabilityMeasure z := inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun i ↦ poissonMeasure (rate z i * τ)))

/-- **A silent bin erases the history.** If $\sum_i r_i(z)\le R$ then
$K(z,\{0\})=\exp(-\tau\sum_i r_i(z))\ge\exp(-R\tau)$. This computes the mass of the empty
history from the clock laws rather than assuming a minorization.

Source: derived here from independent Poisson counts to realize the silent-window bound of
[S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit models*
(Methods, Lemma 2)][habenschuss2013stochastic] (not read; unverified). -/
theorem silenceReset (τ R : ℝ≥0) (rate : (J → ℕ) → J → ℝ≥0) (z : J → ℕ)
    (hrate : ∑ i, rate z i ≤ R) :
    ENNReal.ofReal (Real.exp (-(R * τ : ℝ≥0))) ≤ windowKernel τ rate z {0} := by
  classical
  have heq : ({0} : Set (J → ℕ)) = {k | ∀ i ∈ Finset.univ, k i = 0} := by
    ext k
    simp [funext_iff]
  change _ ≤ (Measure.pi fun i ↦ poissonMeasure (rate z i * τ)) {0}
  rw [heq, pi_poissonMeasure_zero_on]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  push_cast
  rw [← Finset.sum_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hrate) τ.2)

/-- **Uniform ergodicity of the bounded-rate window network.** If every history satisfies
$\sum_i r_i(z)\le R$, the window chain has a unique stationary law and its contraction and
convergence bounds after $n$ bins are $(1-\exp(-R\tau))^n$.

Source: derived here for binned Poisson counts using the fixed-input argument of [S. Habenschuss,
Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit models*
(Methods, Lemma 2)][habenschuss2013stochastic] (not read; unverified). -/
theorem windowErgodicity (τ R : ℝ≥0) (rate : (J → ℕ) → J → ℝ≥0)
    (hrate : ∀ z, ∑ i, rate z i ≤ R) :
    ∃ π : ProbabilityMeasure (J → ℕ),
      Kernel.UniformBlockLimit (fun n : ℕ ↦ windowKernel τ rate ^ n) 1
        (1 - Real.exp (-(R * τ : ℝ≥0))) π := by
  apply fixedInput _ (Kernel.pow_add _) 1 (R * τ) 0
  intro z B _ hz
  simp only [pow_one]
  have hm := (silenceReset τ R rate z (hrate z)).trans
    (measure_mono (μ := windowKernel τ rate z) (singleton_subset_iff.mpr hz))
  simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono (measure_ne_top _ _) hm

end Domains.Biology.Neuroscience.PoissonWindowNetwork
