/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.GenomeSizeGeneration
public import Domains.Biology.PopulationGenetics.GenomeSizeLogDrift
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Invariance

/-!
# Stationary genome size distribution without selection

In the genome size model of Fischer, Bernard, Beslon and Knibbe
(`Domains.Biology.PopulationGenetics.GenomeSizeLogDrift`), a genome of size `s` undergoes, in
each generation, a Poisson number of mutations with mean `μ s`, `μ` the total per-base rate,
each acting as in the single-mutation kernel `M_1` (`GenomeSizeModel.oneMutationKernel`); a size
that ends at `0` is reassigned to `1`. This gives the generational kernel `M_G`
(`Domains.Biology.PopulationGenetics.GenomeSizeGeneration.generationKernel`), whose states are
the sizes `1, 2, …`.

The target `doeblin_and_stationary_genome_size_distribution` states Doeblin's condition in `g`
steps for a Markov kernel on a countable space, and, under `(2 log 2 - 1) μ_dup < μ_ldel`, the
existence, uniqueness and attraction of a stationary distribution of `M_G`.

A size distribution is a probability measure on `ℕ`; a distribution on the sizes `1, 2, …` is
one with no mass at `0`. The law after `t` steps of a kernel `κ` from an initial distribution
`μ` is `μ.bind (κ ^ t)`, a stationary distribution is an invariant probability measure
(`ProbabilityTheory.Kernel.Invariant`), and the `ℓ¹` distance between two distributions on a
countable space is Mathlib's total variation norm `MeasureTheory.tvDist`, which for probability
measures is the sum over the states of the absolute differences of the masses.

## References

* S. Fischer, S. Bernard, G. Beslon and C. Knibbe, *A model for genome size evolution*, Bulletin
  of Mathematical Biology 76(9) (2014), 2249–2291, PMC4153982, Theorems 1 and 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace WantedExt.Biology.PopulationGenetics.GenomeSizeStationary

open Domains.Biology.PopulationGenetics.GenomeSizeLogDrift
open Domains.Biology.PopulationGenetics.GenomeSizeGeneration

universe u

/-- **Stationary genome size distribution without selection.**

1. (Doeblin's condition in $g$ steps.) Let $\kappa$ be a Markov kernel on a countable space $S$
   in which every singleton is measurable. If, for some $g \ge 1$, some state $i_f$ and some
   $\varepsilon > 0$, $\kappa^g(i, \{i_f\}) \ge \varepsilon$ for every state $i$, then $\kappa$
   has a stationary distribution $\pi$, it is the only stationary distribution, and for every
   initial distribution $\mu$ and every $t \ge 0$,
   $\|\mu \kappa^t - \pi\|_1 \le 2 (1 - \varepsilon)^{\lfloor t / g \rfloor}$.
   The hypothesis says that the whole space is a small set with a point mass:
   `ProbabilityTheory.Kernel.IsSmallSetWith κ Set.univ g ε (Measure.dirac i_f)` of
   `MathlibExt.Probability.MarkovChain.SmallSets` (the Doeblin minorization condition), written
   here in the page's entry form.
2. If $(2 \log 2 - 1) \mu_{\mathrm{dup}} < \mu_{\mathrm{ldel}}$, then the generational kernel
   $M_G$ has a stationary distribution $\nu_\infty$ on the sizes $1, 2, \dots$, it is the only
   one there, and $\|\nu_0 M_G^t - \nu_\infty\|_1 \to 0$ as $t \to \infty$ for every initial
   distribution $\nu_0$ on the sizes $1, 2, \dots$.

The corollary for general rearrangement laws is a separate planned page, with an irreducibility
hypothesis: without it the conclusion fails, for example for laws that keep the parity of the
size.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Theorems 1 and 2. -/
theorem_wanted doeblin_and_stationary_genome_size_distribution :
    (∀ {S : Type u} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
        (κ : Kernel S S) [IsMarkovKernel κ] (g : ℕ) (i_f : S) (ε : ℝ),
        1 ≤ g → 0 < ε → (∀ i, ε ≤ ((κ ^ g) i).real {i_f}) →
        ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π ∧
          (∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
          ∀ μ : Measure S, IsProbabilityMeasure μ → ∀ t : ℕ,
            tvDist (μ.bind (κ ^ t)) π ≤ 2 * (1 - ε) ^ (t / g)) ∧
    ∀ M : GenomeSizeModel, (2 * Real.log 2 - 1) * M.dupRate < M.ldelRate →
      ∃ ν_inf : Measure ℕ, IsProbabilityMeasure ν_inf ∧ ν_inf {0} = 0 ∧
        (generationKernel M).Invariant ν_inf ∧
        (∀ ν : Measure ℕ, IsProbabilityMeasure ν → ν {0} = 0 →
          (generationKernel M).Invariant ν → ν = ν_inf) ∧
        ∀ ν₀ : Measure ℕ, IsProbabilityMeasure ν₀ → ν₀ {0} = 0 →
          Tendsto (fun t : ℕ => tvDist (ν₀.bind (generationKernel M ^ t)) ν_inf) atTop (𝓝 0)

end WantedExt.Biology.PopulationGenetics.GenomeSizeStationary
