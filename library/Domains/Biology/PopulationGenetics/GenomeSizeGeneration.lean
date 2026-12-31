/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.GenomeSizeLogDrift
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The generational kernel of the genome size model

In the genome size model of Fischer, Bernard, Beslon and Knibbe
(`Domains.Biology.PopulationGenetics.GenomeSizeLogDrift`), a genome of size `s` undergoes, in
each generation, a Poisson number of mutations with mean `μ s`, `μ` the total per-base rate,
each acting as in the single-mutation kernel `M_1` (`GenomeSizeModel.oneMutationKernel`); a size
that ends at `0` is reassigned to `1`. This gives the generational kernel `M_G`
(`generationKernel`), whose states are the sizes `1, 2, …`.

## Main definitions

* `generationLaw`: the law of the size after one generation from a size `s`.
* `generationKernel`: the generational kernel `M_G`, the kernel on `ℕ` that sends `s` to
  `generationLaw M s`.

## References

* S. Fischer, S. Bernard, G. Beslon and C. Knibbe, *A model for genome size evolution*, Bulletin
  of Mathematical Biology 76(9) (2014), 2249–2291, PMC4153982, Theorem 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.GenomeSizeGeneration

open Domains.Biology.PopulationGenetics.GenomeSizeLogDrift

/-- **Size after one generation.** From size $s$, the number $N$ of mutations in a generation is
Poisson with mean $\mu s$, $\mu = \mu_{\mathrm{ins}} + \mu_{\mathrm{sdel}} + \mu_{\mathrm{dup}}
+ \mu_{\mathrm{ldel}}$; given $N = n$, the size after these $n$ mutations has law $M_1^n(s, \cdot)$,
$M_1$ the single-mutation kernel; and a size that ends at $0$ is reassigned to $1$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, the generational matrix $M_G$ of Theorem 2. -/
noncomputable def generationLaw (M : GenomeSizeModel) (s : ℕ) : Measure ℕ :=
  ((poissonMeasure (M.totalRate * s)).bind fun n => (M.oneMutationKernel ^ n) s).map
    fun x => max x 1

/-- **The generational kernel** $M_G$: the Markov kernel on the sizes that sends a size $s$ to
the law of the size after one generation from $s$ (`generationLaw`). It charges only the sizes
$1, 2, \dots$; without selection, the size distribution of the population evolves as
$\nu_{t+1} = \nu_t M_G$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, the generational matrix $M_G$ of Theorem 2. -/
noncomputable def generationKernel (M : GenomeSizeModel) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable (generationLaw M)

end Domains.Biology.PopulationGenetics.GenomeSizeGeneration
