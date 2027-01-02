/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PosteriorEntropyDrop
import Mathlib.Tactic

/-!
# Tests for the entropy drop of a finite parameter

* An observation independent of the parameter: the posterior is the prior, the entropy does not
  drop, and the weighted divergences of the conditional laws sum to $0$. This example assumes a
  probability measure $\nu$ on the observations and a probability measure $\alpha$ on a finite set
  of parameters with measurable singletons.
* The general identity. This example assumes a probability measure $\rho$ on pairs of an
  observation and a parameter in a finite set with measurable singletons, and a Markov kernel
  $\psi$ with $\nu \otimes \psi = \rho$, where $\nu$ is the law of the observation.
-/

namespace MathlibExtTest.PosteriorEntropyDrop

open MeasureTheory ProbabilityTheory InformationTheory Real
open MathlibExt.InformationTheory.PosteriorEntropyDrop

/-- For a probability measure $\nu$ on the observations and a probability measure $\alpha$ on a
finite set of parameters with measurable singletons, under the product law $\nu \otimes \alpha$,
where the observation is independent of the parameter, the weighted Kullback–Leibler divergences of
the conditional laws of the observation from its law sum to $0$. -/
example {𝒵 ℬ : Type*} [MeasurableSpace 𝒵] [MeasurableSpace ℬ] [Fintype ℬ]
    [MeasurableSingletonClass ℬ] (ν : Measure 𝒵) [IsProbabilityMeasure ν] (α : Measure ℬ)
    [IsProbabilityMeasure α] :
    ∑ b ∈ Finset.univ.filter (fun b => 0 < (ν.prod α).real {p | p.2 = b}),
        (ν.prod α).real {p | p.2 = b} *
          (klDiv (((ν.prod α)[|{p | p.2 = b}]).map Prod.fst) ((ν.prod α).map Prod.fst)).toReal =
      0 := by
  have hfst : (ν.prod α).map Prod.fst = ν := Measure.map_fst_prod.trans (by simp)
  have hρ : (ν.prod α).map Prod.fst ⊗ₘ Kernel.const 𝒵 α = ν.prod α := by
    rw [hfst, Measure.compProd_const]
  rw [← entropy_sub_integral_entropy_eq_sum_klDiv (ν.prod α) (Kernel.const 𝒵 α) hρ, hfst]
  have hb : ∀ b, (ν.prod α).real {p | p.2 = b} = α.real {b} := fun b => by
    have : {p : 𝒵 × ℬ | p.2 = b} = Set.univ ×ˢ {b} := by ext p; simp
    rw [this, measureReal_prod_prod, probReal_univ, one_mul]
  simp [hb]

/-- For a probability measure $\rho$ on pairs of an observation and a parameter in a finite set with
measurable singletons, and a Markov kernel $\psi$ from observations to parameters with
$\nu \otimes \psi = \rho$, where $\nu$ is the law of the observation, the entropy of the parameter
minus the mean entropy of $\psi$ is the weighted sum of the Kullback–Leibler divergences of the
conditional laws of the observation from $\nu$. -/
example {𝒵 ℬ : Type*} [MeasurableSpace 𝒵] [MeasurableSpace ℬ] [Fintype ℬ]
    [MeasurableSingletonClass ℬ] (ρ : Measure (𝒵 × ℬ)) [IsProbabilityMeasure ρ]
    (ψ : Kernel 𝒵 ℬ) [IsMarkovKernel ψ] (hρ : ρ.map Prod.fst ⊗ₘ ψ = ρ) :
    ∑ b, negMulLog (ρ.real {p | p.2 = b}) -
        ∫ z, ∑ b, negMulLog ((ψ z).real {b}) ∂(ρ.map Prod.fst) =
      ∑ b ∈ Finset.univ.filter (fun b => 0 < ρ.real {p | p.2 = b}),
        ρ.real {p | p.2 = b} *
          (klDiv ((ρ[|{p | p.2 = b}]).map Prod.fst) (ρ.map Prod.fst)).toReal :=
  entropy_sub_integral_entropy_eq_sum_klDiv ρ ψ hρ

end MathlibExtTest.PosteriorEntropyDrop
