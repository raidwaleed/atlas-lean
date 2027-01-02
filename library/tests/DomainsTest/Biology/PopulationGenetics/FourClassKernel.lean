/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.FourClassKernel
import Mathlib.Tactic.NormNum

/-!
# Tests for the four-class Wright–Fisher kernel
-/

namespace DomainsTest.Biology.PopulationGenetics.FourClassKernel

open Domains.Biology.PopulationGenetics.FourClassKernel
open MathlibExt.Probability.MarkovChainConstruction
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Biology.PopulationGenetics.WrightFisherChain
open MeasureTheory

private def initial : Census 3 := histogram fun i => (i == 0, false)

example : count (cells Prod.fst true) initial = 1 := by decide
example : count (cells Prod.snd true) initial = 0 := by decide

private theorem half : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) := ⟨by norm_num, le_rfl⟩

-- Odd census size, nonmultiplicative fitnesses, and maximal recombination.
private def fitness (g : Bool × Bool) : ℝ := if g = (true, true) then 2 else 1

private theorem positive (g) : 0 < fitness g := by unfold fitness; split <;> norm_num

example : ∑ m, (kernel (by decide) positive half initial).real {m} = 1 :=
  ((recombination_kernel_and_marginals (by decide) positive half initial).1 initial).2.2.2

-- Conditioning uses all four counts, not just the allele count.
example : IsFiniteMarkovChain (fun t ω => count (cells Prod.snd true) (ω t))
    (wrightFisher 3) Filtration.piLE
    (markovChainMeasure (kernel (by decide) (w := fun _ => 1) (fun _ => one_pos) half)
      (Measure.dirac initial)) := by
  have law := recombination_kernel_and_marginals (by decide) (w := fun _ => 1)
    (fun _ => one_pos) half initial
  exact (law.2.2.2.2.2 (fun _ _ => rfl) Prod.snd (.inr rfl) true).1

-- An absent allele stays absent. The identity needs no positive history probability.
example (t : ℕ) (h : ↥(Finset.Iic t) → Census 3)
    (hh : h ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = initial) :
    let P := markovChainMeasure (kernel (by decide) (w := fun _ => 1) (fun _ => one_pos) half)
      (Measure.dirac initial)
    P.real (history t h ∩ {ω | count (cells Prod.snd true) (ω (t + 1)) = 0}) =
      P.real (history t h) := by
  have law := recombination_kernel_and_marginals (by decide) (w := fun _ => 1)
    (fun _ => one_pos) half initial
  have h0 : count (cells Prod.snd true) initial = 0 := by decide
  simpa only [hh, h0, wrightFisher_prob_zero_zero, mul_one] using
    (law.2.2.2.2.2 (fun _ _ => rfl) Prod.snd (.inr rfl) true).2 t h 0

end DomainsTest.Biology.PopulationGenetics.FourClassKernel
