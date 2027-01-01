/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneratingFunctionMartingale
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Tests for the generating-function martingales of a Galton–Watson process

In both tests `Z 0 = 1`, and `Z (n + 1)` is the sum of the `L n i` over `i < Z n`; in the first the
numbers of children `L n i` are independent and have a common law.

* If `q` in `[0, 1]` is a fixed point of the generating function, the expected value of `q ^ Z n` is
  `q` for every `n`.
* Independence cannot be dropped: if all numbers of children are equal to one variable with the
  values `0` and `2`, each with probability `1 / 2`, the expected values of `0 ^ Z 2` and of
  `f 0 ^ Z 1` are different, so the identity for the conditional expectation fails.
-/

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExtTest.Probability.BranchingProcess.GeneratingFunctionMartingale

open MathlibExt.Probability MathlibExt.Probability.GaltonWatson

example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℕ}
    {L : ℕ → ℕ → Ω → ℕ} {Z : ℕ → Ω → ℕ} (hL : ∀ n i, Measurable (L n i))
    (hind : iIndepFun (fun q : ℕ × ℕ => L q.1 q.2) P) (hlaw : ∀ n i, P.map (L n i) = ν)
    (h0 : ∀ ω, Z 0 ω = 1) (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ range (Z n ω), L n i ω) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hf : pgf id ν q = q) (n : ℕ) : ∫ ω, q ^ Z n ω ∂P = q := by
  have hP := hind.isProbabilityMeasure
  obtain ⟨G, -, -, h⟩ := condExp_pow_and_martingale hL hind hlaw h0 hZ
  have h1 := (h (fun _ => q) (fun _ => hq) fun _ => hf).1.condExp_ae_eq (Nat.zero_le n)
  calc ∫ ω, q ^ Z n ω ∂P = ∫ ω, (P[fun ω => q ^ Z n ω | G 0]) ω ∂P := (integral_condExp _).symm
    _ = ∫ ω, q ^ Z 0 ω ∂P := integral_congr_ae h1
    _ = q := by simp [h0]

-- A fair coin, and the common number of children.
private noncomputable def coin : Measure Bool := (2⁻¹ : ENNReal) • Measure.count

private def children (ω : Bool) : ℕ := if ω then 2 else 0

private theorem integral_coin (g : Bool → ℝ) : ∫ ω, g ω ∂coin = (g true + g false) / 2 := by
  rw [coin, integral_smul_measure, integral_count, Fintype.sum_bool]
  simp
  ring

example : ∃ L : ℕ → ℕ → Bool → ℕ, ∃ Z : ℕ → Bool → ℕ, (∀ n i, L n i = children) ∧
    (∀ ω, Z 0 ω = 1) ∧ (∀ n ω, Z (n + 1) ω = ∑ i ∈ range (Z n ω), L n i ω) ∧
    ∫ ω, (0 : ℝ) ^ Z 2 ω ∂coin ≠ ∫ ω, pgf id (coin.map children) 0 ^ Z 1 ω ∂coin := by
  let Z (n : ℕ) (ω : Bool) : ℕ := Nat.rec 1 (fun _ z => ∑ _i ∈ range z, children ω) n
  refine ⟨fun _ _ => children, Z, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  have h1 : pgf id (coin.map children) 0 = 1 / 2 := by
    rw [pgf, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, integral_coin]
    norm_num [children]
  have h2 : Z 2 true = 4 ∧ Z 2 false = 0 ∧ Z 1 true = 2 ∧ Z 1 false = 0 := by decide
  rw [h1, integral_coin, integral_coin, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
  norm_num

end MathlibExtTest.Probability.BranchingProcess.GeneratingFunctionMartingale
