/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.UniformPerplexityComplete

/-!
# Tests for `UniformPerplexityComplete`

Positive nonzero evaluations of `perTokenPerplexity_uniform` on concrete finite vocabularies
($|V| = 4$ with multi-token sentences, and $|V| = 1$ with an empty sentence), plus a negative
boundary test showing the conclusion fails when the nonempty-corpus hypothesis is dropped.
-/

namespace CSLibExtTest.ComputerScience.UniformPerplexityComplete

open Cslib.MachineLearning.InformationTheory
open scoped ENNReal

/-- Explicit uniform `PMF` on a finite nonempty vocabulary. -/
private noncomputable def unifPMF (V : Type*) [Fintype V] [Nonempty V] : PMF V :=
  ⟨fun _ => (Fintype.card V : ℝ≥0∞)⁻¹, by
    have hne0 : (Fintype.card V : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hnetop : (Fintype.card V : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    convert hasSum_fintype (fun _ : V => (Fintype.card V : ℝ≥0∞)⁻¹)
    simp [ENNReal.mul_inv_cancel hne0 hnetop]⟩

/-- Positive nonzero test: a uniform predictor over `Fin 4` has per-token perplexity $4$ on a
nonempty corpus of two sentences. -/
example :
    let q : List (Fin 4) → PMF (Fin 4) := fun _ => unifPMF (Fin 4)
    let s₁ : List {t : Fin 4 // t ≠ 0} := [⟨1, by decide⟩, ⟨2, by decide⟩]
    let s₂ : List {t : Fin 4 // t ≠ 0} := [⟨3, by decide⟩]
    perTokenPerplexity q 0 (.inr [s₁, s₂]) = some (4 : ℝ≥0∞) := by
  intro q s₁ s₂
  have h := perTokenPerplexity_uniform q 0 [s₁, s₂] (by simp) (fun _ _ => rfl)
  simpa using h

/-- Positive boundary test: when `stop` is the only vocabulary token ($|V| = 1$), any nonempty
corpus of empty sentences has perplexity $1$. -/
example :
    let q : List (Fin 1) → PMF (Fin 1) := fun _ => unifPMF (Fin 1)
    perTokenPerplexity q 0 (.inr [[]]) = some (1 : ℝ≥0∞) := by
  intro q
  have h := perTokenPerplexity_uniform q 0 [[]] (by simp) (fun _ _ => rfl)
  simpa using h

/-- Negative boundary test: dropping only `hsentences : sentences ≠ []` makes the conclusion of
`perTokenPerplexity_uniform` fail, since an empty corpus has `perTokenPerplexity = none`. -/
example :
    let q : List (Fin 4) → PMF (Fin 4) := fun _ => unifPMF (Fin 4)
    perTokenPerplexity q 0 (.inr []) ≠ some (Fintype.card (Fin 4) : ℝ≥0∞) := by
  intro q
  have hnone : perTokenPerplexity q 0 (.inr []) = none := by
    have hspec := (perTokenPerplexity_spec q 0 (.inr [])).2.1
    exact hspec.mpr (by simp [heldOutTokenSample])
  rw [hnone]
  simp

end CSLibExtTest.ComputerScience.UniformPerplexityComplete
