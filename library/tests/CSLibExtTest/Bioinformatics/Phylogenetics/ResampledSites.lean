/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.ResampledSites

/-! Tests for a single site and for a split given by the side containing the reference leaf. -/

open ResampledSites MeasureTheory ProbabilityTheory Filter
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped Topology

variable {X σ : Type} [Fintype X] [DecidableEq X] {Ω : Type*}

example (est : (Fin 1 → X → σ) → UnrootedBinaryTree X) (M : Fin 1 → X → σ)
    (A : Finset X) (J : ℕ → Ω → Fin 1 → Fin 1) {B : ℕ} (hB : 0 < B) (ω : Ω) :
    monteCarloSupport est M A J B ω = if A ∈ edgeSplits (est M) then 1 else 0 := by
  have h (i : ℕ) : J i ω = id := Subsingleton.elim _ _
  have hb : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  simp only [monteCarloSupport, Cslib.MachineLearning.Sampling.mcEstimate, h, Function.comp_id,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hb]

example {m : ℕ} [MeasurableSpace Ω] (est : (Fin m → X → σ) → UnrootedBinaryTree X)
    (M : Fin m → X → σ) (A : Finset X) (a : X) (ha : a ∈ A)
    (P : Measure Ω) [IsProbabilityMeasure P] (J : ℕ → Ω → Fin m → Fin m) (hm : 0 < m)
    (hJ : ∀ i, Measurable (J i)) (hi : iIndepFun J P)
    (hu : ∀ i j, P.real {ω | J i ω = j} = 1 / (m : ℝ) ^ m) :
    ∀ᵐ ω ∂P, Tendsto (fun B => monteCarloSupport est M A J B ω) atTop
      (𝓝 (bootstrapSupport est a M Aᶜ)) := by
  simpa only [ite_eq_left ha] using (conditional_support_limit est M A a P J hm hJ hi hu).2.2.1
