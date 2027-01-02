/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Kernel.FreshProduct

/-! # Tests for invariant laws with a fresh coordinate -/

namespace MathlibExtTest.FreshProduct

open MathlibExt MeasureTheory ProbabilityTheory Set

variable {A S : Type*} [MeasurableSpace A] [MeasurableSpace S] (π : Measure S)
  [IsProbabilityMeasure π]

-- Shift the old second coordinate into the first position, then append an independent draw.
example : IsProbabilityMeasure (π.prod π) ∧
    (Kernel.deterministic Prod.snd measurable_snd ×ₖ Kernel.const (S × S) π).Invariant
      (π.prod π) := by
  have h := invariant_fresh_coordinate_bij π Prod.snd (Kernel.const S π)
    (Kernel.deterministic Prod.snd measurable_snd ×ₖ Kernel.const (S × S) π) measurable_snd
    (fun _ _ _ => rfl) (fun x _ hB => Kernel.deterministic_prod_apply' _ _ x hB)
  exact h.1.mapsTo (x := π) ⟨inferInstance, by simp [Kernel.Invariant]⟩

-- When the first coordinate is retained, distinct initial laws give distinct invariant laws.
example (ν ρ : Measure A) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (hne : ν ≠ ρ) :
    ν.prod π ≠ ρ.prod π := by
  have h := invariant_fresh_coordinate_bij π Prod.fst (Kernel.id : Kernel A A)
    (Kernel.deterministic Prod.fst measurable_fst ×ₖ Kernel.const (A × S) π) measurable_fst
    (by
      intro a D hD
      change Measure.dirac a D = π ((fun _ => a) ⁻¹' D)
      rw [← Measure.map_apply measurable_const hD, Measure.map_const, measure_univ, one_smul])
    (fun x _ hB => Kernel.deterministic_prod_apply' _ _ x hB)
  exact fun he => hne (h.1.injOn ⟨inferInstance, Measure.id_comp⟩
    ⟨inferInstance, Measure.id_comp⟩ he)

variable (g : A × S → A) (P : Kernel A A) (Q : Kernel (A × S) (A × S))
  [IsMarkovKernel P] [IsMarkovKernel Q] (hg : Measurable g)
  (hP : ∀ a D, MeasurableSet D → P a D = π {s | g (a, s) ∈ D})
  (hQ : ∀ x B, MeasurableSet B → Q x B = π {j | (g x, j) ∈ B})

include hg hP hQ

-- The recovered first marginal is a probability fixed by a single transition.
example (μ : Measure (A × S)) [IsProbabilityMeasure μ] (h : Q.Invariant μ) :
    IsProbabilityMeasure (μ.map Prod.fst) ∧ (μ.map Prod.fst).bind P = μ.map Prod.fst :=
  ((invariant_fresh_coordinate_bij π g P Q hg hP hQ).2 μ ⟨inferInstance, h⟩).1

-- Test the product identity on arbitrary measurable sets, not just on rectangles.
example (μ : Measure (A × S)) [IsProbabilityMeasure μ] (h : Q.Invariant μ)
    (B : Set (A × S)) (hB : MeasurableSet B) :
    μ B = ∫⁻ a, π (Prod.mk a ⁻¹' B) ∂μ.map Prod.fst := by
  have hf := ((invariant_fresh_coordinate_bij π g P Q hg hP hQ).2 μ ⟨inferInstance, h⟩).2
  exact (congrArg (fun m : Measure (A × S) => m B) hf).trans (Measure.prod_apply hB)

-- Invariance forces the joint law to factor, not merely to have second marginal π.
example (μ : Measure (A × S)) [IsProbabilityMeasure μ] (h : Q.Invariant μ) (D : Set A) (B : Set S) :
    μ (D ×ˢ B) = μ.map Prod.fst D * π B := by
  have hf := ((invariant_fresh_coordinate_bij π g P Q hg hP hQ).2 μ ⟨inferInstance, h⟩).2
  exact (congrArg (fun m : Measure (A × S) => m (D ×ˢ B)) hf).trans (Measure.prod_prod D B)

-- Existence is equivalent even when no invariant law has been supplied on either side.
example : {ν : Measure A | IsProbabilityMeasure ν ∧ P.Invariant ν}.Nonempty ↔
    {μ : Measure (A × S) | IsProbabilityMeasure μ ∧ Q.Invariant μ}.Nonempty := by
  have h := (invariant_fresh_coordinate_bij π g P Q hg hP hQ).1
  rw [← h.image_eq, image_nonempty]

end MathlibExtTest.FreshProduct
