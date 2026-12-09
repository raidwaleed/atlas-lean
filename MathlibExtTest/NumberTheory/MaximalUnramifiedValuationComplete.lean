/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaximalUnramifiedValuationComplete

/-!
# Tests for `MathlibExt.NumberTheory.MaximalUnramifiedValuationComplete`

Positive nonzero tests for `IntermediateField.maximalUnramifiedSubextension_valuation` and
genuinely checked negative boundary tests showing that dropping the uniformizer hypothesis
causes the stated conclusion to fail.
-/

namespace MaximalUnramifiedValuationCompleteTest

/-- Positive nonzero test: the unique extended valuation `w` on `Kur` preserves `v` on
powers of the uniformizer `π` (with nonzero value `v π ^ 2 ≠ 0`), preserves the value group,
is rank-one discrete, and has `algebraMap K Kur π` as a uniformizer. -/
example (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    (π : K) (hπ : v.IsUniformizer π) :
    let Kur := IntermediateField.maximalUnramifiedSubextension v.valuationSubring K Ks
    ∃ w : Valuation Kur Γ,
      w (algebraMap K Kur (π ^ 2)) = v π ^ 2 ∧
      w (algebraMap K Kur (π ^ 2)) ≠ 0 ∧
      w (algebraMap K Kur π) < 1 ∧
      w.valueGroup = v.valueGroup := by
  intro Kur
  obtain ⟨w, hcomap, -, hvg, hw_disc, hw_unif⟩ :=
    IntermediateField.maximalUnramifiedSubextension_valuation K Ks Γ v π hπ
  refine ⟨w, ?_, ?_, ?_, hvg⟩
  · have h := congrArg (fun f : Valuation K Γ => f (π ^ 2)) hcomap
    simpa [Valuation.comap_apply, map_pow] using h
  · have h := congrArg (fun f : Valuation K Γ => f (π ^ 2)) hcomap
    rw [Valuation.comap_apply] at h
    rw [h, map_pow]
    exact pow_ne_zero 2 hπ.val_ne_zero
  · let _ := hw_disc
    exact hw_unif.val_lt_one

/-- Positive uniqueness test: any two valuations on `Kur` extending `v` coincide everywhere,
and in particular agree on the nonzero element `algebraMap K Kur (π ^ 3)`. -/
example (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    (π : K) (hπ : v.IsUniformizer π)
    (w₁ w₂ : Valuation
      (IntermediateField.maximalUnramifiedSubextension v.valuationSubring K Ks) Γ)
    (hw₁ : w₁.comap (algebraMap K _) = v)
    (hw₂ : w₂.comap (algebraMap K _) = v) :
    w₁ = w₂ ∧ w₁ (algebraMap K _ (π ^ 3)) ≠ 0 := by
  obtain ⟨w, -, huniq, -, -, -⟩ :=
    IntermediateField.maximalUnramifiedSubextension_valuation K Ks Γ v π hπ
  have heq : w₁ = w₂ := (huniq w₁ hw₁).trans (huniq w₂ hw₂).symm
  refine ⟨heq, ?_⟩
  have h := congrArg (fun f : Valuation K Γ => f (π ^ 3)) hw₁
  rw [Valuation.comap_apply] at h
  rw [h, map_pow]
  exact pow_ne_zero 3 hπ.val_ne_zero

/-- Negative boundary test 1: when all other hypotheses hold (complete rank-one discrete
valuation `v` with uniformizer `π` and separable closure `Ks`), replacing `π` by the nonzero
element `π ^ 2` (which still satisfies `v (π ^ 2) < 1` but is not a uniformizer) causes the
conclusion of `maximalUnramifiedSubextension_valuation` to fail. -/
example (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    (π : K) (hπ : v.IsUniformizer π) :
    let Kur := IntermediateField.maximalUnramifiedSubextension v.valuationSubring K Ks
    ¬ ∃ w : Valuation Kur Γ,
      w.comap (algebraMap K Kur) = v ∧
      (∀ w' : Valuation Kur Γ, w'.comap (algebraMap K Kur) = v → w' = w) ∧
      w.valueGroup = v.valueGroup ∧
      ∃ hw : w.IsRankOneDiscrete,
        letI := hw
        w.IsUniformizer (algebraMap K Kur (π ^ 2)) := by
  intro Kur
  rintro ⟨w, hcomap, -, -, hw_disc, hw_unif⟩
  let _ := hw_disc
  obtain ⟨w₀, hcomap₀, huniq₀, -, hw₀_disc, hw₀_unif⟩ :=
    IntermediateField.maximalUnramifiedSubextension_valuation K Ks Γ v π hπ
  have hww₀ : w = w₀ := huniq₀ w hcomap
  subst hww₀
  have h1 : w (algebraMap K Kur (π ^ 2)) = w (algebraMap K Kur π) :=
    hw_unif.val.trans hw₀_unif.val.symm
  have hval : w (algebraMap K Kur (π ^ 2)) = v π * v π := by
    have h := congrArg (fun f : Valuation K Γ => f (π ^ 2)) hcomap
    simpa [Valuation.comap_apply, sq] using h
  have hval1 : w (algebraMap K Kur π) = v π := by
    have h := congrArg (fun f : Valuation K Γ => f π) hcomap
    simpa [Valuation.comap_apply] using h
  rw [hval, hval1] at h1
  have hlt : v π * v π < 1 * v π :=
    mul_lt_mul_of_pos_right hπ.val_lt_one hπ.val_pos
  rw [one_mul] at hlt
  exact ne_of_lt hlt h1

/-- Negative boundary test 2: replacing `π` by the unit `1` (all other hypotheses holding)
causes the uniformizer conclusion to fail since `w 1 = 1` is not strictly less than `1`. -/
example (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)] :
    let Kur := IntermediateField.maximalUnramifiedSubextension v.valuationSubring K Ks
    ¬ ∃ w : Valuation Kur Γ,
      w.comap (algebraMap K Kur) = v ∧
      (∀ w' : Valuation Kur Γ, w'.comap (algebraMap K Kur) = v → w' = w) ∧
      w.valueGroup = v.valueGroup ∧
      ∃ hw : w.IsRankOneDiscrete,
        letI := hw
        w.IsUniformizer (algebraMap K Kur 1) := by
  intro Kur
  rintro ⟨w, -, -, -, hw_disc, hw_unif⟩
  let _ := hw_disc
  have hlt : w (algebraMap K Kur 1) < 1 := hw_unif.val_lt_one
  rw [map_one, map_one] at hlt
  exact lt_irrefl 1 hlt

end MaximalUnramifiedValuationCompleteTest
