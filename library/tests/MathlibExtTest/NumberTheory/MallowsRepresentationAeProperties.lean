/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationAeProperties

/-!
# Tests for typical Mallows representations

Specialize each almost-everywhere conclusion to concrete periods, prefixes or factors.
-/

open MetaMathlibExt MeasureTheory Set

private theorem typical_not_period_two_after_four :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), Irrational x →
      ¬ ∀ n ≥ 4, mallowsRep x (n + 2) = mallowsRep x n := by
  filter_upwards [mallowsRep_ae_properties.1] with x hx hi hper
  exact hx hi ⟨2, 4, by decide, hper⟩

private theorem typical_three_letter_return :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), Irrational x →
      ∃ k p : ℕ, 0 < p ∧ ∀ t < 3, mallowsRep x (k + p + t) = mallowsRep x (k + t) := by
  filter_upwards [mallowsRep_ae_properties.2.1] with x hx hi
  obtain ⟨k, hk⟩ := hx hi
  exact ⟨k, hk 3⟩

private theorem typical_middle_left_right_factor :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), Irrational x →
      InfiniteWord.IsFactor [.M, .L, .R] (mallowsRep x) := by
  filter_upwards [mallowsRep_ae_properties.2.2] with x hx hi
  exact hx hi [.M, .L, .R]
