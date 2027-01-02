/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.LowerSlopeBounds

open MathlibExt Filter Set Topology

/-- A lower right limit of `-∞` at the initial endpoint needs no finite lower bound. -/
example {a b K : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : liminf (fun h ↦ (((f (a + h) - f a) / h : ℝ) : EReal)) (𝓝[>] 0) = ⊥)
    (hi : ∀ t ∈ Ioo a b, liminf (fun h ↦ (((f (t + h) - f t) / h : ℝ) : EReal))
      (𝓝[>] 0) ≤ K) : f b - f a ≤ K * (b - a) := by
  refine endpoint_le_of_one_sided_liminf a b K f hab hf (.inl fun t ht ↦ ?_)
  rcases ht.1.eq_or_lt with rfl | h
  · exact ha.le.trans bot_le
  · exact hi t ⟨h, ht.2⟩

/-- Nonpositive lower left limits on `(a,b]` alone compare the endpoint values. -/
example {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hl : ∀ t ∈ Ioc a b, liminf (fun h ↦ (((f t - f (t - h)) / h : ℝ) : EReal))
      (𝓝[>] 0) ≤ 0) : f b ≤ f a := by
  simpa only [zero_mul, sub_nonpos] using endpoint_le_of_one_sided_liminf a b 0 f hab hf
    (.inr (.inl (by simpa only [EReal.coe_zero] using hl)))
