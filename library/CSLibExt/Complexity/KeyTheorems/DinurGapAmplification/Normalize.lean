/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Properties
public import Mathlib.Data.List.Dedup

/-! Per-instance bounds for the regular powering step, and the list of usable letters. -/

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal

public abbrev Edge := ℕ × ℕ × List (ℕ × ℕ)

@[expose] public def Amplifies (c α : ℚ) (d D e : ℕ) (I J : CSPInstance) : Prop :=
  J.1 = I.1 ∧ J.2.1 ≤ I.2.1 ^ e ∧ (CSPWellFormed I → CSPWellFormed J) ∧
    J.2.2.length ≤ d * I.2.2.length ∧
    (∀ v, cspDegree J v ≤ D * (cspDegree I v + 1)) ∧
    ((∃ a, cspVal I a = 1) → ∃ a, cspVal J a = 1) ∧
    ∀ (δ : ℚ), 0 < δ → δ ≤ 1 → (∀ a, cspVal I a ≤ 1 - δ) →
      ∀ a, cspVal J a ≤ 1 - min α (c * δ)

@[expose] public def allowed (I : CSPInstance) (r : Edge) :=
  r.2.2.filter fun p => decide (p.1 < I.2.1 ∧ p.2 < I.2.1)

@[expose] public def labels (I : CSPInstance) :=
  ((I.2.2.flatMap (allowed I)).flatMap fun p => [p.1, p.2]).dedup

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal
