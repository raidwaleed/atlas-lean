/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.GronwallEnergy

/-! # Gronwall with zero input -/

open MeasureTheory Set
open MathlibExt.Analysis.PDE.GronwallEnergy

example {v : ℝ → ℝ} {T C : ℝ} (ht : 0 < T) (hc : 0 ≤ C) (hi : IntegrableOn v (Ioc 0 T))
    (hn : ∀ t, 0 ≤ v t)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), v t ≤ C * ∫ s in Ioc 0 t, v s) :
    (∫ s in Ioc 0 T, v s) = 0 := by
  apply le_antisymm _ (integral_nonneg hn)
  apply terminal_bound ht hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simpa using integral_bound (g := fun _ => 0) hc hi (integrable_const _) hn
    (fun _ => le_rfl) (by simpa using h) (Ioc_subset_Icc_self hs)
