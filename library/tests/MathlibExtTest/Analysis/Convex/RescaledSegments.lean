/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.RescaledSegments
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rescaling from a point outside the convex set

On the nonnegative real ray take `x = -1`. Test a nonzero recession direction and the
constant sequence at the endpoint, for which every point selected at radius zero is the endpoint.
-/

open Set Filter MathlibExt.Analysis.Convex.RescaledSegments
open scoped Topology

namespace MathlibExtTest.Analysis.Convex.RescaledSegments

example : ∃ (y p : ℕ → ℝ), (∀ n, y n ∈ Ici (0 : ℝ)) ∧
    (∀ᶠ n in atTop, ∀ q : ℝ, (q ∈ affineSegment ℝ 0 (y n) ∧ dist q 0 = 2) ↔ q = p n) ∧
      Tendsto p atTop (𝓝 2) := by
  have h := recession_and_fixed_radius (Ici (0 : ℝ)) nonempty_Ici isClosed_Ici
    (convex_Ici _) (-1) 1
  obtain ⟨y, t, hy, ht, ht₀, hv⟩ := h.1.mp (by
    intro z hz r hr
    exact add_nonneg hz (by simpa using hr))
  obtain ⟨p, hp, hpv, _⟩ := h.2 y t hy ht ht₀ hv 0 le_rfl 2 (by norm_num)
  exact ⟨y, p, hy, by simpa using hp, by simpa using hpv⟩

example : ∃ p : ℕ → ℝ, (∀ᶠ n in atTop, ∀ q : ℝ,
      (q ∈ affineSegment ℝ (0 : ℝ) 0 ∧ dist q 0 = 0) ↔ q = p n) ∧
    Tendsto p atTop (𝓝 0) ∧ ∀ n, p n = 0 := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := (recession_and_fixed_radius (Ici (0 : ℝ)) nonempty_Ici isClosed_Ici
    (convex_Ici _) (-1) 0).2 (fun _ => 0) (fun n => 1 / ((n : ℝ) + 1))
    (fun _ => le_rfl) (fun _ => by positivity) ht (by simpa using ht) 0 le_rfl 2 (by norm_num)
  simpa using h

end MathlibExtTest.Analysis.Convex.RescaledSegments
