/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import MathlibExt.GroupTheory.HyperbolicGroup.Conjugators
public import MathlibExt.GroupTheory.HyperbolicGroup.Internal.Segments
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.StableKernel
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.StableLimitAction
public import MathlibExt.Topology.MetricSpace.Internal.HyperbolicEquations.RealTreeStability

/-!
# Divergence of the minimum displacement
-/

@[expose] public section

open Group.Generators (exists_minDisp)
open Group.Generators (minDisp)

open Filter Set Metric Topology

namespace MathlibExt.GroupTheory.BestvinaPaulin.Internal

open StableKernel.Internal

variable {G Γ : Type*} [Group G] [Group Γ] {ι κ : Type*}
  {ω : Ultrafilter ℕ} {P : Group.Generators Γ ι} {s : κ → G} {φ : ℕ → G →* Γ}

-- If all conjugates eventually move some marked generator beyond any fixed word length bound
-- along the ultrafilter, the minimum displacement of the finite family diverges.
theorem tendsto_minDisp [Finite κ]
    (hdiv : ∀ R : ℕ, ∀ᶠ k in ω, ∀ c : Γ, ∃ i, R < P.wordLength (c * φ k (s i) * c⁻¹)) :
    Tendsto (fun k => (minDisp P s (φ k) : ℝ)) ω atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun R => ?_)
  filter_upwards [hdiv R] with k hk
  obtain ⟨c, hc⟩ := exists_minDisp P s (φ k)
  obtain ⟨i, hi⟩ := hk c⁻¹
  rw [inv_inv] at hi
  exact (hi.trans_le (hc i)).le

end MathlibExt.GroupTheory.BestvinaPaulin.Internal
