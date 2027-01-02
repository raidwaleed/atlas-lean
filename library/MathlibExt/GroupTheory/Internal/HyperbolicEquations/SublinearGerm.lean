/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LimitCentralizer
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LimitGerm

/-!
# The subgroup of sublinear elements of an ultrapower
-/

@[expose] public section

open Filter Set Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal

variable {G Γ : Type*} [Group G] [Group Γ] {J ι κ : Type*} {δ : ℝ}
  {ω : Ultrafilter ℕ} {P : Group.Generators Γ ι} {μ : ℕ → ℝ}

-- The subgroup of the ultrapower represented by sequences with word length divided by the
-- scale `μ` tending to zero.
def sublinear (P : Group.Generators Γ ι) (ω : Ultrafilter ℕ) (μ : ℕ → ℝ) :
    Subgroup (Germ (ω : Filter ℕ) Γ) where
  carrier := {g | ∃ x : ℕ → Γ, Germ.ofFun x = g ∧
    Tendsto (fun k => (P.wordLength (x k) : ℝ) / μ k) ω (𝓝 0)}
  one_mem' := ⟨1, rfl, by simp⟩
  inv_mem' := by
    rintro _ ⟨x, rfl, hx⟩
    exact ⟨x⁻¹, rfl, by simpa using hx⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    refine ⟨x * y, rfl, ?_⟩
    have ha := hx.abs.add hy.abs
    rw [abs_zero, add_zero] at ha
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun k => abs_nonneg _)
    intro k
    simp only [Pi.mul_apply, abs_div, Nat.abs_cast, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast P.wordLength_mul_le (x k) (y k))
      (abs_nonneg _)

-- Membership of a represented germ in the sublinear subgroup is equivalent to sublinear word
-- length of the specified representative.
theorem ofFun_mem_sublinear {x : ℕ → Γ} : Germ.ofFun x ∈ sublinear P ω μ ↔
    Tendsto (fun k => (P.wordLength (x k) : ℝ) / μ k) ω (𝓝 0) := by
  refine ⟨?_, fun h => ⟨x, rfl, h⟩⟩
  rintro ⟨y, he, hy⟩
  refine hy.congr' ?_
  filter_upwards [Germ.coe_eq.mp he] with k hk
  rw [hk]

end MathlibExt.GroupTheory.Shortening.Internal
