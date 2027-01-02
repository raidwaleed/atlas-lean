/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.JointResolution

/-!
# Shortening rules from tests that imply relative agreement in the limit
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)

open Set Filter Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal Words

variable {F Γ : Type*} [Group F] [Group Γ] {K : Subgroup F} {H : Set (Subgroup F)}
  {cost : (F →* Γ) → ℕ} {ω : Ultrafilter ℕ} {φ ψ : ℕ → F →* Γ}

-- A test implying relative agreement in the limit gives a shortening rule containing almost
-- every `φ k`, if almost every `φ k` passes it with a `ψ k` of lower cost.
theorem exists_shortRule_of_test (M : (F →* Γ) → (F →* Γ) → Prop)
    (hm : ∀ (ν : Ultrafilter ℕ) (f g : ℕ → F →* Γ), stableKernel ν f = K →
      (∀ᶠ k in ν, M (f k) (g k)) → Relative K H (germHom ν f) (germHom ν g))
    (he : ∀ᶠ k in ω, M (φ k) (ψ k)) (hlt : ∀ᶠ k in ω, cost (ψ k) < cost (φ k)) :
    ∃ R, ShortRule K H cost R ∧ ∀ᶠ k in ω, φ k ∈ R := by
  classical
  let R := {f | ∃ g, M f g ∧ cost g < cost f}
  refine ⟨R, ?_, (he.and hlt).mono fun k hk => ⟨ψ k, hk⟩⟩
  intro ν f hf hr
  have h (k : ℕ) : ∃ g, f k ∈ R → M (f k) g ∧ cost g < cost (f k) := by
    by_cases hk : f k ∈ R
    · obtain ⟨g, hg⟩ := hk
      exact ⟨g, fun _ => hg⟩
    · exact ⟨f k, fun h => (hk h).elim⟩
  choose g hg using h
  exact ⟨g, hm ν f g hf (hr.mono fun k hk => (hg k hk).1), hr.mono fun k hk => (hg k hk).2⟩

end MathlibExt.GroupTheory.Shortening.Internal
