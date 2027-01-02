/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Lorentzian.NullPair

open scoped Manifold ContDiff
open Lorentzian Submodule Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- The metric-only theorem applies directly to the bundled spacetime notion of nullity.
example [FiniteDimensional ℝ E] (S : Spacetime I M) (x : M) (k : TangentSpace I x)
    (hk : S.IsNull x k) : ∃ ℓ, S.IsNull x ℓ ∧ S.g x k ℓ = -1 := by
  obtain ⟨ℓ, hℓ, hkl⟩ := (S.toLorentzianMetric.null_pair_splitting x _ rfl k hk).2.1
  refine ⟨ℓ, ⟨?_, hℓ⟩, hkl⟩
  rintro rfl
  simp at hkl

-- In dimension two, a null line is its own orthogonal complement.
example (G : LorentzianMetric I M) (x : M) [FiniteDimensional ℝ (TangentSpace I x)]
    (hdim : finrank ℝ (TangentSpace I x) = 2) (k : TangentSpace I x)
    (hk : k ≠ 0 ∧ G.g x k k = 0) : (G.g x).toBilinForm.orthogonal (ℝ ∙ k) = ℝ ∙ k := by
  obtain ⟨-, ⟨ℓ, hℓ, hkl⟩, h⟩ := G.null_pair_splitting x 2 hdim k hk
  obtain ⟨-, -, -, hw, -, heq, -⟩ := h ℓ hℓ hkl
  rw [heq, Submodule.finrank_eq_zero.mp hw, sup_bot_eq]

-- The chosen partner need not be the one supplied by the existence proof.
example (G : LorentzianMetric I M) (x : M) [FiniteDimensional ℝ (TangentSpace I x)]
    (k : TangentSpace I x) (hk : k ≠ 0 ∧ G.g x k k = 0) (ℓ : TangentSpace I x)
    (hℓ : G.g x ℓ ℓ = 0) (hkl : G.g x k ℓ = -1) (w : TangentSpace I x)
    (hkw : G.g x k w = 0) (hℓw : G.g x ℓ w = 0) (hw : w ≠ 0) : 0 < G.g x w w := by
  obtain ⟨hW, -, -, -, hp, -⟩ := (G.null_pair_splitting x _ rfl k hk).2.2 ℓ hℓ hkl
  exact hp w ((hW w).mpr ⟨hkw, hℓw⟩) hw
