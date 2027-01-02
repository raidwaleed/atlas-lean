/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.UniformVanishing

/-!
# Tests for the Mumford–Kleiman criterion

A finite family admits the required bounds by summing the dimensions, independently at each
exponent. For an arbitrary class, uniform vanishing for every coherent sheaf is equivalent to
the first-cohomology bounds alone.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}} {l : Type u} [Field l] (q : X ⟶ Spec (.of l)) [IsProper q]
  {B : X.Modules} (hB : IsLineBundle B) {r : ℕ} {s : Fin r → Γ(B, ⊤)} {V : Fin r → X.Opens}
  (hs : ∀ j, IsNonvanishingLocus (s j) (V j)) (hV : ∀ j, IsAffineOpen (V j))
  (hcov : ∀ x : X, ∃ j, x ∈ V j)

include hB hs hV hcov

-- The same threshold works for every member, every point and every positive degree.
example {ι : Type u} [Fintype ι] (L : ι → X.Modules) (hL : ∀ i, IsLineBundle (L i))
    {F : X.Modules} (hF : IsCoh F) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ i, (∀ x, GeneratedAt (twists B (L i ⊗ F) t) x) ∧
      ∀ k : ℕ, 0 < k → Subsingleton (H q (twists B (L i ⊗ F) t) k) := by
  have line : ∀ N ∈ Set.range L, IsLineBundle N := by
    rintro _ ⟨i, rfl⟩
    exact hL i
  have bound (G : X.Modules) (_ : IsCoh G) : ∃ t₁ : ℕ, ∀ t, t₁ ≤ t → ∃ b : ℕ, ∀ N ∈ Set.range L,
      Module.finrank l (H q (twists B (N ⊗ G) t) 1) ≤ b := by
    refine ⟨0, fun t _ ↦ ⟨∑ i, Module.finrank l (H q (twists B (L i ⊗ G) t) 1), ?_⟩⟩
    rintro _ ⟨i, rfl⟩
    exact Finset.single_le_sum (f := fun j ↦ Module.finrank l (H q (twists B (L j ⊗ G) t) 1))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨t₀, ht₀⟩ := UniformVanishing.of_bounded_forall hB hs hV line hcov bound hF
  exact ⟨t₀, fun t ht i ↦ ht₀ t ht (L i) (Set.mem_range_self i)⟩

-- Conversely, the bound can be chosen to be zero once there is uniform vanishing.
example (𝒩 : X.Modules → Prop) (h𝒩 : ∀ N, 𝒩 N → IsLineBundle N) :
    (∀ G : X.Modules, IsCoh G → UniformVanishing q B 𝒩 G) ↔
      ∀ G : X.Modules, IsCoh G → ∃ t₁ : ℕ, ∀ t, t₁ ≤ t → ∃ b : ℕ, ∀ N, 𝒩 N →
        Module.finrank l (H q (twists B (N ⊗ G) t) 1) ≤ b := by
  constructor
  · intro van G hG
    obtain ⟨t₀, ht₀⟩ := van G hG
    refine ⟨t₀, fun t ht ↦ ⟨0, fun N hN ↦ ?_⟩⟩
    have := ht₀ t ht N hN 1 one_pos
    exact (Module.finrank_zero_of_subsingleton (R := l)).le
  · intro bound G hG
    obtain ⟨t₀, ht₀⟩ := UniformVanishing.of_bounded_forall hB hs hV h𝒩 hcov bound hG
    exact ⟨t₀, fun t ht N hN ↦ (ht₀ t ht N hN).2⟩

end MathlibExt.AlgebraicGeometry.ModulesCohomology
