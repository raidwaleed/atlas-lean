/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Manifold.Diffeomorph.PlaneIsotopy
import MathlibExt.Geometry.Manifold.Diffeomorph.SphereIsotopy
import Mathlib.Topology.Homotopy.Basic

/-! # Tests for isotopies of diffeomorphisms of the plane and of the two-sphere -/

open scoped ContDiff Manifold
open Metric (sphere)

private abbrev E := EuclideanSpace ℝ (Fin 2)

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

private abbrev S : Type := sphere (0 : E₃) 1

-- The maps of a compactly supported family of diffeomorphisms of the plane are isotopic to the
-- identity through diffeomorphisms with a common compact support; each isotopy and its inverse are
-- smooth.
example {f f' : ℝ × E → E} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    (h : ∀ p x, f (p, f' (p, x)) = x) (h' : ∀ p x, f' (p, f (p, x)) = x)
    (hc : ∃ K : Set (ℝ × E), IsCompact K ∧ ∀ z ∉ K, f z = z.2) :
    ∃ K : Set E, IsCompact K ∧ ∀ p, ∃ Φ Φ' : ℝ × E → E, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ' ∧
      (∀ t x, Φ (t, Φ' (t, x)) = x) ∧ (∀ t x, Φ' (t, Φ (t, x)) = x) ∧ (∀ x, Φ (0, x) = x) ∧
      (∀ x, Φ (1, x) = f (p, x)) ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = x := by
  obtain ⟨H, H', hH, hH', h1, h2, h3, h4, K, hK, hHK⟩ :=
    Diffeomorph.exists_family_isotopy_of_finrank_eq_two finrank_euclideanSpace_fin hf hf' h h' hc
  exact ⟨Prod.snd '' K, hK.image continuous_snd, fun p ↦ ⟨fun z ↦ H (z.1, p, z.2),
    fun z ↦ H' (z.1, p, z.2), hH.comp (by fun_prop), hH'.comp (by fun_prop), fun t ↦ h1 t p,
    fun t ↦ h2 t p, h3 p, h4 p, fun t x hx ↦ hHK t (p, x) fun hz ↦ hx ⟨_, hz, rfl⟩⟩⟩

-- A compactly supported diffeomorphism of the plane is homotopic to the identity.
example (φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (hφ : ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, φ x = x) :
    (ContinuousMap.id E).Homotopic ⟨φ, φ.continuous⟩ := by
  obtain ⟨Φ, hΦ, -, h0, h1, -⟩ :=
    Diffeomorph.exists_isotopy_refl_of_finrank_eq_two finrank_euclideanSpace_fin φ hφ
  exact ⟨⟨⟨fun z ↦ Φ z.1 z.2, hΦ.continuous.comp ((continuous_subtype_val.comp
    continuous_fst).prodMk continuous_snd)⟩, fun x ↦ by simp [h0], fun x ↦ by simp [h1]⟩⟩

-- For a compactly supported family of diffeomorphisms of the two-sphere, the linear isometries fix
-- the sphere for all parameters outside a compact set, too.
example {F F' : ℝ × S → S} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F)
    (hF' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F') (h : ∀ p x, F (p, F' (p, x)) = x)
    (h' : ∀ p x, F' (p, F (p, x)) = x)
    (hc : ∃ K : Set ℝ, IsCompact K ∧ ∀ p ∉ K, ∀ x, F (p, x) = x) :
    ∃ A : ℝ → E₃ ≃ₗᵢ[ℝ] E₃, (∃ K : Set ℝ, IsCompact K ∧ ∀ p ∉ K, ∀ x : S, A p x = x) ∧
      ∀ p, ∃ Φ : ℝ × S → S, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ Φ ∧
        (∀ t, Function.Bijective fun x ↦ Φ (t, x)) ∧ (∀ x, (Φ (0, x) : E₃) = A p x) ∧
        ∀ x, Φ (1, x) = F (p, x) := by
  obtain ⟨A, H, H', -, hH, -, h1, h2, h3, h4, K, hK, hHK⟩ :=
    Diffeomorph.exists_family_isotopy_linearIsometryEquiv_sphere_two hF hF' h h' hc
  exact ⟨A, ⟨K, hK, fun p hp x ↦ by rw [← h3, hHK 0 p hp]⟩, fun p ↦ ⟨fun z ↦ H (z.1, p, z.2),
    hH.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)),
    fun t ↦ Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ H' (t, p, x), h2 t p, h1 t p⟩,
    h3 p, h4 p⟩⟩

private lemma contMDiff_antipode : ContMDiff (𝓡 2) (𝓡 2) ∞ fun x : S ↦ -x :=
  have : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  contMDiff_neg_sphere

-- The antipodal map of the two-sphere is smoothly isotopic to a linear isometry.
example : ∃ (A : E₃ ≃ₗᵢ[ℝ] E₃) (Φ : ℝ → S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × S ↦ Φ z.1 z.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × S ↦ (Φ z.1).symm z.2) ∧
    (∀ x, (Φ 0 x : E₃) = A x) ∧ ∀ x, Φ 1 x = -x := by
  obtain ⟨A, Φ, h, h', h0, h1⟩ := Diffeomorph.exists_isotopy_linearIsometryEquiv_sphere_two
    ⟨Equiv.neg S, contMDiff_antipode, contMDiff_antipode⟩
  exact ⟨A, Φ, h, h', h0, fun x ↦ by rw [h1]; rfl⟩

-- Every diffeomorphism of the two-sphere is homotopic to the restriction of a linear isometry.
example (φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) :
    ∃ (A : E₃ ≃ₗᵢ[ℝ] E₃) (g : C(S, S)),
      (∀ x, (g x : E₃) = A x) ∧ g.Homotopic ⟨φ, φ.continuous⟩ := by
  obtain ⟨A, Φ, hΦ, -, h0, h1⟩ := Diffeomorph.exists_isotopy_linearIsometryEquiv_sphere_two φ
  exact ⟨A, ⟨Φ 0, (Φ 0).continuous⟩, h0, ⟨⟨⟨fun z ↦ Φ z.1 z.2, hΦ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩, fun x ↦ by simp,
    fun x ↦ by simp [h1]⟩⟩⟩
