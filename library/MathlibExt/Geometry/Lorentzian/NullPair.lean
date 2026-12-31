/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Null pairs in a Lorentzian tangent space

The orthogonal complement of a null line is positive away from the line itself. Choosing a
second null vector with pairing `-1` splits off a plane and a positive definite complement.
-/

public section

open scoped Manifold ContDiff
open Submodule Module

namespace Lorentzian.LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- Orthogonalizing against the signature witness along k preserves the square of w.
private lemma pos_of_orthogonal_notMem_span (G : LorentzianMetric I M) (x : M)
    {k w : TangentSpace I x} (hk : k ≠ 0 ∧ G.g x k k = 0) (hkw : G.g x k w = 0)
    (hw : w ∉ ℝ ∙ k) : 0 < G.g x w w := by
  obtain ⟨v, -, hpos⟩ := G.exists_timelike_posDef x
  have hvk : G.g x v k ≠ 0 := fun h => (hpos k h hk.1).ne' hk.2
  let c := G.g x v w / G.g x v k
  have hz : w - c • k ≠ 0 := sub_ne_zero.mpr fun h =>
    hw (mem_span_singleton.mpr ⟨c, h.symm⟩)
  have hvz : G.g x v (w - c • k) = 0 := by
    simp only [c, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hvk, sub_self]
  have hwk : G.g x w k = 0 := (G.symm x w k).trans hkw
  simpa only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hwk, hkw, hk.2,
    mul_zero, sub_zero] using hpos _ hvz hz

/-- **A null pair through a null vector.** Let `G` be a Lorentzian metric on a smooth
manifold, `x` a point with tangent space of finite dimension `n`, and `k` a nonzero null
vector at `x`. Then `n ≥ 2` and some vector `ℓ` has square zero and pairs with `k` to `-1`.
For every such `ℓ`, the two vectors span a plane `P` whose orthogonal complement `W`
consists of the vectors orthogonal to both. The tangent space is the direct sum of `P`
and `W`. The metric is positive definite on `W`, which has dimension `n - 2`, and the
orthogonal complement of `k` is the direct sum of the line through `k` and `W`.

The two conditions on `k` are those of `Lorentzian.Spacetime.IsNull`, stated without a
choice of connection or time orientation. -/
theorem null_pair_splitting (G : LorentzianMetric I M) (x : M)
    [FiniteDimensional ℝ (TangentSpace I x)] (n : ℕ) (hdim : finrank ℝ (TangentSpace I x) = n)
    (k : TangentSpace I x) (hk : k ≠ 0 ∧ G.g x k k = 0) :
    2 ≤ n ∧ (∃ ℓ, G.g x ℓ ℓ = 0 ∧ G.g x k ℓ = -1) ∧
    ∀ ℓ, G.g x ℓ ℓ = 0 → G.g x k ℓ = -1 →
      let P := span ℝ ({k, ℓ} : Set (TangentSpace I x))
      let W := (G.g x).toBilinForm.orthogonal P
      (∀ w, w ∈ W ↔ G.g x k w = 0 ∧ G.g x ℓ w = 0) ∧
      finrank ℝ P = 2 ∧ IsCompl P W ∧ finrank ℝ W = n - 2 ∧
      (∀ w ∈ W, w ≠ 0 → 0 < G.g x w w) ∧
      (G.g x).toBilinForm.orthogonal (ℝ ∙ k) = (ℝ ∙ k) ⊔ W ∧ Disjoint (ℝ ∙ k) W := by
  have hex : ∃ ℓ, G.g x ℓ ℓ = 0 ∧ G.g x k ℓ = -1 := by
    obtain ⟨y, hy⟩ := not_forall.mp (mt (G.nondegenerate x k) hk.1)
    let u := (-1 / G.g x k y) • y
    have hku : G.g x k u = -1 := by
      simp only [u, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]
    have huk := (G.symm x u k).trans hku
    refine ⟨u + (G.g x u u / 2) • k, ?_, ?_⟩
    · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hku, huk, hk.2]
      ring
    · simp [hku, hk.2]
  have hplane (ℓ : TangentSpace I x) (hkl : G.g x k ℓ = -1) :
      finrank ℝ (span ℝ ({k, ℓ} : Set (TangentSpace I x))) = 2 := by
    have hi : LinearIndependent ℝ ![k, ℓ] := by
      apply (LinearIndependent.pair_iff' hk.1).mpr
      intro a ha
      rw [← ha, map_smul, hk.2, smul_zero] at hkl
      exact one_ne_zero (neg_eq_zero.mp hkl.symm)
    have hd := finrank_span_eq_card hi
    rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at hd
  refine ⟨?_, hex, ?_⟩
  · obtain ⟨ℓ, -, hkl⟩ := hex
    rw [← hdim, ← hplane ℓ hkl]
    exact Submodule.finrank_le _
  intro ℓ hℓ hkl P W
  have hℓk := (G.symm x ℓ k).trans hkl
  have hW (w) : w ∈ W ↔ G.g x k w = 0 ∧ G.g x ℓ w = 0 := by
    simp [W, P, LinearMap.BilinForm.orthogonal]
  have hd : Disjoint P W := by
    apply Submodule.disjoint_def.mpr
    intro w hp hw
    obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hp
    obtain ⟨hb, ha⟩ := (hW _).mp hw
    simp [map_add, map_smul, hk.2, hℓ, hkl, hℓk] at ha hb
    simp [ha, hb]
  have hsymm : (G.g x).toBilinForm.IsSymm := ⟨G.symm x⟩
  have hc : IsCompl P W := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
    hsymm.isRefl).mpr hd
  have hkW : Disjoint (ℝ ∙ k) W :=
    hd.mono_left ((span_singleton_le_iff_mem k P).mpr (subset_span (by simp)))
  refine ⟨hW, hplane ℓ hkl, hc, ?_, ?_, ?_, hkW⟩
  · have h := Submodule.finrank_add_eq_of_isCompl hc
    rw [hdim, show finrank ℝ P = 2 from hplane ℓ hkl] at h
    omega
  · intro w hw hne
    apply pos_of_orthogonal_notMem_span G x hk ((hW w).mp hw).1
    exact fun h => hne (Submodule.disjoint_def.mp hkW w h hw)
  · rw [LinearMap.BilinForm.orthogonal, orthogonalBilin_span_singleton]
    apply le_antisymm
    · intro y hy
      change G.g x k y = 0 at hy
      refine mem_sup.mpr ⟨-(G.g x ℓ y • k), neg_mem (smul_mem _ _ (mem_span_singleton_self k)),
        G.g x ℓ y • k + y, (hW _).mpr ?_, neg_add_cancel_left _ _⟩
      simp [hy, hk.2, hℓk]
    · exact sup_le ((span_singleton_le_iff_mem k _).mpr hk.2) fun w hw => ((hW w).mp hw).1

end Lorentzian.LorentzianMetric
