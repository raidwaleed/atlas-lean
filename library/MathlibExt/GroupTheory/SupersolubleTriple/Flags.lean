/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SupersolubleTriple.CommonAction
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Splitting invariant lines in coprime characteristic

Average over the acting subgroup, not over the ambient group. If each nonzero
invariant subspace contains an eigenline, the complement of the span of those
lines must be zero.
-/

@[expose] public section

namespace SupersolubleTriple

open Submodule

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]

/-- Stability of a linear subspace under all elements of a specified subgroup. -/
def Stable (ρ : G →* V ≃ₗ[k] V) (H : Subgroup G) (U : Submodule k V) : Prop :=
  ∀ g ∈ H, ∀ x ∈ U, ρ g x ∈ U

variable {ρ : G →* V ≃ₗ[k] V} {H : Subgroup G} {U : Submodule k V}

/-- An invariant subspace for a finite subgroup whose order is nonzero in the field
admits a linear projection commuting with every element of that subgroup. -/
theorem Stable.projection [Finite H] (h : Stable ρ H U) (hcard : (Nat.card H : k) ≠ 0) :
    ∃ P : V →ₗ[k] V, LinearMap.IsProj U P ∧ ∀ g ∈ H, ∀ x, P (ρ g x) = ρ g (P x) := by
  classical
  let _ := Fintype.ofFinite H
  obtain ⟨W, hw⟩ := U.exists_isCompl
  let π := U.projection W hw
  let T (a : H) := (ρ (a : G)⁻¹).toLinearMap.comp (π.comp (ρ a).toLinearMap)
  let P := (Nat.card H : k)⁻¹ • ∑ a : H, T a
  have applyP (x : V) : P x = (Nat.card H : k)⁻¹ • ∑ a : H, ρ (a : G)⁻¹ (π (ρ a x)) := by
    simp only [P, T, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [applyP]
    exact U.smul_mem _ (U.sum_mem fun a _ =>
      h _ (H.inv_mem a.property) _ (projection_apply_mem hw _))
  · intro x hx
    have he (a : H) : ρ (a : G)⁻¹ (π (ρ a x)) = x := by
      rw [show π (ρ a x) = ρ a x from projection_apply_of_mem_left hw (h _ a.property x hx),
        ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [applyP]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro g hg x
    rw [applyP, applyP, map_smul, map_sum]
    congr 1
    refine Fintype.sum_bijective (· * (⟨g, hg⟩ : H)) (Group.mulRight_bijective _) _ _ ?_
    intro a
    simp only [Subgroup.coe_mul, mul_inv_rev, map_mul, mul_apply_eq_comp]
    rw [← mul_apply_eq_comp (ρ g), ← map_mul, mul_inv_cancel, map_one]
    rfl

/-- The span of a set is stable if each group element in the subgroup sends every
generator into the span. This is `Submodule.map_span_le` for the action maps. -/
theorem stable_span {s : Set V}
    (h : ∀ g ∈ H, ∀ x ∈ s, ρ g x ∈ span k s) : Stable ρ H (span k s) := by
  intro g hg x hx
  exact (map_span_le (ρ g).toLinearMap s (span k s)).mpr (h g hg) ⟨x, hx, rfl⟩

/-- If a finite subgroup of order nonzero in the field has a nonzero common eigenvector,
then it has a split eigenline. -/
theorem split_of_eigenvector [Finite H] (hcard : (Nat.card H : k) ≠ 0)
    {w : V} (hw : w ∈ eigenvectors ρ H) (hne : w ≠ 0) : HasSplitLine ρ H := by
  have h : Stable ρ H (k ∙ w) := by
    apply stable_span
    rintro g hg _ (rfl : _ = w)
    obtain ⟨c, hc⟩ := hw g hg
    exact mem_span_singleton.mpr ⟨c, hc.symm⟩
  obtain ⟨P, hp, he⟩ := h.projection hcard
  exact ⟨w, hw, hne, P, hp.map_id w (mem_span_singleton_self _), hp.map_mem, he⟩

/-- Suppose a finite subgroup of order nonzero in the field preserves `U`, and every
nonzero invariant subspace of `U` contains a nonzero common eigenvector. Then `U`
is contained in the span of the subgroup's common eigenvectors. -/
theorem Stable.le_span_eigenvectors [Finite H] (h : Stable ρ H U)
    (hcard : (Nat.card H : k) ≠ 0)
    (hex : ∀ W : Submodule k V, W ≤ U → Stable ρ H W → W ≠ ⊥ →
      ∃ w ∈ W, w ≠ 0 ∧ w ∈ eigenvectors ρ H) : U ≤ span k (eigenvectors ρ H) := by
  let E := span k (eigenvectors ρ H ∩ (U : Set V))
  have hEU : E ≤ U := span_le.mpr Set.inter_subset_right
  have he : Stable ρ H E := by
    apply stable_span
    intro g hg x hx
    obtain ⟨c, hc⟩ := hx.1 g hg
    rw [hc]
    exact E.smul_mem c (subset_span hx)
  obtain ⟨P, hp, heq⟩ := he.projection hcard
  let W := U ⊓ LinearMap.ker P
  have hW : Stable ρ H W := by
    intro g hg x hx
    refine ⟨h g hg x hx.1, LinearMap.mem_ker.mpr ?_⟩
    rw [heq g hg, LinearMap.mem_ker.mp hx.2, map_zero]
  refine le_trans (b := E) ?_ (span_mono Set.inter_subset_left)
  intro x hx
  by_contra hnot
  have hne : W ≠ ⊥ := by
    intro hbot
    have hmem : x - P x ∈ W := by
      refine ⟨U.sub_mem hx (hEU (hp.map_mem x)), LinearMap.mem_ker.mpr ?_⟩
      rw [map_sub, hp.map_id _ (hp.map_mem x), sub_self]
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hnot (hp.mem_iff_map_id.mpr hmem.symm)
  obtain ⟨w, hw, hw0, hwE⟩ := hex W inf_le_left hW hne
  have hw' : w ∈ E := subset_span (show w ∈ eigenvectors ρ H ∩ (U : Set V) from ⟨hwE, hw.1⟩)
  exact hw0 ((hp.map_id w hw').symm.trans (LinearMap.mem_ker.mp hw.2))

end SupersolubleTriple
