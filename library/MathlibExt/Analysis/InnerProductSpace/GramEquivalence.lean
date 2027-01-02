/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import MathlibExt.LinearAlgebra.Matrix.GramIsometry

/-!
# Families with equal Gram matrices are unitarily equivalent

If two finite families `v w : Fin n → V` in the same complex inner product space have the same
Gram matrix (`⟪v i, v j⟫ = ⟪w i, w j⟫`), then some linear isometry equivalence of `V` maps each
`v i` to `w i`. No finite dimension or completeness of `V` is assumed; the finite-dimensional
statement is the special case `[FiniteDimensional ℂ V]`.

The map `∑ cᵢ vᵢ ↦ ∑ cᵢ wᵢ` is a well-defined isometry from the span of the `v i` onto the span of
the `w i`. Inside the finite-dimensional span `M` of all the `v i` and `w i` it extends to a linear
isometry equivalence of `M` by `LinearIsometry.extend`, and the identity on `Mᗮ` extends that to
all of `V`.

## Main results

* `LinearIsometryEquiv.exists_apply_eq_of_inner_eq`
-/

@[expose] public section

open scoped InnerProductSpace
open Submodule LinearMap

namespace LinearIsometryEquiv

/-- Two finite families `v`, `w` in the same complex inner product space, with
`⟪v i, v j⟫ = ⟪w i, w j⟫` for all `i`, `j`, are related by a linear isometry equivalence `U`
with `U (v i) = w i`. The space need not be finite-dimensional or complete; the
finite-dimensional statement is the special case `[FiniteDimensional ℂ V]`. -/
theorem exists_apply_eq_of_inner_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (v w : Fin n → V)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ∃ U : V ≃ₗᵢ[ℂ] V, ∀ i, U (v i) = w i := by
  classical
  let M : Submodule ℂ V := span ℂ (Set.range v ∪ Set.range w)
  have : FiniteDimensional ℂ M :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range v).union (Set.finite_range w))
  let v' : Fin n → M := fun i => ⟨v i, subset_span (Or.inl ⟨i, rfl⟩)⟩
  let w' : Fin n → M := fun i => ⟨w i, subset_span (Or.inr ⟨i, rfl⟩)⟩
  -- Inside the finite-dimensional `M`: extend the span isometry by `LinearIsometry.extend`.
  obtain ⟨U₀, hU₀⟩ : ∃ U : M ≃ₗᵢ[ℂ] M, ∀ i, U (v' i) = w' i := by
    obtain ⟨e, he⟩ := (Matrix.gram_eq_iff_exists_linearIsometryEquiv_span v' w').mp
      (Matrix.ext fun i j => h i j)
    let L := (span ℂ (Set.range w')).subtypeₗᵢ.comp e.toLinearIsometry
    refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i ↦ ?_⟩
    let x : span ℂ (Set.range v') := ⟨v' i, subset_span (Set.mem_range_self i)⟩
    exact (L.extend_apply x).trans (he i)
  have hv' : ∀ i, (v' i : V) = v i := fun _ => rfl
  have hw' : ∀ i, (w' i : V) = w i := fun _ => rfl
  clear_value v' w' M
  let P := M.orthogonalProjectionOnto
  have horth : ∀ x : V, x - (P x : V) ∈ Mᗮ := fun x => M.sub_starProjection_mem_orthogonal x
  have hP : ∀ (m : M) (z : V), z ∈ Mᗮ → P ((m : V) + z) = m := by
    intro m z hz
    change M.orthogonalProjectionOnto ((m : V) + z) = m
    rw [_root_.map_add, orthogonalProjectionOnto_mem_subspace_eq_self,
      orthogonalProjectionOnto_apply_of_mem_orthogonal hz, add_zero]
  let Φ : (M ≃ₗᵢ[ℂ] M) → V →ₗ[ℂ] V := fun U =>
    M.subtype ∘ₗ U.toLinearEquiv.toLinearMap ∘ₗ P.toLinearMap +
      (LinearMap.id - M.subtype ∘ₗ P.toLinearMap)
  have hΦ : ∀ U x, Φ U x = (U (P x) : V) + (x - P x) := fun _ _ => rfl
  have hnorm : ∀ U x, ‖Φ U x‖ = ‖x‖ := by
    intro U x
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (U (P x) : V) (x - P x) (inner_right_of_mem_orthogonal (U (P x)).2 (horth x))
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (P x : V) (x - P x) (inner_right_of_mem_orthogonal (P x).2 (horth x))
    rw [add_sub_cancel] at h2
    have h3 : ‖(U (P x) : V)‖ = ‖(P x : V)‖ := U.norm_map (P x)
    rw [hΦ]
    have hsq : ‖(U (P x) : V) + (x - P x)‖ * ‖(U (P x) : V) + (x - P x)‖ = ‖x‖ * ‖x‖ := by
      rw [h1, h2, h3]
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)) |>.1 hsq
  have hinv : ∀ U y, Φ U (Φ U.symm y) = y := by
    intro U y
    have hPy : P (Φ U.symm y) = U.symm (P y) := by rw [hΦ]; exact hP _ _ (horth y)
    rw [hΦ (U) (Φ U.symm y), hPy, U.apply_symm_apply, hΦ]
    abel
  let L : V →ₗᵢ[ℂ] V := { toLinearMap := Φ U₀, norm_map' := hnorm U₀ }
  refine ⟨LinearIsometryEquiv.ofSurjective L (fun y => ⟨Φ U₀.symm y, hinv U₀ y⟩), fun i => ?_⟩
  change Φ U₀ (v i) = w i
  have hPv : P (v i) = v' i := by
    simpa [hv'] using hP (v' i) 0 (Submodule.zero_mem _)
  rw [hΦ, hPv, hU₀, hw', hv', sub_self, add_zero]

end LinearIsometryEquiv
