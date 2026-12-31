/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # A right inverse from a lower bound on the adjoint -/

open scoped InnerProductSpace

namespace MathlibExt

/-- **A right inverse of controlled norm.** Let `S : X → V` be linear between finite-dimensional
real inner product spaces. If `c > 0` and `‖S* u‖ ≥ c ‖u‖` for every `u` in `V`, then `S S*` is
invertible. Writing `B` for its inverse, the linear map `R = S* B` satisfies `S (R u) = u` and
`‖R u‖ ≤ ‖u‖ / c` for all `u` in `V`. -/
public theorem right_inverse_of_adjoint_lower :
  (∀ {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : X →ₗ[ℝ] V) (c : ℝ), 0 < c → (∀ u, c*‖u‖ ≤ ‖S.adjoint u‖) →
    let A := S.comp S.adjoint
    ∃ B : V →ₗ[ℝ] V, A.comp B = LinearMap.id ∧ B.comp A = LinearMap.id ∧
      let R := S.adjoint.comp B
      ∀ u, S (R u) = u ∧ ‖R u‖ ≤ ‖u‖/c) := by
  intro X V _ _ _ _ _ _ S c hc h A
  have hi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, show A = S.comp S.adjoint from rfl,
      S.ker_self_comp_adjoint, Submodule.eq_bot_iff]
    intro w hw
    apply norm_le_zero_iff.mp
    exact nonpos_of_mul_nonpos_right (by simpa [LinearMap.mem_ker.mp hw] using h w) hc
  let e := LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨e.symm.toLinearMap, LinearMap.ext (fun u ↦ e.apply_symm_apply u),
    LinearMap.ext (fun u ↦ e.symm_apply_apply u), ?_⟩
  intro R u
  have hu : S (R u) = u := e.apply_symm_apply u
  refine ⟨hu, ?_⟩
  by_cases hz : R u = 0
  · rw [hz, norm_zero]
    exact div_nonneg (norm_nonneg u) hc.le
  have hw : ‖e.symm u‖ ≤ ‖R u‖ / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact h (e.symm u)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  calc
    ‖R u‖ * ‖R u‖ = ⟪R u, R u⟫_ℝ := (real_inner_self_eq_norm_mul_norm _).symm
    _ = ⟪e.symm u, u⟫_ℝ := by
      change ⟪S.adjoint (e.symm u), R u⟫_ℝ = _
      rw [S.adjoint_inner_left, hu]
    _ ≤ ‖e.symm u‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ ‖R u‖ / c * ‖u‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg u)
    _ = ‖u‖ / c * ‖R u‖ := by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]

end MathlibExt
