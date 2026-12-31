/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The Lyapunov equation with a positive definite coefficient

`MathlibExt.lyapunov_positive_unique` gives uniqueness among all endomorphisms, self-adjointness
of the solution, and its entries in any orthonormal eigenbasis of the coefficient.
-/

open scoped InnerProductSpace

namespace MathlibExt

/-- **The equation $RY+YR=2X$.** On a finite-dimensional complex inner product space, let $R$
be positive definite and self-adjoint, and let $X$ be self-adjoint. Exactly one linear operator
$Y$ solves this equation, and it is self-adjoint. For every orthonormal basis with $Re_j=r_j e_j$
and real $r_j$, all $r_j$ are positive and
$$
\langle e_j,Ye_k\rangle=\frac{2\langle e_j,Xe_k\rangle}{r_j+r_k}.
$$
The inner product is linear in the second variable. -/
public theorem lyapunov_positive_unique {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (R X : Module.End ℂ E)
    (hR : R.IsSymmetric) (hp : ∀ v : E, v ≠ 0 → 0 < (⟪v, R v⟫_ℂ).re) (hX : X.IsSymmetric) :
    let eqn := fun Y : Module.End ℂ E ↦ R * Y + Y * R = 2 * X
    (∃! Y, eqn Y) ∧ ∀ Y, eqn Y → Y.IsSymmetric ∧
      ∀ (n : ℕ) (e : OrthonormalBasis (Fin n) ℂ E) (r : Fin n → ℝ),
        (∀ j, R (e j) = (r j : ℂ) • e j) →
        (∀ j, 0 < r j) ∧ ∀ j k, ⟪e j, Y (e k)⟫_ℂ = 2 * ⟪e j, X (e k)⟫_ℂ / ((r j : ℂ) + r k) := by
  intro eqn
  let L := LinearMap.mulLeft ℂ R + LinearMap.mulRight ℂ R
  have pos {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (r : Fin n → ℝ)
      (he : ∀ j, R (e j) = (r j : ℂ) • e j) (j : Fin n) : 0 < r j := by
    have h := hp (e j) (e.orthonormal.ne_zero j)
    rw [he j, inner_smul_right, e.inner_eq_ite, ite_eq_left rfl, mul_one, Complex.ofReal_re] at h
    exact h
  have entry {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (r : Fin n → ℝ)
      (he : ∀ j, R (e j) = (r j : ℂ) • e j) (Y : Module.End ℂ E) (j k : Fin n) :
      ⟪e j, Y (e k)⟫_ℂ = ⟪e j, L Y (e k)⟫_ℂ / ((r j : ℂ) + r k) := by
    have hne : (r j : ℂ) + r k ≠ 0 := by
      rw [← Complex.ofReal_add, Complex.ofReal_ne_zero]
      exact (add_pos (pos e r he j) (pos e r he k)).ne'
    rw [eq_div_iff hne, mul_comm, add_mul]
    change _ = ⟪e j, R (Y (e k)) + Y (R (e k))⟫_ℂ
    rw [inner_add_right, ← hR (e j), he j, he k, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
  -- In one eigenbasis, every entry of a solution of the homogeneous equation vanishes.
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun Y hY ↦ ?_
    let e := hR.eigenvectorBasis rfl
    apply (LinearMap.toMatrixOrthonormal e).injective
    change LinearMap.toMatrixOrthonormal e Y = LinearMap.toMatrixOrthonormal e 0
    rw [map_zero]
    ext j k
    rw [LinearMap.toMatrixOrthonormal_apply_apply, Matrix.zero_apply,
      entry e (hR.eigenvalues rfl) (hR.apply_eigenvectorBasis rfl), hY, LinearMap.zero_apply,
      inner_zero_right, zero_div]
  have unique : ∃! Y, eqn Y := by
    obtain ⟨Y, hY⟩ := LinearMap.surjective_of_injective hinj (2 * X)
    exact ⟨Y, hY, fun Z hZ ↦ hinj (Eq.trans hZ hY.symm)⟩
  refine ⟨unique, fun Y hY ↦ ⟨?_, fun n e r he ↦ ⟨pos e r he, ?_⟩⟩⟩
  · apply (LinearMap.isSymmetric_iff_isSelfAdjoint Y).mpr
    change star Y = Y
    refine unique.unique ?_ hY
    have hsR := ((LinearMap.isSymmetric_iff_isSelfAdjoint R).mp hR).star_eq
    have hsX := ((LinearMap.isSymmetric_iff_isSelfAdjoint X).mp hX).star_eq
    unfold eqn at hY ⊢
    rw [two_mul] at hY ⊢
    simpa only [star_add, star_mul, hsR, hsX, add_comm (star Y * R)] using congrArg star hY
  · intro j k
    change L Y = 2 * X at hY
    rw [entry e r he Y j k, hY, two_mul, LinearMap.add_apply, inner_add_right, two_mul]

end MathlibExt
