/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Linearization under a differentiable change of coordinates

At corresponding fixed points the two linearizations are conjugate by the derivative of the
coordinate change. For a periodic point the same conclusion holds for the derivative of its
return map, preserving the characteristic polynomial as well as the Jacobian determinant.
-/

public section

open Function

namespace FixedPointConjugacy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Inverse derivatives of a differentiable change of coordinates.**
Let $e:E\to F$ be a bijection between real normed spaces. If $e$ is differentiable at $p$ and
$e^{-1}$ is differentiable at $e(p)$, the derivative of $e$ at $p$ is a continuous linear
isomorphism whose inverse is the derivative of $e^{-1}$ at $e(p)$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.3, Exercise 8.3.7(a), p. 45, for a Euclidean self-bijection differentiable in both directions
everywhere. The chain-rule argument follows the exercise's hint to compose the map with its
inverse. The exercise assumes differentiability everywhere. The hinted argument uses the chain rule
(Theorem 8.3.7, p. 38), which needs only differentiability of the map at $p$ and of its inverse at
$e(p)$. The formulation between real normed spaces is derived here. -/
theorem exists_inverse_differentials (e : E ≃ F) {p : E} (he : DifferentiableAt ℝ e p)
    (hi : DifferentiableAt ℝ e.symm (e p)) : ∃ A : E ≃L[ℝ] F,
      (A : E →L[ℝ] F) = fderiv ℝ e p ∧ (A.symm : F →L[ℝ] E) = fderiv ℝ e.symm (e p) := by
  have h₁ := hi.hasFDerivAt.comp p he.hasFDerivAt
  have h₂ := (show DifferentiableAt ℝ e (e.symm (e p)) by simpa using he).hasFDerivAt.comp
    (e p) hi.hasFDerivAt
  rw [show e.symm ∘ e = id from funext e.symm_apply_apply] at h₁
  rw [show e ∘ e.symm = id from funext e.apply_symm_apply, e.symm_apply_apply] at h₂
  let A := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ e p) (fderiv ℝ e.symm (e p))
    (fun v => congrArg (fun L : E →L[ℝ] E => L v) (h₁.unique (hasFDerivAt_id p)))
    (fun w => congrArg (fun L : F →L[ℝ] F => L w) (h₂.unique (hasFDerivAt_id (e p))))
  exact ⟨A, rfl, rfl⟩

/-- **Derivatives of conjugate return maps at corresponding periodic points.**
Let $e:E\to F$ be a bijection of real normed spaces intertwining self-maps $u,v$, so that
$e\circ u=v\circ e$. Suppose $u^k(p)=p$, $e$ is differentiable at $p$, $e^{-1}$ is
differentiable at $e(p)$, and the return map $v^k$ is differentiable at $e(p)$. Then $u^k$ is
differentiable at $p$, and $D(v^k)(e(p))=A D(u^k)(p) A^{-1}$, where $A=De(p)$.
Here powers denote iteration; $k$ need not be a least period.

Source: The fixed-point Jacobian problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise 8.3.7(b), p. 45. The
linear similarity identity and its return-map version for real normed spaces are derived here. -/
theorem return_derivative_similarity (e : E ≃ F) {u : E → E} {v : F → F} (hc : Semiconj e u v)
    {k : ℕ} {p : E} (hp : u^[k] p = p) (he : DifferentiableAt ℝ e p)
    (hi : DifferentiableAt ℝ e.symm (e p)) (hv : DifferentiableAt ℝ v^[k] (e p)) :
    DifferentiableAt ℝ u^[k] p ∧ ∃ A : E ≃L[ℝ] F, (A : E →L[ℝ] F) = fderiv ℝ e p ∧
      A.toLinearEquiv.conj (fderiv ℝ u^[k] p).toLinearMap = (fderiv ℝ v^[k] (e p)).toLinearMap := by
  obtain ⟨A, ha, hb⟩ := exists_inverse_differentials e he hi
  have hcomm := hc.iterate_right k
  have hfix : v^[k] (e p) = e p := (hcomm p).symm.trans (congrArg e hp)
  have hfun : e.symm ∘ (v^[k] ∘ e) = u^[k] := by
    funext x; change e.symm (v^[k] (e x)) = _; rw [← hcomm x, e.symm_apply_apply]
  have houter : HasFDerivAt e.symm (A.symm : F →L[ℝ] E) ((v^[k] ∘ e) p) := by
    simpa only [comp_apply, hfix, hb] using hi.hasFDerivAt
  have hinner : HasFDerivAt e (A : E →L[ℝ] F) p := ha ▸ he.hasFDerivAt
  have h := houter.comp p (hv.hasFDerivAt.comp p hinner)
  rw [hfun] at h
  refine ⟨h.differentiableAt, A, ha, ?_⟩
  ext w
  simp [h.fderiv, LinearEquiv.conj_apply_apply]

/-- **Characteristic polynomial and determinant are invariant at a periodic return.**
Under a bijective change of coordinates intertwining $u$ and $v$ in finite-dimensional real
normed spaces, suppose $u^k(p)=p$. Assume differentiability of the change at $p$ and of its
inverse at the corresponding point. The derivatives of $u^k$ and $v^k$ at the corresponding
points have equal characteristic polynomials and equal determinants. No differentiability of
$v^k$ is assumed: if $v^k$ is not differentiable at $e(p)$, then neither is $u^k$ at $p$, and
both derivatives are zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.7(b), p. 45, poses the fixed-point determinant equality. The periodic-return formulation and
characteristic polynomial equality are derived here. -/
theorem return_charpoly_det [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : E ≃ F)
    {u : E → E} {v : F → F} (hc : Semiconj e u v) {k : ℕ} {p : E} (hp : u^[k] p = p)
    (he : DifferentiableAt ℝ e p) (hi : DifferentiableAt ℝ e.symm (e p)) :
    (fderiv ℝ v^[k] (e p)).toLinearMap.charpoly = (fderiv ℝ u^[k] p).toLinearMap.charpoly ∧
      (fderiv ℝ v^[k] (e p)).toLinearMap.det = (fderiv ℝ u^[k] p).toLinearMap.det := by
  by_cases hv : DifferentiableAt ℝ v^[k] (e p)
  · obtain ⟨-, A, -, hs⟩ := return_derivative_similarity e hc hp he hi hv
    rw [← hs]
    refine ⟨A.toLinearEquiv.charpoly_conj _, ?_⟩
    simpa only [LinearEquiv.conj_apply, LinearMap.comp_assoc] using
      (LinearMap.det_conj (fderiv ℝ u^[k] p).toLinearMap A.toLinearEquiv)
  · have hu : ¬ DifferentiableAt ℝ u^[k] p := by
      intro hu
      apply hv
      have hfun : v^[k] = e ∘ u^[k] ∘ e.symm := by
        funext y
        simp only [comp_apply]
        rw [(hc.iterate_right k) (e.symm y), e.apply_symm_apply]
      rw [hfun]
      have he' : DifferentiableAt ℝ e (u^[k] (e.symm (e p))) := by
        simpa [hp] using he
      have hu' : DifferentiableAt ℝ u^[k] (e.symm (e p)) := by simpa using hu
      exact he'.comp (e p) (hu'.comp (e p) hi)
    obtain ⟨A, -, -⟩ := exists_inverse_differentials e he hi
    rw [fderiv_zero_of_not_differentiableAt hv, fderiv_zero_of_not_differentiableAt hu]
    simp [A.toLinearEquiv.finrank_eq]

/-- **Jacobian determinant at a fixed point after changing differentiable coordinates.**
Let $e$ be a bijection of $\mathbb R^n$ that is differentiable at $p$ and whose inverse is
differentiable at $q=e(p)$. If $g$ fixes $q$, the Jacobian determinant of $g$ at $q$ equals the
Jacobian determinant of $e^{-1}\circ g\circ e$ at $p$. No differentiability of $g$ is assumed:
if $g$ is not differentiable at $q$, both Jacobians are zero.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.3, Exercise 8.3.7(b), p. 45, for $e$ differentiable in both directions everywhere and $g$
differentiable at $q$; that statement is the special case. -/
theorem fixed_point_jacobian {n : ℕ} (e : (Fin n → ℝ) ≃ (Fin n → ℝ)) {p : Fin n → ℝ}
    (he : DifferentiableAt ℝ e p) (hi : DifferentiableAt ℝ e.symm (e p))
    {g : (Fin n → ℝ) → Fin n → ℝ} (hfix : g (e p) = e p) :
    (fderiv ℝ g (e p)).toLinearMap.det = (fderiv ℝ (e.symm ∘ g ∘ e) p).toLinearMap.det := by
  let u := e.symm ∘ g ∘ e
  have hc : Semiconj e u g := fun x => e.apply_symm_apply _
  have hp : u p = p := by simp [u, hfix]
  simpa only [Function.iterate_one] using
    (return_charpoly_det e hc (k := 1) hp he hi).2

end FixedPointConjugacy
