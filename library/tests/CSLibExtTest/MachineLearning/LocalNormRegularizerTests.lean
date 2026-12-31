/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LocalNormRegularizer
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-!
# Tests for regularizers, relative diameter and local norms

The half squared Euclidean norm $R(x) = \frac12 \sum_k x_k^2$ on $\mathbb{R}^d$ has the identity
matrix as Hessian at every point, so it is a regularizer on every set $K \subseteq \mathbb{R}^d$
with constants $\alpha = \beta = 1$. For it, two points of a convex set have a Taylor point, a
constant function has relative diameter $0$, and at the identity matrix the local norm and its
dual are the Euclidean norm. The Taylor-point example assumes a convex set and two of its
points; every other hypothesis is proved.
-/

@[expose] public section

open Matrix MetaMathlibExt
open Cslib.MachineLearning.LocalNormRegularizer

namespace CSLibExtTest.MachineLearning.LocalNormRegularizerTests

variable {d : ℕ}

/-- **The half squared Euclidean norm on $\mathbb{R}^d$ is $R(x) = \frac12 \sum_k x_k^2$.** -/
noncomputable def halfSq (x : Fin d → ℝ) : ℝ := (1 / 2) * ∑ k, x k ^ 2

-- Derivative of the half squared norm along a line.
private theorem hasDerivAt_halfSq_line (a b : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => halfSq (a + t • b)) (∑ k, a k * b k) 0 := by
  have h : ∀ k ∈ Finset.univ, HasDerivAt (fun t : ℝ => (a k + t * b k) * (a k + t * b k))
      (2 * (a k * b k)) 0 := by
    intro k _
    have hk : HasDerivAt (fun t : ℝ => a k + t * b k) (b k) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (b k)).const_add (a k)
    convert hk.fun_mul hk using 1
    ring
  have hs := HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.fun_sum h)
  convert hs using 1
  · funext t
    simp [halfSq, sq]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **The Hessian matrix of the half squared Euclidean norm at every point of $\mathbb{R}^d$ is
the identity matrix.** -/
theorem hessianMatrix_halfSq (z : Fin d → ℝ) : hessianMatrix halfSq z = 1 := by
  ext i j
  rw [hessianMatrix_apply]
  have hin : ∀ s : ℝ, deriv (fun t : ℝ => halfSq (z + s • (Pi.single i (1 : ℝ) : Fin d → ℝ) +
      t • (Pi.single j (1 : ℝ) : Fin d → ℝ))) 0 =
        z j + s * (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
    intro s
    rw [(hasDerivAt_halfSq_line (z + s • (Pi.single i (1 : ℝ) : Fin d → ℝ))
      (Pi.single j 1)).deriv]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
    simp
  simp_rw [hin]
  have h1 : HasDerivAt (fun s : ℝ => z j + s * (Pi.single i (1 : ℝ) : Fin d → ℝ) j)
      ((Pi.single i (1 : ℝ) : Fin d → ℝ) j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single i (1 : ℝ) : Fin d → ℝ) j)).const_add
      (z j)
  rw [h1.deriv]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

-- The half squared Euclidean norm is twice continuously differentiable.
private theorem contDiff_halfSq : ContDiff ℝ 2 (halfSq (d := d)) := by
  unfold halfSq
  fun_prop

/-- **The half squared Euclidean norm is a regularizer on every set $K \subseteq \mathbb{R}^d$
with constants $\alpha = \beta = 1$.** -/
theorem isRegularizer_halfSq (K : Set (Fin d → ℝ)) : IsRegularizer K halfSq 1 1 where
  eventually_differentiableAt _ _ :=
    Filter.Eventually.of_forall fun _ => (contDiff_halfSq.differentiable (by norm_num)) _
  differentiableAt_fderiv _ _ :=
    ((contDiff_halfSq.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _
  pos := one_pos
  le := le_rfl
  lower _ _ v := by simp [hessianMatrix_halfSq]
  upper _ _ v := by simp [hessianMatrix_halfSq]

/-- **For the half squared Euclidean norm, every two points of a convex set
$K \subseteq \mathbb{R}^d$ have a Taylor point.** -/
example {K : Set (Fin d → ℝ)} (hK : Convex ℝ K) {x y : Fin d → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ z, IsTaylorPoint halfSq x y z :=
  exists_isTaylorPoint (isRegularizer_halfSq K) hK hx hy

/-- **For every $K \subseteq \mathbb{R}^d$ and every real $c$, the constant function $c$ has
relative diameter $0$.** -/
example (K : Set (Fin d → ℝ)) (c : ℝ) : relativeDiameter K (fun _ => c) = 0 := by
  simp [relativeDiameter]

/-- **At the identity matrix, the local norm and the dual local norm of $v \in \mathbb{R}^d$ are
both $\sqrt{v \cdot v}$.** -/
example (v : Fin d → ℝ) : localNorm 1 v = √(v ⬝ᵥ v) ∧ dualLocalNorm 1 v = √(v ⬝ᵥ v) := by
  simp [localNorm, dualLocalNorm]

end CSLibExtTest.MachineLearning.LocalNormRegularizerTests
