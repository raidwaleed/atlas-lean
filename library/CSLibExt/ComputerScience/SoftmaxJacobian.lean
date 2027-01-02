/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import MathlibExt.Analysis.Calculus.Jacobian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Softmax Jacobian

This module proves that on `Fin n → ℝ` with `2 ≤ n`, the Jacobian matrix of
`Cslib.MachineLearning.softmax` at every `z` is symmetric positive semidefinite and
given by `diag(p) - p pᵀ` with `p = softmax z`.

## Main results

* `Cslib.MachineLearning.softmax_jacobian`: the Jacobian equation together with
  `IsSymm` and `PosSemidef` of the right-hand side. Each entry is computed by the
  quotient rule along the coordinate line `t ↦ z + t • eⱼ`, where the numerator
  contributes `exp (z i)` when `i = j` and the denominator contributes
  `exp (z j)`. Symmetry follows from symmetry of the diagonal part and of the
  rank-one part `p pᵀ`. Positive semidefiniteness is the variance identity
  `xᵀMx = ∑ i, p i * (x i - μ) ^ 2` with `μ = p ⬝ᵥ x`, using that the weights are
  nonnegative and sum to one; the hypothesis `2 ≤ n` provides `Nonempty (Fin n)`
  for the sum facts.

## References

Source: H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*,
Proceedings of the 38th International Conference on Machine Learning (ICML 2021),
PMLR 139, 5562–5571, Appendix A (softmax Jacobian) and proof of Theorem 3.1,
https://proceedings.mlr.press/v139/kim21i.html.
-/

public section

namespace Cslib.MachineLearning

open scoped Matrix

/-- **Softmax Jacobian.** On `Fin n → ℝ` with `2 ≤ n`, the Jacobian matrix of
`Cslib.MachineLearning.softmax` at every `z` is symmetric positive semidefinite and
given by `diag(p) - p p^T` with `p = softmax z`: the Lean statement is
`MetaMathlibExt.jacobianMatrix softmax z = Matrix.diagonal p - Matrix.vecMulVec p p`
together with `IsSymm` and `PosSemidef` of the right-hand side.

Source: H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*,
Proceedings of the 38th International Conference on Machine Learning (ICML 2021),
PMLR 139, 5562–5571, Appendix A (softmax Jacobian) and proof of Theorem 3.1,
https://proceedings.mlr.press/v139/kim21i.html. -/
public theorem softmax_jacobian {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℝ) :
    MetaMathlibExt.jacobianMatrix (Cslib.MachineLearning.softmax (ι := Fin n)) z
      = Matrix.diagonal (Cslib.MachineLearning.softmax z)
        - Matrix.vecMulVec (Cslib.MachineLearning.softmax z)
          (Cslib.MachineLearning.softmax z)
    ∧ (Matrix.diagonal (Cslib.MachineLearning.softmax z)
        - Matrix.vecMulVec (Cslib.MachineLearning.softmax z)
          (Cslib.MachineLearning.softmax z)).IsSymm
    ∧ (Matrix.diagonal (Cslib.MachineLearning.softmax z)
        - Matrix.vecMulVec (Cslib.MachineLearning.softmax z)
          (Cslib.MachineLearning.softmax z)).PosSemidef := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set p : Fin n → ℝ := Cslib.MachineLearning.softmax z
  set S : ℝ := ∑ k, Real.exp (z k) with hSdef
  have hSpos : 0 < S := @Real.sum_exp_pos (Fin n) _ hne z
  have hSne : S ≠ 0 := ne_of_gt hSpos
  have hsum : ∑ i, p i = 1 := @sum_softmax (Fin n) _ hne z
  have hnonneg : ∀ i, 0 ≤ p i := fun i => softmax_nonneg z i
  have hp_eq : ∀ i, p i = Real.exp (z i) / S := fun i => rfl
  have hentry : ∀ i j : Fin n,
      MetaMathlibExt.jacobianMatrix (Cslib.MachineLearning.softmax (ι := Fin n)) z i j
        = (Matrix.diagonal p - Matrix.vecMulVec p p) i j := by
    intro i j
    rw [MetaMathlibExt.jacobianMatrix_apply]
    set e : Fin n → ℝ := Pi.single j (1 : ℝ) with he
    have hterm (k : Fin n) : HasDerivAt (fun t : ℝ => Real.exp ((z + t • e) k))
        (Real.exp (z k) * e k) 0 := by
      have hline : HasDerivAt (fun t : ℝ => (z + t • e) k) (e k) 0 := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
          HasDerivAt.const_add (z k) ((hasDerivAt_id' (0 : ℝ)).mul_const (e k))
      simpa only [zero_smul, add_zero] using hline.exp
    have hSd : HasDerivAt (fun t : ℝ => ∑ k, Real.exp ((z + t • e) k)) (Real.exp (z j)) 0 := by
      rw [← dotProduct_single_one (fun k => Real.exp (z k)) j]
      exact HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
    have hquot := (hterm i).div hSd (by simpa only [zero_smul, add_zero] using hSne)
    change deriv ((fun t : ℝ => Real.exp ((z + t • e) i)) /
      (fun t : ℝ => ∑ k, Real.exp ((z + t • e) k))) 0 = _
    rw [hquot.deriv, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    simp only [zero_smul, add_zero, ← hSdef, hp_eq, he, Pi.single_apply]
    split <;> field_simp
    ring
  have hSymm : (Matrix.diagonal p - Matrix.vecMulVec p p).IsSymm := by
    have hvv : (Matrix.vecMulVec p p)ᵀ = Matrix.vecMulVec p p := by
      rw [Matrix.transpose_vecMulVec]
    exact Matrix.IsSymm.sub (Matrix.isSymm_diagonal p) hvv
  have hPSD : (Matrix.diagonal p - Matrix.vecMulVec p p).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
    intro x
    rw [star_trivial, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec]
    let μ := p ⬝ᵥ x
    have hcenter : ∑ a, μ * (p a * x a - p a * μ) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      simp [μ, dotProduct]
    conv_rhs => rw [← sub_zero (x ⬝ᵥ _), ← hcenter, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    change 0 ≤ x a * (p a * x a - p a * μ) - μ * (p a * x a - p a * μ)
    rw [← sub_mul, ← mul_sub, mul_left_comm, ← sq]
    exact mul_nonneg (hnonneg a) (sq_nonneg _)
  refine ⟨?_, hSymm, hPSD⟩
  ext a b
  exact hentry a b

end Cslib.MachineLearning
