/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Sequential Kalman conditioning over observation histories

Two-observation scalar specialization of the filter in
`Cslib.MachineLearning.Sequence.KalmanFilter`, at `n = p = Fin 1`: for
`x1 = F * x0 + w`, `y0 = H0 * x0 + v0`, `y1 = H1 * x1 + v1`, with prior
variance `P0 ≥ 0`, process variance `Q ≥ 0`, and observation variances
`R0, R1 > 0`, the belief computed recursively by the existing filter
(`update` with `y0`, then one `step`, i.e. `predict` and `update` with `y1`)
has the mean and variance of the one-shot joint Gaussian conditioning of the
final state `x1` on the whole observation history `(y0, y1)`, given by the
Schur-complement formulas.

This is explicitly the two-observation scalar case with general
parameters, not the general-horizon matrix case: the batch formulas
use the joint covariance of the whole history, and the proof verifies
the recursive steps reproduce exactly that joint conditioning rather
than chaining an unconditional one-step theorem.

The result is an identity between parameter formulas. It involves no random
variables, Gaussian-law assumptions, noise independence, or conditional
distributions, and it does not show that the law of the recursive belief is a
version of `condDistrib x1 (y0, y1)`. The law-level result, for the matrix
signal model over a finite horizon, is
`KalmanFilter.condDistrib_observationHistory`: for a Gaussian initial state and
centred Gaussian noises, mutually independent, with positive definite
observation-noise covariances, the laws of the filter's beliefs are the
conditional laws of the state given the observation history, for almost every
history under its law.

## Key results

- `predict_mean_fin_one`, `predict_cov_fin_one`, `gain_fin_one`,
  `update_mean_fin_one`, `update_cov_fin_one`: the existing `predict`, `gain`,
  and `update` at `n = p = Fin 1`, in scalar form.
- `recursive_eq_batch`: recursive belief = batch conditioning.
-/

@[expose] public section

open Matrix
open Cslib.MachineLearning.Sequence.KalmanFilter

namespace Cslib.MachineLearning.Sequence.KalmanHistory

/-- The predict step at `n = Fin 1`: the mean becomes `F * m`. -/
theorem predict_mean_fin_one (F Q : ℝ) (b : Belief (Fin 1)) :
    (predict !![F] !![Q] b).mean 0 = F * b.mean 0 := by
  simp [predict, Matrix.mulVec, dotProduct]

/-- The predict step at `n = Fin 1`: the variance becomes `F^2 * P + Q`. -/
theorem predict_cov_fin_one (F Q : ℝ) (b : Belief (Fin 1)) :
    (predict !![F] !![Q] b).cov 0 0 = F ^ 2 * b.cov 0 0 + Q := by
  simp [predict, Matrix.vecHead, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  ring

/-- The gain at `n = p = Fin 1` is `P * H / (H^2 * P + R)`. -/
theorem gain_fin_one (H R : ℝ) (b : Belief (Fin 1)) :
    gain !![H] !![R] b 0 0 = b.cov 0 0 * H / (H ^ 2 * b.cov 0 0 + R) := by
  simp [gain, Matrix.vecHead, Matrix.vecMul, dotProduct, Matrix.mul_apply, Ring.inverse_eq_inv]
  ring

/-- The update step at `n = p = Fin 1` with observation `y`: the mean becomes
`m + K * (y - H * m)` with gain `K = P * H / (H^2 * P + R)`. -/
theorem update_mean_fin_one (H R : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (b : Belief (Fin 1)) :
    (update !![H] !![R] y b).mean 0 =
      b.mean 0 + (b.cov 0 0 * H / (H ^ 2 * b.cov 0 0 + R)) * (y 0 - H * b.mean 0) := by
  rw [← gain_fin_one]
  simp [update, Matrix.mulVec, dotProduct]
  ring

/-- The update step at `n = p = Fin 1`: the variance becomes `(1 - K * H) * P` with gain
`K = P * H / (H^2 * P + R)`. -/
theorem update_cov_fin_one (H R : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (b : Belief (Fin 1)) :
    (update !![H] !![R] y b).cov 0 0 =
      (1 - (b.cov 0 0 * H / (H ^ 2 * b.cov 0 0 + R)) * H) * b.cov 0 0 := by
  rw [← gain_fin_one]
  simp [update, Matrix.mul_apply, Matrix.sub_apply]

/-- Formula for the prior mean of the final state `x1 = F * x0 + w`. -/
noncomputable def BatchMeanX (F : ℝ) (m0 : ℝ) : ℝ :=
  F * m0

/-- Formula for the prior variance of `x1`: `F^2 * P0 + Q`. -/
noncomputable def BatchVarX (F Q P0 : ℝ) : ℝ :=
  F ^ 2 * P0 + Q

/-- Formula for the prior mean of the observation pair `(y0, y1)`. -/
noncomputable def BatchMeanY (F H0 H1 : ℝ) (m0 : ℝ) : Fin 2 → ℝ :=
  ![H0 * m0, H1 * (F * m0)]

/-- Formula for the covariance matrix of the observation pair `(y0, y1)`:
`Var(y0) = H0^2 P0 + R0`,
`Cov(y0, y1) = H0 * H1 * F * P0`,
`Var(y1) = H1^2 * (F^2 * P0 + Q) + R1`. -/
noncomputable def BatchCovY (F H0 H1 R0 R1 Q P0 : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![H0 ^ 2 * P0 + R0, H0 * H1 * F * P0;
      H0 * H1 * F * P0, H1 ^ 2 * (F ^ 2 * P0 + Q) + R1]

/-- Formula for the cross-covariance vector `Cov(x1, (y0, y1))`:
`Cov(x1, y0) = F * H0 * P0`,
`Cov(x1, y1) = H1 * (F^2 * P0 + Q)`. -/
noncomputable def BatchCovXY (F H0 H1 Q P0 : ℝ) : Fin 2 → ℝ :=
  ![F * H0 * P0, H1 * (F ^ 2 * P0 + Q)]

/-- Batch conditioning formula for the mean of `x1` given `(y0, y1)`: the
Schur-complement expression, with the inverse taken as `0` when `BatchCovY` is
singular.

For `x1 = F * x0 + w`, `y0 = H0 * x0 + v0` and `y1 = H1 * x1 + v1`, let the
inputs `x0`, `w`, `v0` and `v1` be mutually independent Gaussian variables:
`x0` with mean `m0` and variance `P0`, and the noises `w`, `v0` and `v1`
centred, with variances `Q`, `R0` and `R1`. When `BatchCovY` is invertible, this
expression gives a version of the conditional mean of `x1` given `(y0, y1)`, for
almost every observation history (Gaussian conditioning,
`MetaMathlibExt.condDistrib_multivariateGaussian`). -/
noncomputable def BatchMean (F H0 H1 R0 R1 Q P0 m0 : ℝ)
    (y : Fin 2 → ℝ) : ℝ :=
  BatchMeanX F m0 +
    (BatchCovXY F H0 H1 Q P0) ⬝ᵥ
      ((BatchCovY F H0 H1 R0 R1 Q P0)⁻¹ *ᵥ
        (y - BatchMeanY F H0 H1 m0))

/-- Batch conditioning formula for the variance of `x1` given `(y0, y1)`: the
Schur-complement expression, with the inverse taken as `0` when `BatchCovY` is
singular.

For `x1 = F * x0 + w`, `y0 = H0 * x0 + v0` and `y1 = H1 * x1 + v1`, let the
inputs `x0`, `w`, `v0` and `v1` be mutually independent Gaussian variables:
`x0` with variance `P0` (and any mean), and the noises `w`, `v0` and `v1`
centred, with variances `Q`, `R0` and `R1`. When `BatchCovY` is invertible, this
expression gives a version of the conditional variance of `x1` given `(y0, y1)`,
for almost every observation history (Gaussian conditioning,
`MetaMathlibExt.condDistrib_multivariateGaussian`). -/
noncomputable def BatchVar (F H0 H1 R0 R1 Q P0 : ℝ) : ℝ :=
  BatchVarX F Q P0 -
    (BatchCovXY F H0 H1 Q P0) ⬝ᵥ
      ((BatchCovY F H0 H1 R0 R1 Q P0)⁻¹ *ᵥ
        (BatchCovXY F H0 H1 Q P0))


/-- Innovation variance `H^2 * P + R` is positive for `P ≥ 0`, `R > 0`. -/
lemma innov_pos (H R P : ℝ) (hP : 0 ≤ P) (hR : 0 < R) :
    0 < H ^ 2 * P + R := by
  have h := mul_nonneg (sq_nonneg H) hP
  linarith

/-- Updated variance in closed form: `(1 - K * H) * P = R * P / S`. -/
lemma update_var_eq (H R P : ℝ) (hS : H ^ 2 * P + R ≠ 0) :
    (1 - (P * H / (H ^ 2 * P + R)) * H) * P
      = R * P / (H ^ 2 * P + R) := by
  field_simp [show P * H ^ 2 + R ≠ 0 by rwa [mul_comm]]
  ring

/-- Joint observation covariance determinant is positive: the `P0^2`
terms cancel, leaving `R0 * R1` plus nonnegative terms. -/
lemma det_pos (F H0 H1 R0 R1 Q P0 : ℝ) (hP0 : 0 ≤ P0) (hQ : 0 ≤ Q)
    (hR0 : 0 < R0) (hR1 : 0 < R1) :
    0 < (H0 ^ 2 * P0 + R0) * (H1 ^ 2 * (F ^ 2 * P0 + Q) + R1)
      - H0 * H1 * F * P0 * (H0 * H1 * F * P0) := by
  have h : 0 < R0 * R1 + (R0 * (H1 ^ 2 * (F ^ 2 * P0 + Q)) + R1 * (H0 ^ 2 * P0) +
      (H0 * H1) ^ 2 * P0 * Q) := by positivity
  linarith

/-- Two-observation specialization of sequential Kalman conditioning
(scalar case, general parameters): the belief computed by the existing filter
at `n = p = Fin 1` (update with `y0`, then one `step` with `y1`) has the mean
and variance of the one-shot joint Gaussian conditioning of the final state on
the whole observation history. States: `x1 = F * x0 + w`,
`y0 = H0 * x0 + v0`, `y1 = H1 * x1 + v1`. The observation-noise variances are
positive (so both innovation variances and the joint observation covariance
are invertible), the prior and process variances are nonnegative. This is an
identity of parameter formulas, not a statement about conditional laws. -/
theorem recursive_eq_batch (F Q H0 H1 R0 R1 : ℝ) (b0 : Belief (Fin 1))
    (y0 y1 : EuclideanSpace ℝ (Fin 1)) (hP0 : 0 ≤ b0.cov 0 0) (hQ : 0 ≤ Q)
    (hR0 : 0 < R0) (hR1 : 0 < R1) :
    (step !![F] !![Q] !![H1] !![R1] y1 (update !![H0] !![R0] y0 b0)).mean 0 =
        BatchMean F H0 H1 R0 R1 Q (b0.cov 0 0) (b0.mean 0) ![y0 0, y1 0] ∧
      (step !![F] !![Q] !![H1] !![R1] y1 (update !![H0] !![R0] y0 b0)).cov 0 0 =
        BatchVar F H0 H1 R0 R1 Q (b0.cov 0 0) := by
  have hS := (innov_pos H0 R0 _ hP0 hR0).ne'
  have hD := (det_pos F H0 H1 R0 R1 Q _ hP0 hQ hR0 hR1).ne'
  simp only [step, update_mean_fin_one, update_cov_fin_one, predict_mean_fin_one,
    predict_cov_fin_one, update_var_eq H0 R0 _ hS, BatchMean, BatchVar, BatchMeanX, BatchVarX,
    BatchMeanY, BatchCovY, BatchCovXY, Matrix.inv_def, Matrix.adjugate_fin_two,
    Matrix.det_fin_two, Ring.inverse_eq_inv, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    smul_eq_mul, Pi.sub_apply]
  -- The second innovation variance is the joint determinant divided by the first.
  have hS1 : H1 ^ 2 * (F ^ 2 * (R0 * b0.cov 0 0 / (H0 ^ 2 * b0.cov 0 0 + R0)) + Q) + R1 =
      ((H0 ^ 2 * b0.cov 0 0 + R0) * (H1 ^ 2 * (F ^ 2 * b0.cov 0 0 + Q) + R1) -
        H0 * H1 * F * b0.cov 0 0 * (H0 * H1 * F * b0.cov 0 0)) / (H0 ^ 2 * b0.cov 0 0 + R0) := by
    rw [eq_div_iff hS]
    field_simp
    ring
  rw [hS1]
  generalize hDe : (H0 ^ 2 * b0.cov 0 0 + R0) * _ - _ = D at hD ⊢
  generalize hSe : H0 ^ 2 * b0.cov 0 0 + R0 = S at hS hDe ⊢
  constructor <;> field_simp <;> subst hDe hSe <;> ring

end Cslib.MachineLearning.Sequence.KalmanHistory
