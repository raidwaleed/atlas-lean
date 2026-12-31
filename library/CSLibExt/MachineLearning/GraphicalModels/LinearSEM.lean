/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Finite-node linear structural equation models and interventions

A recursive linear structural equation model (SEM) on real-valued nodes `Fin n` is
`X = B X + e`, where `B i j` is the coefficient of `X_j` in the equation of `X_i`, `B` is
strictly lower triangular (`B i j = 0` for `i ≤ j`, so the nodes are in a causal order), and
`e` is the noise vector. These are real-valued variables with linear mechanisms, distinct from
the finite-state causal Bayesian networks of
`CSLibExt/MachineLearning/GraphicalModels/CausalBayesNet.lean`.

## Main definitions

* `LinearSEM.solve B e`: the solution `(1 - B)⁻¹ e` of the structural equations.
* `LinearSEM.doSolve B k a e`: the solution after the intervention `do(X_k = a)`, which replaces
  row `k` of `B` by zero and the `k`-th noise term by `a` (row-replacement surgery).

## Main results

* `LinearSEM.det_one_sub_eq_one`, `LinearSEM.isUnit_det_one_sub`:
  for strictly lower triangular `B`, `det (1 - B) = 1` and `1 - B` is invertible.
* `LinearSEM.eq_solve_iff`: `solve B e` is the unique solution of `X = B X + e`.
* `LinearSEM.eq_doSolve_iff`: `do(X_k = a)` replaces exactly the `k`-th structural equation by
  `X_k = a` (Pearl, Glymour and Jewell 2016, §3.8; Pearl 2009, §5.3).
* `LinearSEM.integral_doSolve`: with integrable noise on a probability space, the mean response
  `E[X_i | do(X_k = a)]` is affine in `a` with slope `((1 - B)⁻¹)_{ik}`, the total effect of
  `X_k` on `X_i`. By path tracing this entry is the sum over directed paths from `k` to `i` of
  the products of the edge coefficients (Wright 1934).

The population least-squares slope identity for the bivariate equation `Y = α + β X + U`,
`Cov(X, Y) / Var(X) = β + Cov(X, U) / Var(X)`, is `LinearMomentModel.covariance_div_variance` in
`Domains/Biology/StatisticalGenetics/MendelianRandomization.lean`.

## References

* S. Wright, *The method of path coefficients*, Ann. Math. Statist. 5 (1934), 161–215.
* J. Pearl, *Causality: Models, Reasoning, and Inference*, 2nd ed., Cambridge University Press
  (2009), §5.3.
* J. Pearl, M. Glymour and N. P. Jewell, *Causal Inference in Statistics: A Primer*, Wiley
  (2016), §3.8.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels.LinearSEM

open Matrix MeasureTheory

/-- The solution of the recursive linear structural equations `X = B X + e` on the nodes
`Fin n`: `X = (1 - B)⁻¹ e`. Here `B i j` is the coefficient of `X_j` in the equation of `X_i`
and `e` is the noise vector. For strictly lower triangular `B` this is the unique solution
(`eq_solve_iff`). -/
noncomputable def solve {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) : Fin n → ℝ :=
  (1 - B)⁻¹ *ᵥ e

/-- **Surgery $\operatorname{do}(X_k = a)$** on a linear SEM: the `k`-th structural equation is
replaced by `X_k = a`, i.e. row `k` of `B` is replaced by zero and the `k`-th noise term by the
constant `a`; the other equations and noise terms are unchanged. The result is `(1 - B')⁻¹ e'` for
the modified matrix `B'` and noise `e'`, for any `B`, with the matrix inverse taken as `0` when
`1 - B'` is singular, as for `solve`; for strictly lower triangular `B` it is the unique solution of
the modified system (`eq_doSolve_iff`). -/
noncomputable def doSolve {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (a : ℝ)
    (e : Fin n → ℝ) : Fin n → ℝ :=
  solve (B.updateRow k 0) (Function.update e k a)

/-- For strictly lower triangular `B` (`B i j = 0` for `i ≤ j`), `1 - B` is lower
triangular. -/
private theorem isLowerTriangular_one_sub {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, i ≤ j → B i j = 0) : (1 - B).IsLowerTriangular :=
  Matrix.BlockTriangular.sub Matrix.blockTriangular_one fun i j hij =>
    hB i j (OrderDual.toDual_lt_toDual.mp hij).le

/-- For strictly lower triangular `B`, `det (1 - B) = 1`. -/
theorem det_one_sub_eq_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, i ≤ j → B i j = 0) : (1 - B).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_one_sub hB)]
  exact Finset.prod_eq_one fun i _ => by
    rw [Matrix.sub_apply, Matrix.one_apply_eq, hB i i le_rfl, sub_zero]

/-- **The determinant of the identity minus a strictly lower triangular matrix is a unit.** For
strictly lower triangular `B`, `1 - B` has unit determinant. Its general form for matrices supported
on a directed acyclic graph, over any commutative ring, is
`MathlibExt.Probability.Statistics.Measurement.isUnit_det_one_sub_of_topologicalOrder`. -/
theorem isUnit_det_one_sub {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, i ≤ j → B i j = 0) : IsUnit (1 - B).det :=
  det_one_sub_eq_one hB ▸ isUnit_one

/-- Replacing a row of a strictly lower triangular matrix by zero keeps it strictly lower
triangular. -/
private theorem strictLower_updateRow {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, i ≤ j → B i j = 0) (k : Fin n) :
    ∀ i j, i ≤ j → (B.updateRow k 0) i j = 0 := by
  intro i j hij
  rw [Matrix.updateRow_apply]
  split_ifs
  exacts [rfl, hB i j hij]

/-- For a recursive (strictly lower triangular) `B`, `solve B e` is the unique solution of the
structural equations `X = B X + e`. -/
theorem eq_solve_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ i j, i ≤ j → B i j = 0)
    (e x : Fin n → ℝ) :
    x = B *ᵥ x + e ↔ x = solve B e := by
  have hdet : IsUnit (1 - B).det := isUnit_det_one_sub hB
  rw [← sub_eq_iff_eq_add', ← Matrix.one_mulVec x, Matrix.mulVec_mulVec, mul_one,
    ← Matrix.sub_mulVec, Matrix.one_mulVec, solve]
  constructor <;> rintro rfl
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **Surgery replaces the $k$-th structural equation by $X_k = a$.** For a recursive (strictly
lower triangular) `B`, `doSolve B k a e`, the surgery `do(X_k = a)`, is the unique vector that
equals `a` at `k` and satisfies the original structural equation `X_i = (B X)_i + e_i` at every
other node. -/
theorem eq_doSolve_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ i j, i ≤ j → B i j = 0)
    (k : Fin n) (a : ℝ) (e x : Fin n → ℝ) :
    (x k = a ∧ ∀ i, i ≠ k → x i = (B *ᵥ x) i + e i) ↔ x = doSolve B k a e := by
  unfold doSolve
  rw [← eq_solve_iff (strictLower_updateRow hB k), Matrix.updateRow_mulVec, zero_dotProduct,
    funext_iff]
  refine ⟨?_, fun h => ⟨by simpa using h k, fun i hi => by simpa [hi] using h i⟩⟩
  rintro ⟨hk, h⟩ i
  by_cases hi : i = k
  · simp [hi, hk]
  · simp [hi, h i hi]

/-- The surgical solution is affine in the intervention value `a`, with slope column `k` of
`(1 - B.updateRow k 0)⁻¹`. -/
private theorem doSolve_split {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (a : ℝ)
    (e : Fin n → ℝ) (i : Fin n) :
    doSolve B k a e i = doSolve B k 0 e i + a * ((1 - B.updateRow k 0)⁻¹) i k := by
  have h : Function.update e k a = Function.update e k 0 + Pi.single k a := by
    ext j
    by_cases hj : j = k <;> simp [hj]
  unfold doSolve solve
  rw [h, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single]
  simp [mul_comm]

/-- For strictly lower triangular `B`, column `k` of `(1 - B.updateRow k 0)⁻¹` equals column `k`
of `(1 - B)⁻¹`: directed paths out of `k` never use the equation of `k`. -/
private theorem inv_one_sub_updateRow_col {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, i ≤ j → B i j = 0) (k : Fin n) (i : Fin n) :
    ((1 - B.updateRow k 0)⁻¹) i k = ((1 - B)⁻¹) i k := by
  have hNtri : ((1 - B)⁻¹).IsLowerTriangular := by
    have : Invertible (1 - B) := Matrix.invertibleOfIsUnitDet _ (isUnit_det_one_sub hB)
    exact Matrix.blockTriangular_inv_of_blockTriangular (isLowerTriangular_one_sub hB)
  -- `B k j = 0` for `j ≥ k`, and column `k` of `(1 - B)⁻¹` has entry `0` at every `j < k`
  have hBck : (B *ᵥ ((1 - B)⁻¹).col k) k = 0 := by
    rw [Matrix.mulVec_apply_eq_sum]
    refine Fintype.sum_eq_zero _ fun j => ?_
    rw [Matrix.col_apply]
    by_cases hjk : j < k
    · rw [hNtri (OrderDual.toDual_lt_toDual.mpr hjk), mul_zero]
    · rw [hB k j (le_of_not_gt hjk), zero_mul]
  -- so the column, which solves `x = B x + single k 1`, also solves these equations with row `k`
  -- of `B` replaced by zero
  have hx : ((1 - B)⁻¹).col k = B.updateRow k 0 *ᵥ ((1 - B)⁻¹).col k + Pi.single k 1 := by
    rw [Matrix.updateRow_mulVec, zero_dotProduct, Function.update_eq_self_iff.mpr hBck.symm,
      eq_solve_iff hB, solve, Matrix.mulVec_single_one]
  rw [eq_solve_iff (strictLower_updateRow hB k), solve, Matrix.mulVec_single_one] at hx
  exact (congrFun hx i).symm

/-- With integrable noise, every coordinate of the surgical solution is integrable. -/
private theorem integrable_doSolve {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (a : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → Fin n → ℝ} (hε : ∀ j, Integrable (fun ω => ε ω j) μ) (i : Fin n) :
    Integrable (fun ω => doSolve B k a (ε ω) i) μ := by
  change Integrable (fun ω => ∑ j, ((1 - B.updateRow k 0)⁻¹) i j * Function.update (ε ω) k a j) μ
  refine integrable_finsetSum Finset.univ fun j _ => Integrable.const_mul ?_ _
  by_cases hj : j = k
  · simp [hj]
  · simpa [hj] using hε j

/-- **Mean responses to `do(X_k = a)` are affine in `a`**, with slope the total effect
`((1 - B)⁻¹) i k` of `X_k` on `X_i`: for a recursive (strictly lower triangular) `B` and
integrable noise on a probability space,
`E[X_i | do(X_k = a)] = E[X_i | do(X_k = 0)] + a ((1 - B)⁻¹)_{ik}`. -/
theorem integral_doSolve {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, i ≤ j → B i j = 0) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : Ω → Fin n → ℝ} (hε : ∀ j, Integrable (fun ω => ε ω j) μ)
    (k : Fin n) (a : ℝ) (i : Fin n) :
    ∫ ω, doSolve B k a (ε ω) i ∂μ = ∫ ω, doSolve B k 0 (ε ω) i ∂μ + a * (1 - B)⁻¹ i k := by
  simp_rw [doSolve_split B k a, inv_one_sub_updateRow_col hB k i]
  rw [integral_add (integrable_doSolve B k 0 hε i) (integrable_const _), integral_const]
  simp

end Cslib.MachineLearning.GraphicalModels.LinearSEM
