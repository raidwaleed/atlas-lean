/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Basic
import MathlibExt.Analysis.InnerProductSpace.HilbertSchmidt

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Schur's test for infinite matrices on `ℓ²(ℕ, 𝕜)`

Schur's test (I. Schur, 1911) is a classical criterion for boundedness of an
operator given by a matrix: if an infinite matrix `a : ℕ → ℕ → 𝕜` has all row
sums of `‖a i j‖` bounded by `R` and all column sums bounded by `C`, then `a`
acts as a bounded operator on `ℓ²(ℕ, 𝕜)` with operator norm at most `√(R * C)`.
The adjoint of the operator is the operator of the conjugate-transpose matrix.

The proof is the textbook one, with the finite sums of the finite-matrix
version replaced by `tsum` limits: for each row, a finite weighted
Cauchy–Schwarz inequality passes to the limit to give
`‖(T x) i‖² ≤ R * ∑' j, ‖a i j‖ * ‖x j‖²`; summing over `i`, swapping the
two `tsum`s, and using the column bound then gives `‖T x‖² ≤ R * C * ‖x‖²`.

This is a companion to the bounded-operator / matrix material of
`v1/Atlas/IntroductionToFunctionalAnalysis/code/BoundedOperators.lean`. It is
not one of the 72 v1 targets. It is distinct from batch 65
(`SchurTest.lean`), which proves Schur's test for *finite* matrices acting on
Euclidean space (`Matrix m n 𝕜` with `Fintype` indices, finite sums only), and
from batch 83 (`HilbertInequality.lean`), whose `schurTest_finite` proves a
generic *weighted finite* Schur test for nonnegative matrices, applied there
to the Hilbert kernel. The infinite version here needs new limit
arguments: summability of the row series, passage of the finite
Cauchy–Schwarz inequality to the `tsum` limit, summability of the double
series, and the `tsum` interchange. It is also distinct from batch 68
(`HilbertSchmidt.lean`): the identity matrix satisfies Schur's test with
`R = C = 1` but is not Hilbert–Schmidt (see the test file), so neither result
implies the other. It is not in the pinned Mathlib: Mathlib has row-sum bounds
for the `ℓ^∞` operator norm (`Matrix.linfty_opNorm_def`), but no `ℓ²`
Schur test, finite or infinite.

## Main declarations

* `schurInfLinMap` : the matrix as a linear map on `ℓ²(ℕ, 𝕜)`.
* `schurInfOperator` : the matrix as a continuous linear map on `ℓ²(ℕ, 𝕜)`.
* `schurInfOperator_apply` : its pointwise action `(T x) i = ∑' j, a i j * x j`.
* `norm_schurInfOperator_le` : `‖schurInfOperator a …‖ ≤ √(R * C)`.
* `norm_schurInfOperator_le_of_le` : the single-bound form `‖schurInfOperator a …‖ ≤ B`.
* `adjoint_schurInfOperator` : `(schurInfOperator a …)†` is the operator of
  the conjugate-transpose matrix `fun i j => star (a j i)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.SchurTestInfinite

open Filter Topology Set
open scoped _root_.lp ENNReal BigOperators _root_.InnerProductSpace _root_.InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A single entry of a Schur matrix is bounded by the row bound. -/
theorem schurInf_single_le {a : ℕ → ℕ → 𝕜} {R : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R) (i j : ℕ) : ‖a i j‖ ≤ R := by
  have h := (hrow i).sum_le_tsum {j} (fun k _ => norm_nonneg _)
  simpa using le_trans h (hrow_le i)

/-- A single row bound: the row bound `R` is nonnegative. -/
theorem schurInf_nonneg_of_row {a : ℕ → ℕ → 𝕜} {R : ℝ}
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R) : 0 ≤ R :=
  le_trans (tsum_nonneg fun _ => norm_nonneg _) (hrow_le 0)

/-- Finite weighted Cauchy–Schwarz for one row. -/
theorem schurInf_finset_cs {a : ℕ → ℕ → 𝕜} (s : Finset ℕ) (x : ℕ → 𝕜) (i : ℕ) :
    (∑ j ∈ s, ‖a i j‖ * ‖x j‖) ^ 2 ≤
      (∑ j ∈ s, ‖a i j‖) * (∑ j ∈ s, ‖a i j‖ * ‖x j‖ ^ 2) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun j _ => norm_nonneg _)
    (fun j _ => by positivity) (fun j _ => le_of_eq ?_)
  ring

/-- Weighted summability for one row: `∑' j, ‖a i j‖ * ‖x j‖²` converges. Only row
summability is needed; no bound on the row sums. -/
theorem summable_schurInf_weighted {a : ℕ → ℕ → 𝕜}
    (hrow : ∀ i, Summable fun j => ‖a i j‖) (x : ℓ²(ℕ, 𝕜)) (i : ℕ) :
    Summable fun j => ‖a i j‖ * ‖x j‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (f := fun j => (∑' k, ‖a i k‖) * ‖x j‖ ^ 2)
    (fun j => by positivity) (fun j => ?_) ?_
  · exact mul_le_mul_of_nonneg_right ((hrow i).le_tsum j (fun k _ => norm_nonneg _))
      (by positivity)
  · exact (MathlibExt.Analysis.InnerProductSpace.HilbertSchmidt.summable_norm_sq_of_memℓp
      x.2).mul_left _

/-- Let `𝕜` be an `RCLike` field. If `0 ≤ C` and `f j ≤ C` for every `j`, then
`∑ j ∈ s, f j * ‖x j‖² ≤ C * ‖x‖²` for every `x ∈ ℓ²(ℕ, 𝕜)` and every finite set `s`. -/
private theorem sum_mul_norm_sq_le {C : ℝ} (hC : 0 ≤ C) {f : ℕ → ℝ} (hfC : ∀ j, f j ≤ C)
    (x : ℓ²(ℕ, 𝕜)) (s : Finset ℕ) : ∑ j ∈ s, f j * ‖x j‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  rw [MathlibExt.Analysis.InnerProductSpace.HilbertSchmidt.norm_sq_lp_eq_tsum]
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hfC j) (sq_nonneg _)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((MathlibExt.Analysis.InnerProductSpace.HilbertSchmidt.summable_norm_sq_of_memℓp
      x.2).sum_le_tsum s fun _ _ => sq_nonneg _) hC

/-- A finite partial sum of the weighted series is bounded by `R * ‖x‖²`. -/
theorem sum_range_schurInf_weighted_le {a : ℕ → ℕ → 𝕜} {R : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R) (x : ℓ²(ℕ, 𝕜)) (i : ℕ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ‖a i j‖ * ‖x j‖ ^ 2 ≤ R * ‖x‖ ^ 2 :=
  sum_mul_norm_sq_le (schurInf_nonneg_of_row hrow_le) (schurInf_single_le hrow hrow_le i) x _

/-- Let `𝕜` be an `RCLike` field. If every row of `a` is summable in norm with
`∑' j, ‖a i j‖ ≤ R`, then for every row `i`, every `x : ℕ → 𝕜` and every finite
set `s` of column indices,
`(∑ j ∈ s, ‖a i j‖ * ‖x j‖)² ≤ R * ∑ j ∈ s, ‖a i j‖ * ‖x j‖²`. -/
private theorem schurInf_finset_cs_le {a : ℕ → ℕ → 𝕜} {R : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R) (s : Finset ℕ) (x : ℕ → 𝕜) (i : ℕ) :
    (∑ j ∈ s, ‖a i j‖ * ‖x j‖) ^ 2 ≤ R * ∑ j ∈ s, ‖a i j‖ * ‖x j‖ ^ 2 := by
  have hrow_s : ∑ j ∈ s, ‖a i j‖ ≤ R :=
    le_trans ((hrow i).sum_le_tsum _ (fun j _ => norm_nonneg _)) (hrow_le i)
  exact (schurInf_finset_cs s x i).trans (mul_le_mul_of_nonneg_right hrow_s (by positivity))

/-- Summability of the row series of absolute values. Only row summability is needed; no
bound on the row sums. -/
theorem summable_schurInf_norm {a : ℕ → ℕ → 𝕜}
    (hrow : ∀ i, Summable fun j => ‖a i j‖) (x : ℓ²(ℕ, 𝕜)) (i : ℕ) :
    Summable fun j => ‖a i j‖ * ‖x j‖ := by
  refine Summable.of_nonneg_of_le (f := fun j => ‖a i j‖ * ‖x‖) (fun j => by positivity)
    (fun j => mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x j) (norm_nonneg _))
    ((hrow i).mul_right _)

/-- Summability of the row series defining one coordinate of the operator. Only row
summability is needed; no bound on the row sums. -/
theorem summable_schurInf_coord {a : ℕ → ℕ → 𝕜}
    (hrow : ∀ i, Summable fun j => ‖a i j‖) (x : ℓ²(ℕ, 𝕜)) (i : ℕ) :
    Summable fun j => a i j * x j := by
  apply Summable.of_norm_bounded (summable_schurInf_norm hrow x i)
  intro j
  rw [norm_mul]

/-- The per-row estimate: `‖(T x) i‖² ≤ R * ∑' j, ‖a i j‖ * ‖x j‖²`. -/
theorem schurInf_pointwise_sq_le {a : ℕ → ℕ → 𝕜} {R : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R) (x : ℓ²(ℕ, 𝕜)) (i : ℕ) :
    ‖∑' j, a i j * x j‖ ^ 2 ≤ R * ∑' j, ‖a i j‖ * ‖x j‖ ^ 2 := by
  have hnorm : ‖∑' j, a i j * x j‖ ≤ ∑' j, ‖a i j‖ * ‖x j‖ :=
    tsum_of_norm_bounded (summable_schurInf_norm hrow x i).hasSum fun j => (norm_mul _ _).le
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans <|
    le_of_tendsto_of_tendsto' ((summable_schurInf_norm hrow x i).hasSum.pow 2)
      ((summable_schurInf_weighted hrow x i).hasSum.const_mul R)
      fun s => schurInf_finset_cs_le hrow hrow_le s x i

/-- Let `𝕜` be an `RCLike` field. If every column of `a` is summable in norm with
`∑' i, ‖a i j‖ ≤ C`, then for every `x ∈ ℓ²(ℕ, 𝕜)` the family `‖a i j‖ * ‖x j‖²` is summable
over all pairs `(i, j)`. -/
private theorem summable_schurInf_weighted_prod {a : ℕ → ℕ → 𝕜} {C : ℝ}
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (x : ℓ²(ℕ, 𝕜)) :
    Summable (Function.uncurry fun i j => ‖a i j‖ * ‖x j‖ ^ 2) := by
  have h : Summable fun p : ℕ × ℕ => ‖a p.2 p.1‖ * ‖x p.1‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun p => by positivity).mpr
      ⟨fun j => (hcol j).mul_right (‖x j‖ ^ 2), ?_⟩
    simp only [tsum_mul_right]
    exact summable_of_sum_le (fun j => by positivity)
      (sum_mul_norm_sq_le (schurInf_nonneg_of_row (a := fun i j => a j i) hcol_le) hcol_le x)
  exact h.prod_symm

/-- Summability of the double weighted series `∑' i, ∑' j, ‖a i j‖ * ‖x j‖²`. Only the column
conditions are needed; the row conditions of Schur's test are not. -/
theorem summable_schurInf_weighted_tsum {a : ℕ → ℕ → 𝕜} {C : ℝ}
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (x : ℓ²(ℕ, 𝕜)) :
    Summable fun i => ∑' j, ‖a i j‖ * ‖x j‖ ^ 2 := by
  exact (summable_schurInf_weighted_prod hcol hcol_le x).prod

/-- The double weighted series is bounded by `C * ‖x‖²`, via the `tsum` interchange. Only the
column conditions are needed; the row conditions of Schur's test are not. -/
theorem schurInf_tsum_weighted_le {a : ℕ → ℕ → 𝕜} {C : ℝ}
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (x : ℓ²(ℕ, 𝕜)) :
    ∑' i, ∑' j, ‖a i j‖ * ‖x j‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  rw [← (summable_schurInf_weighted_prod hcol hcol_le x).tsum_comm]
  simp only [tsum_mul_right]
  exact Real.tsum_le_of_sum_le (fun j => by positivity)
    (sum_mul_norm_sq_le (schurInf_nonneg_of_row (a := fun i j => a j i) hcol_le) hcol_le x)

/-- Summability of the squared coordinates of a Schur image. -/
theorem summable_schurInf_coordSq {a : ℕ → ℕ → 𝕜} {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (x : ℓ²(ℕ, 𝕜)) :
    Summable fun i => ‖∑' j, a i j * x j‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (f := fun i => R * ∑' j, ‖a i j‖ * ‖x j‖ ^ 2)
    (fun i => by positivity) (fun i => ?_) ?_
  · exact schurInf_pointwise_sq_le hrow hrow_le x i
  · exact (summable_schurInf_weighted_tsum hcol hcol_le x).mul_left R

/-- The coordinates of a Schur image are in `ℓ²`. -/
theorem memℓp_schurInfCoord {a : ℕ → ℕ → 𝕜} {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (x : ℓ²(ℕ, 𝕜)) :
    Memℓp (fun i => ∑' j, a i j * x j) 2 :=
  MathlibExt.Analysis.InnerProductSpace.HilbertSchmidt.memℓp_of_summable_norm_sq
    (summable_schurInf_coordSq hrow hrow_le hcol hcol_le x)

/-- The Schur operator of a matrix, as a linear map. -/
noncomputable def schurInfLinMap (a : ℕ → ℕ → 𝕜) {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) :
    ℓ²(ℕ, 𝕜) →ₗ[𝕜] ℓ²(ℕ, 𝕜) where
  toFun x := ⟨fun i => ∑' j, a i j * x j, memℓp_schurInfCoord hrow hrow_le hcol hcol_le x⟩
  map_add' x y := by
    apply lp.ext
    funext i
    show (∑' j, a i j * (x + y) j) = (∑' j, a i j * x j) + (∑' j, a i j * y j)
    rw [← (summable_schurInf_coord hrow x i).tsum_add
      (summable_schurInf_coord hrow y i)]
    refine tsum_congr (fun j => ?_)
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    apply lp.ext
    funext i
    show (∑' j, a i j * (c • x) j) = c * (∑' j, a i j * x j)
    rw [← tsum_mul_left]
    refine tsum_congr (fun j => ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Pointwise action of the Schur linear map. -/
theorem schurInfLinMap_apply (a : ℕ → ℕ → 𝕜) {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (x : ℓ²(ℕ, 𝕜)) (i : ℕ) :
    schurInfLinMap a hrow hrow_le hcol hcol_le x i = ∑' j, a i j * x j :=
  rfl

/-- The Schur operator is bounded by `√(R * C)`. -/
theorem norm_schurInfLinMap_le (a : ℕ → ℕ → 𝕜) {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (x : ℓ²(ℕ, 𝕜)) :
    ‖schurInfLinMap a hrow hrow_le hcol hcol_le x‖ ≤ Real.sqrt (R * C) * ‖x‖ := by
  have hR : 0 ≤ R := schurInf_nonneg_of_row hrow_le
  have hC : 0 ≤ C := schurInf_nonneg_of_row (a := fun i j => a j i) hcol_le
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (mul_nonneg hR hC),
    mul_assoc]
  calc ‖schurInfLinMap a hrow hrow_le hcol hcol_le x‖ ^ 2
      = ∑' i, ‖∑' j, a i j * x j‖ ^ 2 :=
        MathlibExt.Analysis.InnerProductSpace.HilbertSchmidt.norm_sq_lp_eq_tsum _
    _ ≤ ∑' i, R * (∑' j, ‖a i j‖ * ‖x j‖ ^ 2) :=
        Summable.tsum_le_tsum (fun i => schurInf_pointwise_sq_le hrow hrow_le x i)
          (summable_schurInf_coordSq hrow hrow_le hcol hcol_le x)
          ((summable_schurInf_weighted_tsum hcol hcol_le x).mul_left R)
    _ = R * (∑' i, ∑' j, ‖a i j‖ * ‖x j‖ ^ 2) := tsum_mul_left
    _ ≤ R * (C * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (schurInf_tsum_weighted_le hcol hcol_le x) hR

/-- The Schur operator of a matrix, as a bounded operator on `ℓ²(ℕ, 𝕜)`. -/
noncomputable def schurInfOperator (a : ℕ → ℕ → 𝕜) {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) :
    ℓ²(ℕ, 𝕜) →L[𝕜] ℓ²(ℕ, 𝕜) :=
  (schurInfLinMap a hrow hrow_le hcol hcol_le).mkContinuous
    (Real.sqrt (R * C)) (norm_schurInfLinMap_le a hrow hrow_le hcol hcol_le)

/-- Pointwise action of the Schur operator. -/
theorem schurInfOperator_apply (a : ℕ → ℕ → 𝕜) {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (x : ℓ²(ℕ, 𝕜)) (i : ℕ) :
    schurInfOperator a hrow hrow_le hcol hcol_le x i = ∑' j, a i j * x j :=
  rfl

/-- **Schur's test**: the operator norm is at most `√(R * C)`. -/
theorem norm_schurInfOperator_le (a : ℕ → ℕ → 𝕜) {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) :
    ‖schurInfOperator a hrow hrow_le hcol hcol_le‖ ≤ Real.sqrt (R * C) :=
  ContinuousLinearMap.opNorm_le_bound _
    (Real.sqrt_nonneg _) (norm_schurInfLinMap_le a hrow hrow_le hcol hcol_le)

/-- The single-bound form: if all row and column sums are at most `B`,
then the operator norm is at most `B`. (`0 ≤ B` follows from the row bound.) -/
theorem norm_schurInfOperator_le_of_le (a : ℕ → ℕ → 𝕜) {B : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ B)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ B) :
    ‖schurInfOperator a hrow hrow_le hcol hcol_le‖ ≤ B := by
  have hB : 0 ≤ B := schurInf_nonneg_of_row hrow_le
  have h := norm_schurInfOperator_le a hrow hrow_le hcol hcol_le
  rwa [Real.sqrt_mul_self hB] at h

/-- The Schur operator depends only on the matrix, not on the bounds or proofs. -/
theorem schurInfOperator_congr {a b : ℕ → ℕ → 𝕜} {R C R' C' : ℝ} (h : a = b)
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C)
    (hrow' : ∀ i, Summable fun j => ‖b i j‖)
    (hrow_le' : ∀ i, ∑' j, ‖b i j‖ ≤ R')
    (hcol' : ∀ j, Summable fun i => ‖b i j‖)
    (hcol_le' : ∀ j, ∑' i, ‖b i j‖ ≤ C') :
    schurInfOperator a hrow hrow_le hcol hcol_le =
      schurInfOperator b hrow' hrow_le' hcol' hcol_le' := by
  subst h
  rfl

/-- A finite partial sum of the weighted series, grouped by the first index. -/
theorem sum_finset_schurInf_weighted_fst_le {a : ℕ → ℕ → 𝕜} {R : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R) (x : ℓ²(ℕ, 𝕜)) (S : Finset (ℕ × ℕ)) :
    ∑ p ∈ S, ‖a p.1 p.2‖ * ‖x p.1‖ ^ 2 ≤ R * ‖x‖ ^ 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product
    fun p _ _ => by positivity).trans ?_
  simpa only [Finset.sum_product, Finset.sum_mul] using
    sum_mul_norm_sq_le (schurInf_nonneg_of_row hrow_le) (fun i => ((hrow i).sum_le_tsum
      (S.image Prod.snd) fun _ _ => norm_nonneg _).trans (hrow_le i)) x (S.image Prod.fst)

/-- A finite partial sum of the weighted series, grouped by the second index. -/
theorem sum_finset_schurInf_weighted_snd_le {a : ℕ → ℕ → 𝕜} {C : ℝ}
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (v : ℓ²(ℕ, 𝕜)) (S : Finset (ℕ × ℕ)) :
    ∑ p ∈ S, ‖a p.1 p.2‖ * ‖v p.2‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  simpa [Finset.sum_image Prod.swap_injective.injOn] using
    sum_finset_schurInf_weighted_fst_le (a := fun i j => a j i) hcol hcol_le v (S.image Prod.swap)

/-- Product summability for the bilinear form of a Schur matrix. -/
theorem summable_schurInf_prod {a : ℕ → ℕ → 𝕜} {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (x v : ℓ²(ℕ, 𝕜)) :
    Summable fun p : ℕ × ℕ => ‖a p.1 p.2‖ * ‖x p.1‖ * ‖v p.2‖ := by
  have hR : 0 ≤ R := schurInf_nonneg_of_row hrow_le
  have hC : 0 ≤ C := schurInf_nonneg_of_row (a := fun i j => a j i) hcol_le
  refine summable_of_sum_le (c := Real.sqrt (R * C) * ‖x‖ * ‖v‖)
    (fun p => by positivity) (fun S => ?_)
  have hcs : (∑ p ∈ S, ‖a p.1 p.2‖ * ‖x p.1‖ * ‖v p.2‖) ^ 2 ≤
      (∑ p ∈ S, ‖a p.1 p.2‖ * ‖x p.1‖ ^ 2) * (∑ p ∈ S, ‖a p.1 p.2‖ * ‖v p.2‖ ^ 2) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun p _ => by positivity)
      (fun p _ => by positivity) (fun p _ => le_of_eq ?_)
    ring
  have hb1 := sum_finset_schurInf_weighted_fst_le hrow hrow_le x S
  have hb2 := sum_finset_schurInf_weighted_snd_le hcol hcol_le v S
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  refine (hcs.trans (mul_le_mul hb1 hb2 (by positivity) (by positivity))).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hR hC)]
  ring

/-- Row summability for the conjugate-transpose matrix. -/
theorem summable_schurInf_transposeStar_row {a : ℕ → ℕ → 𝕜}
    (hcol : ∀ j, Summable fun i => ‖a i j‖) (i : ℕ) :
    Summable fun j => ‖star (a j i)‖ :=
  (hcol i).congr fun _ => (norm_star _).symm

/-- Row bounds for the conjugate-transpose matrix. -/
theorem schurInf_transposeStar_row_le {a : ℕ → ℕ → 𝕜} {C : ℝ}
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) (i : ℕ) :
    ∑' j, ‖star (a j i)‖ ≤ C := by
  rw [tsum_congr fun j => norm_star (a j i)]
  exact hcol_le i

/-- Column summability for the conjugate-transpose matrix. -/
theorem summable_schurInf_transposeStar_col {a : ℕ → ℕ → 𝕜}
    (hrow : ∀ i, Summable fun j => ‖a i j‖) (j : ℕ) :
    Summable fun i => ‖star (a j i)‖ :=
  (hrow j).congr fun _ => (norm_star _).symm

/-- Column bounds for the conjugate-transpose matrix. -/
theorem schurInf_transposeStar_col_le {a : ℕ → ℕ → 𝕜} {R : ℝ}
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R) (j : ℕ) :
    ∑' i, ‖star (a j i)‖ ≤ R := by
  rw [tsum_congr fun i => norm_star (a j i)]
  exact hrow_le j

/-- **Schur's test, adjoint form**: the adjoint of a Schur operator is the
Schur operator of the conjugate-transpose matrix. -/
theorem adjoint_schurInfOperator (a : ℕ → ℕ → 𝕜) {R C : ℝ}
    (hrow : ∀ i, Summable fun j => ‖a i j‖)
    (hrow_le : ∀ i, ∑' j, ‖a i j‖ ≤ R)
    (hcol : ∀ j, Summable fun i => ‖a i j‖)
    (hcol_le : ∀ j, ∑' i, ‖a i j‖ ≤ C) :
    (schurInfOperator a hrow hrow_le hcol hcol_le)† =
      schurInfOperator (fun i j => star (a j i))
        (summable_schurInf_transposeStar_row hcol)
        (schurInf_transposeStar_row_le hcol_le)
        (summable_schurInf_transposeStar_col hrow)
        (schurInf_transposeStar_col_le hrow_le) := by
  ext x i
  have h := lp.inner_single_left (𝕜 := 𝕜) (G := fun _ => 𝕜) i (1 : 𝕜)
    (((schurInfOperator a hrow hrow_le hcol hcol_le)†) x)
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, RCLike.inner_apply, map_one,
    mul_one] at h
  rw [← h, schurInfOperator_apply]
  refine tsum_congr fun j => ?_
  rw [schurInfOperator_apply, tsum_eq_single i fun k hk => by simp [hk], RCLike.inner_apply]
  simp [mul_comm]

end MathlibExt.Analysis.FunctionalAnalysis.SchurTestInfinite
