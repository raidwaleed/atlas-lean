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
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import MathlibExt.Analysis.InnerProductSpace.LpShiftOperator

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import MathlibExt.Analysis.InnerProductSpace.ShiftFredholmIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.InnerProductSpace.HilbertSchmidt

/-!
# Toeplitz operators on `ℓ²(ℕ, 𝕜)` with absolutely summable symbol

A Toeplitz operator on `ℓ²(ℕ, 𝕜)` is the operator whose matrix is constant on
diagonals: for a symbol `a : ℤ → 𝕜`,
`(Tₐ x)ᵢ = ∑'ⱼ, a (i - j) * x j`.
The classical instance is the unilateral shift (symbol `δ₁`), and the
backward shift is the symbol `δ₋₁`. Here we treat the cleanly bounded case
of an absolutely summable symbol:

* `toeplitzSlice k` is the `k`-th diagonal slice: for `k ≥ 0` it is the
  `k`-fold forward shift, for `k < 0` it is the `(-k)`-fold backward shift.
  It has norm at most `1`, and its adjoint is the slice at `-k`.
* `toeplitzOperator a ha` is `∑' k, a k • toeplitzSlice k`, a norm-convergent
  series when `a` is absolutely summable (`∑' k, ‖a k‖ < ∞`).
* Boundedness: `‖Tₐ‖ ≤ ∑' k, ‖a k‖`, from the triangle inequality.
* Adjoint: `(Tₐ)† = T_{a*}`, where `a* k = star (a (-k))`, since
  `(toeplitzSlice k)† = toeplitzSlice (-k)`.
* Self-adjointness: `Tₐ` is self-adjoint iff `star (a (-k)) = a k` for all `k`.
* Compactness: `Tₐ` is compact iff `a = 0`. A nonzero symbol gives a
  non-compact operator: the images `Tₐ eₙ` of the standard basis vectors
  have a coordinate `a k₀ ≠ 0` and converge coordinatewise to `0`, so no
  subsequence can converge in norm. Hankel operators with an absolutely
  summable symbol are compact.
* Delta symbols: `‖T_{δ_m • c}‖ = ‖c‖` for every `m : ℤ`.

This is a companion to the Hilbert-space / compact-operator material of
`v1/Atlas/IntroductionToFunctionalAnalysis/code/SpectralTheory.lean`. It is
not one of the 72 v1 targets. The existing matrix API in
`MathlibExt/LinearAlgebra/Matrix/LowerToeplitz.lean` defines the infinite
lower-triangular matrix `Matrix.lowerToeplitz : (ℕ → R) → Matrix ℕ ℕ R`.
The bounded Toeplitz-operator API on `ℓ²` developed here is absent from
the pinned Mathlib and base MathlibExt: this file constructs operators
from absolutely summable symbols on `ℤ`, with diagonal slices, the
adjoint symbol, and the compact-iff-zero dichotomy.

## Main declarations

* `toeplitzSlice k` : the `k`-th diagonal slice, as a bounded operator.
* `toeplitzOperator a ha` : the Toeplitz operator with symbol `a`.
* `toeplitzOperator_apply` : `(Tₐ x) i = ∑' j, a (i - j) * x j`.
* `norm_toeplitzOperator_le` : `‖Tₐ‖ ≤ ∑' k, ‖a k‖`.
* `adjoint_toeplitzOperator` : `(Tₐ)† = T_{a*}`.
* `isSelfAdjoint_toeplitzOperator_iff` : self-adjointness iff `star (a (-k)) = a k`.
* `isCompactOperator_toeplitzOperator_iff` : compactness iff `a = 0`.
* `norm_toeplitzOperator_delta` : `‖T_{δ_m • c}‖ = ‖c‖`.
-/

open MathlibExt.Analysis.InnerProductSpace.HilbertSchmidt (memℓp_of_summable_norm_sq
  norm_sq_lp_eq_tsum summable_norm_sq_of_memℓp)

@[expose] public section

open Filter Topology Set
open scoped _root_.lp ENNReal BigOperators InnerProductSpace InnerProduct

namespace MathlibExt.Analysis.InnerProductSpace.ToeplitzOperator

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `k`-th diagonal slice function: shift coordinates by `k`, killing
the coordinates that fall off the end. For `k ≥ 0` this is the `k`-fold
forward shift; for `k < 0` it is the `(-k)`-fold backward shift. -/
def toeplitzSliceFun (k : ℤ) (x : ℕ → 𝕜) (i : ℕ) : 𝕜 :=
  if k ≤ (i : ℤ) then x (((i : ℤ) - k).toNat) else 0

@[simp] theorem toeplitzSliceFun_apply (k : ℤ) (x : ℕ → 𝕜) (i : ℕ) :
    toeplitzSliceFun k x i = if k ≤ (i : ℤ) then x (((i : ℤ) - k).toNat) else 0 := rfl

/-- A slice vanishes off its range. -/
private theorem toeplitzSliceFun_eq_zero_of_not_le {k : ℤ} {x : ℕ → 𝕜} {i : ℕ}
    (h : ¬ k ≤ (i : ℤ)) : toeplitzSliceFun k x i = 0 := by
  simp [toeplitzSliceFun_apply, h]

/-- For `k ≥ 0`, the slice at `j + k` picks out coordinate `j`. -/
private theorem toeplitzSliceFun_add_of_nonneg {k : ℤ} (hk : 0 ≤ k) (x : ℕ → 𝕜) (j : ℕ) :
    toeplitzSliceFun k x (j + k.toNat) = x j := by
  rw [toeplitzSliceFun_apply, ite_eq_left (by omega)]
  congr 1
  omega

/-- For `k ≤ 0`, the slice is a plain index shift by `(-k)`. -/
private theorem toeplitzSliceFun_of_nonpos {k : ℤ} (hk : k ≤ 0) (x : ℕ → 𝕜) (i : ℕ) :
    toeplitzSliceFun k x i = x (i + (-k).toNat) := by
  rw [toeplitzSliceFun_apply, ite_eq_left (by omega)]
  congr 1
  omega

private theorem toeplitzSliceFun_eq_zero_of_not_mem_range {k : ℤ} {x : ℕ → 𝕜} {i : ℕ}
    (hi : i ∉ Set.range fun j => j + k.toNat) : toeplitzSliceFun k x i = 0 := by
  apply toeplitzSliceFun_eq_zero_of_not_le
  intro hle
  exact hi ⟨i - k.toNat, Nat.sub_add_cancel (by omega)⟩

/-- A forward slice preserves the sum of the squared coordinate norms. -/
private theorem toeplitz_hasSum_normSq_sliceFun_of_nonneg {k : ℤ} (hk : 0 ≤ k) (x : ℓ²(ℕ, 𝕜)) :
    HasSum (fun i => ‖toeplitzSliceFun k (x : ℕ → 𝕜) i‖ ^ 2) (‖x‖ ^ 2) := by
  apply (Function.Injective.hasSum_iff (g := fun j => j + k.toNat)
    (fun _ _ => Nat.add_right_cancel) ?_).mp
  · rw [norm_sq_lp_eq_tsum x]
    simpa only [Function.comp_def, toeplitzSliceFun_add_of_nonneg hk] using
      (summable_norm_sq_of_memℓp (lp.memℓp x)).hasSum
  · intro i hi
    rw [toeplitzSliceFun_eq_zero_of_not_mem_range hi]
    simp

/-- Summability of the squared norms of a sliced sequence. -/
private theorem toeplitz_summable_normSq_sliceFun {k : ℤ} {x : ℓ²(ℕ, 𝕜)} :
    Summable fun i => ‖toeplitzSliceFun k (x : ℕ → 𝕜) i‖ ^ 2 := by
  by_cases hk : 0 ≤ k
  · exact (toeplitz_hasSum_normSq_sliceFun_of_nonneg hk x).summable
  · simp_rw [toeplitzSliceFun_of_nonpos (le_of_not_ge hk)]
    exact (summable_nat_add_iff ((-k).toNat)).mpr
      (summable_norm_sq_of_memℓp (lp.memℓp x))

/-- The `ℓ²` norm of a sliced sequence is at most the norm of the original. -/
private theorem toeplitz_tsum_normSq_slice_le {k : ℤ} (x : ℓ²(ℕ, 𝕜)) :
    ∑' i, ‖toeplitzSliceFun k (x : ℕ → 𝕜) i‖ ^ 2 ≤ ∑' i, ‖(x : ℕ → 𝕜) i‖ ^ 2 := by
  by_cases hk : 0 ≤ k
  · rw [(toeplitz_hasSum_normSq_sliceFun_of_nonneg hk x).tsum_eq, norm_sq_lp_eq_tsum]
  · simp_rw [toeplitzSliceFun_of_nonpos (le_of_not_ge hk)]
    rw [← (summable_norm_sq_of_memℓp (lp.memℓp x)).sum_add_tsum_nat_add (-k).toNat]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity)

/-- The slice of an `ℓ²` sequence is in `ℓ²`. -/
theorem toeplitz_memℓp_sliceFun {k : ℤ} {x : ℓ²(ℕ, 𝕜)} :
    Memℓp (toeplitzSliceFun k (x : ℕ → 𝕜)) 2 :=
  memℓp_of_summable_norm_sq toeplitz_summable_normSq_sliceFun

/-- The `k`-th diagonal slice as a linear map. -/
noncomputable def toeplitzSliceLinMap (k : ℤ) : ℓ²(ℕ, 𝕜) →ₗ[𝕜] ℓ²(ℕ, 𝕜) where
  toFun x := ⟨toeplitzSliceFun k (x : ℕ → 𝕜), toeplitz_memℓp_sliceFun⟩
  map_add' x y := by
    apply lp.ext
    funext i
    simp only [lp.coe_mk, FunLike.coe_add, Pi.add_apply, toeplitzSliceFun_apply]
    split_ifs with hi <;> simp
  map_smul' c x := by
    apply lp.ext
    funext i
    simp only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toeplitzSliceFun_apply,
      RingHom.id_apply]
    split_ifs with hi <;> simp

/-- Pointwise action of the slice linear map. -/
theorem toeplitzSliceLinMap_apply (k : ℤ) (x : ℓ²(ℕ, 𝕜)) (i : ℕ) :
    toeplitzSliceLinMap k x i = toeplitzSliceFun k (x : ℕ → 𝕜) i := rfl

/-- A slice does not increase norms. -/
theorem norm_toeplitzSliceLinMap_apply_le (k : ℤ) (x : ℓ²(ℕ, 𝕜)) :
    ‖toeplitzSliceLinMap k x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_lp_eq_tsum, norm_sq_lp_eq_tsum]
  exact toeplitz_tsum_normSq_slice_le x

/-- The `k`-th diagonal slice as a bounded operator. -/
noncomputable def toeplitzSlice (k : ℤ) : ℓ²(ℕ, 𝕜) →L[𝕜] ℓ²(ℕ, 𝕜) :=
  (toeplitzSliceLinMap k).mkContinuous 1 (fun x => by
    rw [one_mul]
    exact norm_toeplitzSliceLinMap_apply_le k x)

/-- Pointwise action of the slice operator. -/
theorem toeplitzSlice_apply (k : ℤ) (x : ℓ²(ℕ, 𝕜)) (i : ℕ) :
    toeplitzSlice k x i = toeplitzSliceFun k (x : ℕ → 𝕜) i := rfl

/-- Every nonnegative Toeplitz slice is the corresponding power of the
canonical unilateral shift, and every negative slice is the corresponding
power of the canonical backward shift. -/
theorem toeplitzSlice_eq_shiftCLM_pow_or_backwardCLM_pow (k : ℤ) :
    toeplitzSlice (𝕜 := 𝕜) k = if 0 ≤ k then
      LpShiftOperator.shiftCLM ^ k.toNat
    else LpShiftOperator.backwardCLM ^ (-k).toNat := by
  ext x i
  rw [toeplitzSlice_apply]
  split_ifs with hk
  · rw [ShiftFredholmIndex.shiftCLM_pow_apply, toeplitzSliceFun_apply]
    rcases lt_or_ge i k.toNat with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h.not_gt, ite_eq_left (by omega),
        show ((i : ℤ) - k).toNat = i - k.toNat by omega]
  · rw [ShiftFredholmIndex.backwardCLM_pow_apply]
    exact toeplitzSliceFun_of_nonpos (not_le.1 hk).le _ _

/-- The operator norm of a slice is at most `1`. -/
theorem norm_toeplitzSlice_le (k : ℤ) : ‖toeplitzSlice (𝕜 := 𝕜) k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem toeplitzSlice_inner_symm_of_nonneg {k : ℤ} (hk : 0 ≤ k) (x y : ℓ²(ℕ, 𝕜)) :
    ⟪toeplitzSlice k x, y⟫_𝕜 = ⟪x, toeplitzSlice (-k) y⟫_𝕜 := by
  have hinj : Function.Injective (fun j => j + k.toNat) := fun _ _ => Nat.add_right_cancel
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← hinj.tsum_eq fun i hi => ?_]
  · refine tsum_congr fun j => ?_
    rw [toeplitzSlice_apply, toeplitzSliceFun_add_of_nonneg hk,
      toeplitzSlice_apply, toeplitzSliceFun_of_nonpos (neg_nonpos.mpr hk), neg_neg]
  · by_contra h
    apply hi
    simp only [toeplitzSlice_apply, toeplitzSliceFun_eq_zero_of_not_mem_range h, inner_zero_left]

/-- A slice is adjoint to the slice at the negated index: the diagonal
symmetry exchanges the two sides of the inner product. -/
theorem toeplitzSlice_inner_symm (k : ℤ) (x y : ℓ²(ℕ, 𝕜)) :
    ⟪toeplitzSlice k x, y⟫_𝕜 = ⟪x, toeplitzSlice (-k) y⟫_𝕜 := by
  by_cases hk : 0 ≤ k
  · exact toeplitzSlice_inner_symm_of_nonneg hk x y
  · have h := toeplitzSlice_inner_symm_of_nonneg (neg_nonneg.mpr (le_of_not_ge hk)) y x
    simpa only [inner_conj_symm, neg_neg] using congrArg (starRingEnd 𝕜) h.symm

/-- A slice is adjoint to the slice at the negated index. -/
theorem adjoint_toeplitzSlice (k : ℤ) :
    (toeplitzSlice (𝕜 := 𝕜) k)† = toeplitzSlice (𝕜 := 𝕜) (-k) :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => by
    rw [toeplitzSlice_inner_symm (-k), neg_neg]).symm

private theorem norm_smul_toeplitzSlice_le (c : 𝕜) (k : ℤ) :
    ‖c • toeplitzSlice (𝕜 := 𝕜) k‖ ≤ ‖c‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_toeplitzSlice_le k)

/-- The slice operators weighted by `a` are summable in operator norm when
`a` is absolutely summable. -/
theorem toeplitz_summable_slices {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖) :
    Summable fun k => (a k) • toeplitzSlice (𝕜 := 𝕜) k := by
  exact Summable.of_norm_bounded ha fun k => norm_smul_toeplitzSlice_le (a k) k

/-- The Toeplitz operator with symbol `a`. Defined as the norm-convergent
series `∑' k, a k • toeplitzSlice k` over the diagonal slices. -/
noncomputable def toeplitzOperator (a : ℤ → 𝕜) (_ha : Summable fun k => ‖a k‖) :
    ℓ²(ℕ, 𝕜) →L[𝕜] ℓ²(ℕ, 𝕜) :=
  ∑' k, (a k) • toeplitzSlice (𝕜 := 𝕜) k

/-- The Toeplitz operator is the sum of its slices. -/
theorem toeplitz_hasSum_slices {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖) :
    HasSum (fun k => (a k) • toeplitzSlice (𝕜 := 𝕜) k) (toeplitzOperator a ha) :=
  (toeplitz_summable_slices ha).hasSum

-- In a fixed row, distinct columns lie on distinct diagonals.
private theorem toeplitzDiagonal_injective (i : ℕ) :
    Function.Injective fun j : ℕ => (i : ℤ) - j :=
  fun _ _ h => by simpa using h

/-- Pointwise action of the Toeplitz operator:
`(Tₐ x) i = ∑' j, a (i - j) * x j`. -/
theorem toeplitzOperator_apply {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖)
    (x : ℓ²(ℕ, 𝕜)) (i : ℕ) :
    toeplitzOperator a ha x i = ∑' j : ℕ, a ((i : ℤ) - (j : ℤ)) * x j := by
  have hx := (toeplitz_hasSum_slices ha).mapL (ContinuousLinearMap.apply 𝕜 (ℓ²(ℕ, 𝕜)) x)
  have h : HasSum (fun k => a k * toeplitzSliceFun k (x : ℕ → 𝕜) i) (toeplitzOperator a ha x i) :=
    hx.mapL (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 2 i)
  -- Reindex by `j = i - k`: the terms with `k > i` vanish.
  rw [← (((toeplitzDiagonal_injective i).hasSum_iff fun k hk => ?_).2 h).tsum_eq]
  · refine tsum_congr fun j => ?_
    simp [toeplitzSliceFun_apply]
  · have hki : ¬ k ≤ (i : ℤ) := fun hle => hk ⟨((i : ℤ) - k).toNat, by dsimp only; omega⟩
    rw [toeplitzSliceFun_eq_zero_of_not_le hki, mul_zero]

/-- The zero symbol gives the zero operator. -/
theorem toeplitzOperator_zero : toeplitzOperator (0 : ℤ → 𝕜) (by simp) = 0 := by
  exact (tsum_congr fun k => zero_smul 𝕜 (toeplitzSlice (𝕜 := 𝕜) k)).trans tsum_zero

/-- Operator-norm bound: `‖Tₐ‖ ≤ ∑' k, ‖a k‖`. -/
theorem norm_toeplitzOperator_le {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖) :
    ‖toeplitzOperator a ha‖ ≤ ∑' k, ‖a k‖ :=
  (toeplitz_hasSum_slices ha).norm_le_of_bounded ha.hasSum
    (fun k => norm_smul_toeplitzSlice_le (a k) k)

/-- The adjoint symbol: `a* k = star (a (-k))`. -/
def toeplitzAdjointSymbol (a : ℤ → 𝕜) : ℤ → 𝕜 := fun k => star (a (-k))

/-- The adjoint symbol of an absolutely summable symbol is absolutely
summable. -/
theorem summable_norm_toeplitzAdjointSymbol {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖) :
    Summable fun k => ‖toeplitzAdjointSymbol a k‖ := by
  have h := ha.comp_injective (Equiv.neg ℤ).injective
  simpa [toeplitzAdjointSymbol, Function.comp_def, norm_star] using h

/-- Adjoint of a Toeplitz operator: `(Tₐ)† = T_{a*}`. -/
theorem adjoint_toeplitzOperator {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖) :
    (toeplitzOperator (𝕜 := 𝕜) a ha)† =
      toeplitzOperator (toeplitzAdjointSymbol a)
        (summable_norm_toeplitzAdjointSymbol ha) := by
  let adj := ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := ℓ²(ℕ, 𝕜)) (F := ℓ²(ℕ, 𝕜))
  have hAdj := (toeplitz_hasSum_slices ha).map adj adj.continuous
  rw [← hAdj.tsum_eq, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  simp [adj, toeplitzAdjointSymbol, adjoint_toeplitzSlice, map_smulₛₗ]

/-- The Toeplitz operator applied to a standard basis vector. -/
theorem toeplitzOperator_apply_single {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖)
    (j i : ℕ) :
    toeplitzOperator a ha (lp.single 2 j (1 : 𝕜)) i = a ((i : ℤ) - (j : ℤ)) := by
  rw [toeplitzOperator_apply ha,
    tsum_eq_single j (fun j' hj' => by simp [lp.single_apply, hj'])]
  simp [lp.single_apply]

/-- Self-adjointness of a Toeplitz operator iff the symbol satisfies
`star (a (-k)) = a k` for all `k`. -/
theorem isSelfAdjoint_toeplitzOperator_iff {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖) :
    IsSelfAdjoint (toeplitzOperator a ha) ↔ ∀ k : ℤ, star (a (-k)) = a k := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_toeplitzOperator]
  constructor
  · intro h k
    have h1 := congrArg (fun T : ℓ²(ℕ, 𝕜) →L[𝕜] ℓ²(ℕ, 𝕜) =>
      T (lp.single 2 (-k).toNat (1 : 𝕜)) k.toNat) h
    simp only [toeplitzOperator_apply_single] at h1
    rwa [show (k.toNat : ℤ) - (-k).toNat = k by omega] at h1
  · intro h
    congr 1
    exact funext h

/-- A Toeplitz operator with a `star`-fixed adjoint symbol is self-adjoint. -/
theorem isSelfAdjoint_toeplitzOperator_of_forall_star {a : ℤ → 𝕜}
    (ha : Summable fun k => ‖a k‖) (hstar : ∀ k, star (a (-k)) = a k) :
    IsSelfAdjoint (toeplitzOperator a ha) :=
  (isSelfAdjoint_toeplitzOperator_iff ha).mpr hstar

/-- A symbol is `a (i - n) → 0` as `n → ∞`, for fixed `i`: the symbol
vanishes along the cofinite filter. -/
private theorem tendsto_toeplitzSymbol_sub_nat {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖)
    (i : ℕ) :
    Tendsto (fun n : ℕ => a ((i : ℤ) - (n : ℤ))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact ha.tendsto_cofinite_zero.comp
    ((toeplitzDiagonal_injective i).tendsto_cofinite.mono_left atTop_le_cofinite)

/-- A Toeplitz operator with a nonzero symbol is not compact: the images
of the standard basis vectors converge coordinatewise to `0` but keep a
nonzero coordinate. -/
theorem not_isCompactOperator_toeplitzOperator_of_ne {a : ℤ → 𝕜}
    (ha : Summable fun k => ‖a k‖) {k₀ : ℤ} (hk₀ : a k₀ ≠ 0) :
    ¬ IsCompactOperator (toeplitzOperator a ha) := by
  intro hcomp
  obtain ⟨K, hK, hsub⟩ :=
    hcomp.image_subset_compact_of_bounded
      (Metric.isBounded_closedBall (x := (0 : ℓ²(ℕ, 𝕜))) (r := 1))
  obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n : ℕ =>
    hsub ⟨lp.single 2 n (1 : 𝕜), by
      simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)], rfl⟩
  have hy0 : y = 0 := by
    ext i
    refine tendsto_nhds_unique
      (((lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 2 i).continuous.tendsto y).comp hlim) ?_
    exact ((tendsto_toeplitzSymbol_sub_nat ha i).comp hφ.tendsto_atTop).congr fun n =>
      (toeplitzOperator_apply_single ha (φ n) i).symm
  refine hk₀ (norm_le_zero_iff.1 ?_)
  rw [← norm_zero (E := ℓ²(ℕ, 𝕜)), ← hy0]
  refine ge_of_tendsto hlim.norm ?_
  -- The coordinate `i = k₀ + φ n` of `T e_{φ n}` is `a k₀`.
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (-k₀).toNat] with n hn
  have h := lp.norm_apply_le_norm (by norm_num)
    (toeplitzOperator a ha (lp.single 2 (φ n) (1 : 𝕜))) (k₀ + (φ n : ℤ)).toNat
  rwa [toeplitzOperator_apply_single,
    show ((k₀ + (φ n : ℤ)).toNat : ℤ) - (φ n : ℤ) = k₀ by omega] at h

/-- A Toeplitz operator is compact iff its symbol is zero. -/
theorem isCompactOperator_toeplitzOperator_iff {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖) :
    IsCompactOperator (toeplitzOperator a ha) ↔ a = 0 := by
  refine ⟨fun h => funext fun k => by_contra fun hk =>
    not_isCompactOperator_toeplitzOperator_of_ne ha hk h, ?_⟩
  rintro rfl
  rw [toeplitzOperator_zero]
  exact isCompactOperator_zero

/-- The delta symbol at `m` with value `c`. -/
def toeplitzDelta (m : ℤ) (c : 𝕜) : ℤ → 𝕜 := fun k => if k = m then c else 0

/-- A delta symbol is absolutely summable. -/
theorem summable_norm_toeplitzDelta (m : ℤ) (c : 𝕜) :
    Summable fun k => ‖toeplitzDelta m c k‖ := by
  refine summable_of_ne_finset_zero (s := {m}) ?_
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [toeplitzDelta, hk]

/-- A Toeplitz operator with a delta symbol is the corresponding scalar
multiple of its diagonal slice. -/
theorem toeplitzOperator_delta_eq_smul_slice (m : ℤ) (c : 𝕜) :
    toeplitzOperator (toeplitzDelta m c) (summable_norm_toeplitzDelta m c) =
      c • toeplitzSlice (𝕜 := 𝕜) m := by
  rw [toeplitzOperator, tsum_eq_single m fun k hk => by
    rw [toeplitzDelta, ite_eq_right hk]
    exact zero_smul 𝕜 (toeplitzSlice (𝕜 := 𝕜) k)]
  simp [toeplitzDelta]

/-- The `ℓ¹` norm of a delta symbol is `‖c‖`. -/
theorem tsum_norm_toeplitzDelta (m : ℤ) (c : 𝕜) :
    ∑' k, ‖toeplitzDelta m c k‖ = ‖c‖ := by
  rw [tsum_eq_single m fun k hk => by simp [toeplitzDelta, hk]]
  simp [toeplitzDelta]

/-- The operator norm bounds the norm of each value of the symbol. -/
private theorem norm_toeplitzSymbol_le {a : ℤ → 𝕜} (ha : Summable fun k => ‖a k‖) (m : ℤ) :
    ‖a m‖ ≤ ‖toeplitzOperator a ha‖ := by
  have hidx : (m.toNat : ℤ) - ((-m).toNat : ℤ) = m := by omega
  calc
    ‖a m‖ = ‖toeplitzOperator a ha (lp.single 2 (-m).toNat (1 : 𝕜)) m.toNat‖ := by
      rw [toeplitzOperator_apply_single, hidx]
    _ ≤ ‖toeplitzOperator a ha (lp.single 2 (-m).toNat (1 : 𝕜))‖ :=
      lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖toeplitzOperator a ha‖ := by
      have h := (toeplitzOperator a ha).le_opNorm (lp.single 2 (-m).toNat (1 : 𝕜))
      rwa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one] at h

/-- The operator norm of a Toeplitz operator with a delta symbol is `‖c‖`. -/
theorem norm_toeplitzOperator_delta (m : ℤ) (c : 𝕜) :
    ‖toeplitzOperator (toeplitzDelta m c) (summable_norm_toeplitzDelta m c)‖ = ‖c‖ := by
  apply le_antisymm
  · calc ‖toeplitzOperator (toeplitzDelta m c) (summable_norm_toeplitzDelta m c)‖
        ≤ ∑' k, ‖toeplitzDelta m c k‖ := norm_toeplitzOperator_le _
      _ = ‖c‖ := tsum_norm_toeplitzDelta m c
  · simpa [toeplitzDelta] using norm_toeplitzSymbol_le (summable_norm_toeplitzDelta m c) m

end MathlibExt.Analysis.InnerProductSpace.ToeplitzOperator
