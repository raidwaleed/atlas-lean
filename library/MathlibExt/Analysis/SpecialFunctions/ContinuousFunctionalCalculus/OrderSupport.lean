/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-!
# Positive order gives actual convergent C-star sandwiches

For positive a≤b, the inverse square root of b+ε followed by the square
root of a is an actual comparison witness. The existing C-star order
criterion bounds its norm by one. Conjugation through b+ε has exact value
a, so the sandwich error is ε times the positive square of the witness
and has norm at most ε. No representation, factorization certificate or
nontriviality hypothesis is supplied.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter
open scoped CStarAlgebra Topology

namespace CFC

private noncomputable def orderShift (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem orderShift_pos (n : ℕ) : 0 < orderShift n :=
  div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)

private theorem orderShift_tendsto : Tendsto orderShift atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The actual shifted inverse-root witness for positive order comparison. -/
noncomputable def orderSandwichSequence
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a b : A) (n : ℕ) : A :=
  (b + algebraMap ℝ A (1 / ((n : ℝ) + 1))) ^ (-(1 / 2) : ℝ) * sqrt a

private theorem orderSandwichSequence_regularized_pos
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {b : A} (hb : 0 ≤ b) (n : ℕ) : IsStrictlyPositive (b + algebraMap ℝ A (orderShift n)) :=
  IsStrictlyPositive.nonneg_add hb (isStrictlyPositive_algebraMap (orderShift_pos n))

/-- Each shifted inverse-root witness for `0 ≤ a ≤ b` is contractive. -/
theorem norm_orderSandwichSequence_le_one
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a b : A) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    ‖orderSandwichSequence a b n‖ ≤ 1 := by
  let c : A := b + algebraMap ℝ A (orderShift n)
  have hc : IsStrictlyPositive c := orderSandwichSequence_regularized_pos (ha.trans hab) n
  have hbc : b ≤ c :=
    (le_add_iff_nonneg_right b).mpr (isStrictlyPositive_algebraMap (orderShift_pos n)).nonneg
  let t : A := c ^ (-(1 / 2) : ℝ)
  change ‖t * sqrt a‖ ≤ 1
  calc
    ‖t * sqrt a‖ = ‖star (t * sqrt a)‖ := (norm_star _).symm
    _ = ‖sqrt a * t‖ := by
      rw [star_mul, (sqrt_nonneg a).star_eq, (IsSelfAdjoint.of_nonneg rpow_nonneg).star_eq]
    _ ≤ 1 := (le_iff_norm_sqrt_mul_rpow a c ha hc).mp (hab.trans hbc)

/-- For `0 ≤ a ≤ b`, the defect of the shifted sandwich is the squared witness scaled by
`1 / (n + 1)`. -/
theorem sub_orderSandwichSequence_eq_smul
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a b : A) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a - star (orderSandwichSequence a b n) * b * orderSandwichSequence a b n =
      (1 / ((n : ℝ) + 1)) •
        (star (orderSandwichSequence a b n) * orderSandwichSequence a b n) := by
  let ε : ℝ := orderShift n
  let c : A := b + algebraMap ℝ A ε
  have hc : IsStrictlyPositive c := orderSandwichSequence_regularized_pos (ha.trans hab) n
  let t : A := c ^ (-(1 / 2) : ℝ)
  let x : A := t * sqrt a
  have ht : IsSelfAdjoint t := IsSelfAdjoint.of_nonneg rpow_nonneg
  have hxStar : star x = sqrt a * t := by
    simp only [x, star_mul, (sqrt_nonneg a).star_eq, ht.star_eq]
  have hcx : star x * c * x = a := by
    rw [hxStar]
    change (sqrt a * t) * c * (t * sqrt a) = a
    calc
      (sqrt a * t) * c * (t * sqrt a) = sqrt a * (t * c * t) * sqrt a := by
        simp only [mul_assoc]
      _ = sqrt a * 1 * sqrt a :=
        congrArg (fun z : A => sqrt a * z * sqrt a) (conjugate_rpow_neg_one_half c hc)
      _ = a := by rw [mul_one, sqrt_mul_sqrt_self a ha]
  have hsum : star x * b * x + star x * algebraMap ℝ A ε * x = a := by
    simpa only [c, mul_add, add_mul] using hcx
  change a - star x * b * x = ε • (star x * x)
  calc
    a - star x * b * x =
        (star x * b * x + star x * algebraMap ℝ A ε * x) - star x * b * x :=
      congrArg (fun z : A => z - star x * b * x) hsum.symm
    _ = star x * algebraMap ℝ A ε * x := add_sub_cancel_left _ _
    _ = ε • (star x * x) := by
      simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]

/-- The norm of the shifted sandwich defect for `0 ≤ a ≤ b` is at most `1 / (n + 1)`. -/
theorem norm_sub_orderSandwichSequence_le
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a b : A) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    ‖a - star (orderSandwichSequence a b n) * b * orderSandwichSequence a b n‖ ≤
      1 / ((n : ℝ) + 1) := by
  let x := orderSandwichSequence a b n
  have hxNorm : ‖x‖ ≤ 1 := norm_orderSandwichSequence_le_one a b ha hab n
  have hxSquare : ‖star x * x‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg x]
  rw [sub_orderSandwichSequence_eq_smul a b ha hab n, norm_smul, Real.norm_eq_abs]
  change |orderShift n| * ‖star x * x‖ ≤ orderShift n
  rw [abs_of_pos (orderShift_pos n)]
  exact (mul_le_mul_of_nonneg_left hxSquare (orderShift_pos n).le).trans_eq (mul_one _)

/-- Positive order is realized by an actual sequence of convergent star sandwiches. -/
theorem orderSandwichSequence_tendsto
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a b : A) (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n => star (orderSandwichSequence a b n) * b * orderSandwichSequence a b n)
      atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hNorm : Tendsto
      (fun n => ‖a - star (orderSandwichSequence a b n) * b * orderSandwichSequence a b n‖)
      atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => norm_nonneg _) (norm_sub_orderSandwichSequence_le a b ha hab)
      orderShift_tendsto
  simpa only [dist_eq_norm, norm_sub_rev] using hNorm

/-- The actual scalar square-root witness for nonnegative rescaling. -/
noncomputable def scalarRootSandwichWitness
    {A : Type*} [CStarAlgebra A] (r : ℝ) : A :=
  algebraMap ℝ A (Real.sqrt r)

/-- The exact scalar-root sandwich has the literal scalar multiple value. -/
theorem scalarRootSandwichWitness_eq
    {A : Type*} [CStarAlgebra A] (a : A) (r : ℝ) (hr : 0 ≤ r) :
    star (scalarRootSandwichWitness (A := A) r) * a * scalarRootSandwichWitness r = r • a := by
  simp only [scalarRootSandwichWitness, Algebra.algebraMap_eq_smul_one, star_smul, star_trivial,
    star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
    ← pow_two, Real.sq_sqrt hr]

/-- Positive rescaling has an exact inverse scalar-root sandwich. -/
theorem scalarRootSandwichWitness_inverse_eq
    {A : Type*} [CStarAlgebra A] (a : A) (r : ℝ) (hr : 0 < r) :
    star (scalarRootSandwichWitness (A := A) r⁻¹) * (r • a) *
      scalarRootSandwichWitness r⁻¹ = a := by
  rw [scalarRootSandwichWitness_eq (r • a) r⁻¹ (_root_.inv_nonneg.mpr hr.le),
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

end CFC
