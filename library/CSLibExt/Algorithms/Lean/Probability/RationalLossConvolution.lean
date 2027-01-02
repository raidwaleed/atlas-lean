/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

/-!
# Exact rational convolution of finite loss laws

A normalized finite rational loss law (`RationalLossLaw`, finitely supported
rational masses on `Nat`) convolves exactly by grouping products of masses
at loss sums (`convWeights`, `convLaw`), and decodes to the native `PMF` by
casting masses to `ENNReal` (`decode`). The endpoint
`decode_convLaw_eq_bind_map` says decoding a convolution is the independent
sum: `PMF.bind` over the first law of `PMF.map (a + .)` over the second.
-/

namespace Cslib.Algorithms.Lean.Probability.RationalLossConvolution

/-- A normalized finite rational loss law: finitely supported rational
masses on nonnegative integer losses, pointwise nonnegative, total mass 1.
The Finsupp representation consolidates duplicate support entries. -/
structure RationalLossLaw where
  /-- Finite-support rational masses on losses. -/
  weights : ℕ →₀ ℚ
  /-- Every loss mass is nonnegative. -/
  nonneg : ∀ n, 0 ≤ weights n
  /-- Total rational mass is 1. -/
  normalized : weights.sum (fun _ q => q) = 1

/-- Exact rational convolution of finite mass functions: the mass at a
total loss is the finite sum of products of masses at summand losses,
grouped by Finsupp.single at a + b. -/
noncomputable def convWeights (w1 w2 : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  w1.sum fun a x => w2.sum fun b y => Finsupp.single (a + b) (x * y)

theorem convWeights_apply (w1 w2 : ℕ →₀ ℚ) (n : ℕ) :
    convWeights w1 w2 n
      = ∑ a ∈ w1.support, ∑ b ∈ w2.support,
        if n = a + b then w1 a * w2 b else 0 := by
  unfold convWeights
  simp only [Finsupp.sum_apply, Finsupp.single_apply, eq_comm (b := n)]
  rfl

private theorem cast_nonneg (L : RationalLossLaw) (a : ℕ) :
    0 ≤ ((L.weights a : ℚ) : ℝ) :=
  Rat.cast_nonneg.mpr (L.nonneg a)

theorem convWeights_nonneg (L1 L2 : RationalLossLaw) (n : ℕ) :
    0 ≤ convWeights L1.weights L2.weights n := by
  rw [convWeights_apply]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  exacts [mul_nonneg (L1.nonneg a) (L2.nonneg b), le_rfl]

theorem convWeights_normalized (L1 L2 : RationalLossLaw) :
    (convWeights L1.weights L2.weights).sum (fun _ q => q) = 1 := by
  have h (a : ℕ) (x : ℚ) : (L2.weights.sum fun b y => Finsupp.single (a + b) (x * y)).sum
      (fun _ q => q) = x := by
    rw [Finsupp.sum_sum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp only [Finsupp.sum_single_index]
    rw [← Finsupp.mul_sum, L2.normalized, mul_one]
  unfold convWeights
  rw [Finsupp.sum_sum_index (fun _ => rfl) fun _ _ _ => rfl]
  simpa only [h] using L1.normalized

theorem convWeights_eq_addMonoidAlgebra_mul (w1 w2 : ℕ →₀ ℚ) :
    convWeights w1 w2
      = (AddMonoidAlgebra.ofCoeff w1 * AddMonoidAlgebra.ofCoeff w2).coeff := by
  ext n
  rw [convWeights_apply, AddMonoidAlgebra.coeff_mul]
  simp only [eq_comm (a := n)]
  rfl

/-- Convolution of two normalized rational loss laws, as a normalized
rational loss law. -/
noncomputable def convLaw (L1 L2 : RationalLossLaw) : RationalLossLaw where
  weights := convWeights L1.weights L2.weights
  nonneg := convWeights_nonneg L1 L2
  normalized := convWeights_normalized L1 L2

theorem decode_sum_eq_one (L : RationalLossLaw) :
    ∑ n ∈ L.weights.support,
      ENNReal.ofReal ((L.weights n : ℚ) : ℝ) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => cast_nonneg L n, ← Rat.cast_sum]
  change ENNReal.ofReal ((L.weights.sum fun _ q => q : ℚ) : ℝ) = 1
  simp [L.normalized]

theorem decode_apply_eq_zero_of_not_mem (L : RationalLossLaw) (a : ℕ)
    (ha : a ∉ L.weights.support) :
    ENNReal.ofReal ((L.weights a : ℚ) : ℝ) = 0 := by
  simp [Finsupp.notMem_support_iff.mp ha]

/-- Decode a rational loss law to the native PMF on Nat by casting each
rational mass to ENNReal. -/
noncomputable def decode (L : RationalLossLaw) : PMF ℕ :=
  PMF.ofFinset (fun n => ENNReal.ofReal ((L.weights n : ℚ) : ℝ))
    L.weights.support (decode_sum_eq_one L)
    (fun a ha => decode_apply_eq_zero_of_not_mem L a ha)

@[simp] theorem decode_apply (L : RationalLossLaw) (n : ℕ) :
    decode L n = ENNReal.ofReal ((L.weights n : ℚ) : ℝ) := by
  unfold decode
  rw [PMF.ofFinset_apply]

@[simp] theorem convLaw_weights (L1 L2 : RationalLossLaw) :
    (convLaw L1 L2).weights = convWeights L1.weights L2.weights := rfl

theorem decode_convLaw_eq_bind_map (L1 L2 : RationalLossLaw) :
    decode (convLaw L1 L2)
      = (decode L1).bind (fun a => (decode L2).map (a + ·)) := by
  apply PMF.ext
  intro n
  have h0 (L : RationalLossLaw) (a : ℕ) (ha : a ∉ L.weights.support) : decode L a = 0 := by
    rw [decode_apply, decode_apply_eq_zero_of_not_mem L a ha]
  have hnn (a b : ℕ) : 0 ≤ if n = a + b then (L1.weights a : ℝ) * (L2.weights b : ℝ) else 0 := by
    split_ifs
    exacts [mul_nonneg (cast_nonneg L1 a) (cast_nonneg L2 b), le_rfl]
  -- Both sides are finite sums over the two supports.
  rw [PMF.bind_apply, tsum_eq_sum fun a ha => by rw [h0 L1 a ha, zero_mul], decode_apply,
    convLaw_weights, convWeights_apply]
  simp only [Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_mul, Rat.cast_zero]
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.map_apply, tsum_eq_sum fun b hb => by rw [h0 L2 b hb, ite_self],
    ENNReal.ofReal_sum_of_nonneg fun b _ => hnn a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [ENNReal.ofReal_mul (cast_nonneg L1 a)]

end Cslib.Algorithms.Lean.Probability.RationalLossConvolution
