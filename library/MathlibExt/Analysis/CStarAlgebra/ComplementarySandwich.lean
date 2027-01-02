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

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.NoncommRing

/-!
# Limits of complementary C-star sandwiches

The C-star identity estimates the product of a self-adjoint element with a fixed coefficient
using the product by its square. We treat the endpoint estimate for a complementary sandwich,
not the full lemma. Source: Bruce Blackadar, *K-Theory for Operator Algebras*, 2nd ed.,
Cambridge University Press, 1998, Lemma 19.5.3 (not read; unverified).
-/

public section

open Filter
open scoped Topology

namespace CStarRing

variable {A ι : Type*}

/-- The square of the norm of a left product by a self-adjoint element is bounded by the
norm of the coefficient times the norm of the left product by its square. -/
theorem norm_mul_sq_le_of_isSelfAdjoint [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
    {v : A} (hv : IsSelfAdjoint v) (c : A) : ‖v * c‖ ^ 2 ≤ ‖c‖ * ‖(v * v) * c‖ := by
  calc
    ‖v * c‖ ^ 2 = ‖star c * ((v * v) * c)‖ := by
      rw [pow_two, ← CStarRing.norm_star_mul_self, star_mul, hv.star_eq]
      simp only [mul_assoc]
    _ ≤ ‖c‖ * ‖(v * v) * c‖ := by simpa only [norm_star] using norm_mul_le (star c) ((v * v) * c)

/-- In a possibly nonunital normed C-star ring, if the squares of self-adjoint elements times a
fixed coefficient tend to zero, so do the elements times that coefficient. -/
theorem tendsto_mul_zero_of_tendsto_sq_mul_zero
    [NonUnitalNormedRing A] [StarRing A] [CStarRing A] {l : Filter ι} {v : ι → A}
    (hv : ∀ i, IsSelfAdjoint (v i)) (c : A)
    (h : Tendsto (fun i ↦ (v i * v i) * c) l (𝓝 0)) :
    Tendsto (fun i ↦ v i * c) l (𝓝 0) := by
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp h
  have hscaled : Tendsto (fun i ↦ ‖c‖ * ‖(v i * v i) * c‖) l (𝓝 0) := by
    simpa only [mul_zero] using hnorm.const_mul ‖c‖
  apply squeeze_zero_norm
    (fun i ↦ Real.le_sqrt_of_sq_le (norm_mul_sq_le_of_isSelfAdjoint (hv i) c))
  simpa only [Real.sqrt_zero] using hscaled.sqrt

/-- In a unital normed C-star ring, let `u` and `v` be eventually norm-bounded families with
`u i * u i + v i * v i = 1` and each `v i` self-adjoint. If both asymptotically commute with `a`,
`u i * (a - b₀)` tends to `a - b₀`, and `b i` tends to `b₀`, then the sum of the sandwiches
`u i * a * u i` and `v i * b i * v i` tends to `a`. -/
theorem tendsto_complementary_sandwich [NormedRing A] [StarRing A] [CStarRing A]
    {l : Filter ι} {u v b : ι → A} {a b₀ : A}
    (hu : IsBoundedUnder (· ≤ ·) l (norm ∘ u))
    (hv : IsBoundedUnder (· ≤ ·) l (norm ∘ v))
    (hvstar : ∀ i, IsSelfAdjoint (v i))
    (hpart : ∀ i, u i * u i + v i * v i = 1)
    (hua : Tendsto (fun i ↦ u i * a - a * u i) l (𝓝 0))
    (hva : Tendsto (fun i ↦ v i * a - a * v i) l (𝓝 0))
    (happrox : Tendsto (fun i ↦ u i * (a - b₀)) l (𝓝 (a - b₀)))
    (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i ↦ u i * a * u i + v i * b i * v i) l (𝓝 a) := by
  let c := a - b₀
  have huErr : Tendsto (fun i ↦ u i * c - c) l (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr happrox
  have hvsq : Tendsto (fun i ↦ (v i * v i) * c) l (𝓝 0) := by
    have hsum := (isBoundedUnder_le_mul_tendsto_zero hu huErr).add huErr
    have hneg : Tendsto (fun i ↦ -(u i * (u i * c - c) + (u i * c - c))) l (𝓝 0) := by
      simpa only [add_zero, neg_zero] using hsum.neg
    refine hneg.congr fun i ↦ ?_
    calc
      _ = c - (u i * u i) * c := by noncomm_ring
      _ = (v i * v i) * c := by
        rw [sub_eq_iff_eq_add, add_comm, ← add_mul, hpart, one_mul]
  have hvc := tendsto_mul_zero_of_tendsto_sq_mul_zero hvstar c hvsq
  have hbdiff : Tendsto (fun i ↦ b i - b₀) l (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hb
  have hvdiff : Tendsto (fun i ↦ v i * (b i - a)) l (𝓝 0) := by
    have herr := (isBoundedUnder_le_mul_tendsto_zero hv hbdiff).sub hvc
    have herr' : Tendsto (fun i ↦ v i * (b i - b₀) - v i * c) l (𝓝 0) := by
      simpa only [sub_zero] using herr
    exact herr'.congr (fun i ↦ by dsimp only [c]; noncomm_ring)
  have herr := ((hua.zero_mul_isBoundedUnder_le hu).add
    (hva.zero_mul_isBoundedUnder_le hv)).add (hvdiff.zero_mul_isBoundedUnder_le hv)
  apply tendsto_sub_nhds_zero_iff.mp
  simp only [add_zero] at herr
  refine herr.congr fun i ↦ ?_
  calc
    _ = u i * a * u i + v i * b i * v i - a * (u i * u i + v i * v i) := by noncomm_ring
    _ = _ := by rw [hpart, mul_one]

end CStarRing
