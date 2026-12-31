/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Lower density on inclusive intervals

The lower density of a set of natural numbers can be computed by counting on
`[1, N]` and dividing by `N`.
-/

open Filter
open scoped Topology

namespace Set

open scoped Classical in
/-- The natural lower density of a set of natural numbers can be computed from the proportion
of its elements in the inclusive interval `[1, N]` as `N` tends to infinity. -/
public theorem lowerDensity_eq_liminf_Icc (S : Set ℕ) :
    S.lowerDensity = liminf (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ)) atTop := by
  let u : ℕ → ℝ := fun N =>
    (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ)
  let v : ℕ → ℝ := fun N => S.partialDensity Set.univ N
  have hclose (N : ℕ) : |u N - v N| ≤ 1 / (N : ℝ) := by
    have hv : S ∩ Set.Iio N = (Finset.range N).filter (fun n => n ∈ S) := by
      ext n
      simp [and_comm]
    have hcard : ((Finset.Icc 1 N).filter (fun n => n ∈ S)).card + (if 0 ∈ S then 1 else 0) =
        ((Finset.range N).filter (fun n => n ∈ S)).card + if N ∈ S then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_range_succ,
        Finset.sum_range_eq_add_Ico _ N.succ_pos, add_comm]
      rfl
    simp only [u, v, Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat, hv,
      Set.ncard_coe_finset]
    rw [← sub_div, abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ N.cast_nonneg
    rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
    norm_cast
    split_ifs at hcard <;> omega
  have h0 : Tendsto (u - v) atTop (𝓝 0) :=
    squeeze_zero_norm hclose tendsto_one_div_atTop_nhds_zero_nat
  have hge : atTop.IsBoundedUnder (· ≥ ·) v := isBoundedUnder_of ⟨0, fun _ => by positivity⟩
  have hle : atTop.IsBoundedUnder (· ≤ ·) v := isBoundedUnder_of ⟨1, S.partialDensity_le_one _⟩
  change liminf v atTop = liminf u atTop
  rw [← sub_add_cancel u v]
  apply le_antisymm
  · simpa only [h0.liminf_eq, zero_add] using le_liminf_add h0.isBoundedUnder_ge
      h0.isBoundedUnder_le hge hle.isCoboundedUnder_ge
  · simpa only [h0.limsup_eq, zero_add] using liminf_add_le h0.isBoundedUnder_ge
      h0.isBoundedUnder_le hge hle.isCoboundedUnder_ge

end Set
