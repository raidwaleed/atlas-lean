/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# Scaling temperature drops subject to lower bounds
-/

namespace MathlibExt

private lemma existsUnique_scale_of_nonneg {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    {m b : ι → ℝ} {D : ℝ} (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, 0 < b i) (hD : ∑ i, m i < D) :
    ∃! c : ℝ, 0 < c ∧ ∑ i, max (m i) (c * b i) = D := by
  let F (c : ℝ) := ∑ i, max (m i) (c * b i)
  have hcont : Continuous F := by
    apply continuous_finsetSum
    exact fun i _ ↦ continuous_const.max (continuous_id.mul continuous_const)
  have hzero : F 0 < D := by simpa [F, max_eq_left (hm _)] using hD
  obtain ⟨j⟩ := hne
  have hpos : 0 < D := lt_of_le_of_lt (Finset.sum_nonneg fun i _ ↦ hm i) hD
  have hupper : D ≤ F (D / b j) := by
    calc
      D = D / b j * b j := (div_mul_cancel₀ _ (hb j).ne').symm
      _ ≤ max (m j) (D / b j * b j) := le_max_right _ _
      _ ≤ F (D / b j) := Finset.single_le_sum (f := fun i ↦ max (m i) (D / b j * b i))
        (fun i _ ↦ le_max_of_le_left (hm i)) (Finset.mem_univ j)
  obtain ⟨c, hc, heq⟩ := intermediate_value_Ioc (div_pos hpos (hb j)).le hcont.continuousOn
    (show D ∈ Set.Ioc (F 0) (F (D / b j)) from ⟨hzero, hupper⟩)
  -- The sum can start flat, but at a solution some drop already exceeds its minimum.
  have strict {x y : ℝ} (hx : F x = D) (hxy : x < y) : D < F y := by
    obtain ⟨i, hi, hmi⟩ := Finset.exists_lt_of_sum_lt (hD.trans_eq hx.symm)
    have hactive : m i < x * b i := (lt_max_iff.mp hmi).resolve_left (lt_irrefl _)
    rw [← hx]
    refine Finset.sum_lt_sum (fun k _ ↦ max_le_max_left _
      (mul_le_mul_of_nonneg_right hxy.le (hb k).le)) ⟨i, hi, ?_⟩
    rw [max_eq_right hactive.le]
    exact lt_max_of_lt_right (mul_lt_mul_of_pos_right hxy (hb i))
  refine ⟨c, ⟨hc.1, heq⟩, fun c' hc' ↦ ?_⟩
  exact le_antisymm (le_of_not_gt fun h ↦ (strict heq h).ne hc'.2.symm)
    (le_of_not_gt fun h ↦ (strict hc'.2 h).ne heq.symm)

/-- For `n ≥ 2` temperature drops with positive real minima `m i` and positive real weights
`b i`, if the available real span `D` exceeds the sum of the minima, there is a unique positive
real scale `c` for which the drops `max (m i) (c * b i)` sum to `D`. -/
public theorem existsUnique_scale_for_minimum_drops {n : ℕ} (hn : 2 ≤ n) (m b : Fin n → ℝ)
    (D : ℝ) (hm : ∀ i, 0 < m i) (hb : ∀ i, 0 < b i) (hD : ∑ i, m i < D) :
    ∃! c : ℝ, 0 < c ∧ ∑ i, max (m i) (c * b i) = D :=
  existsUnique_scale_of_nonneg ⟨⟨0, by omega⟩⟩ (fun i ↦ (hm i).le) hb hD

end MathlibExt
