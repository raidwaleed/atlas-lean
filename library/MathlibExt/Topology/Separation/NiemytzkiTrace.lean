/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Separation.NiemytzkiPlane
public import MathlibExt.Topology.BaireOneContinuityPoints
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Tactic
import Mathlib.Topology.EMetricSpace.Paracompact

/-! # Real boundary traces on the Niemytzki plane -/

public noncomputable section

open Filter Set Topology TopologicalSpace
open scoped BigOperators

namespace Niemytzki

local notation "H" => ℝ × Ioi (0 : ℝ)
local notation "P" => WithTopology (ℝ ⊕ H) topology
local notation "mark" => (fun a : ℝ ↦ WithTopology.toTopology topology (Sum.inl a))
local notation "up" => (fun z : H ↦ WithTopology.toTopology topology (Sum.inr z))

private lemma extend_seq (u : ℕ → ℝ → ℝ) (cu : ∀ n, Continuous (u n)) (g : ℝ → ℝ)
    (lim : ∀ a, Tendsto (fun n ↦ u n a) atTop (𝓝 (g a))) :
    ∃ F : C(P, ℝ), ∀ a, F (mark a) = g a := by
  classical
  let box (n : ℕ) := Icc (-(n : ℝ) - 2) (n + 2)
  let err (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ep (n) : 0 < err n := by dsimp [err]; positivity
  have uc (n) : UniformContinuousOn (u n) (box n) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (cu n).continuousOn
  choose μ hp near using fun n ↦ Metric.uniformContinuousOn_iff.mp (uc n)
    (err n) (ep n)
  -- In a tangent disc with r ≤ 1, height below d n keeps the horizontal distance below μ n.
  let d (n : ℕ) := min (err n) ((μ n) ^ 2 / 4)
  have dp (n) : 0 < d n := lt_min (ep n) (by have := hp n; positivity)
  have db (n) : d n ≤ 1 / ((n : ℝ) + 1) := min_le_left ..
  let lower (n : ℕ) := d (n + 1) / 2
  let U (n : ℕ) := {z : H | lower n < z.2.val ∧ (n = 0 ∨ z.2.val < d n)}
  have height : Continuous (fun z : H ↦ z.2.val) := continuous_snd.subtype_val
  have op (n) : IsOpen (U n) := by
    by_cases hn : n = 0
    · simp only [U, hn, true_or, and_true]; exact isOpen_Ioi.preimage height
    · simp only [U, hn, false_or]; exact isOpen_Ioo.preimage height
  have cover : (univ : Set H) ⊆ ⋃ n, U n := by
    intro z _
    -- The scales need not decrease: take the first lower edge below this height.
    have small : ∃ n, lower n < z.2.val := by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt z.2.prop
      refine ⟨k, (half_lt_self (dp (k + 1))).trans_le ((db _).trans ?_)⟩
      apply le_trans _ hk.le; gcongr; norm_num
    obtain ⟨n, low, first⟩ := Nat.findX small
    refine mem_iUnion_of_mem n ⟨low, ?_⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ m =>
      exact Or.inr ((not_lt.mp (first m (Nat.lt_succ_self m))).trans_lt (half_lt_self (dp _)))
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U op cover
  let v (z : H) := ∑ᶠ n, w n z • u n z.1
  have cv : Continuous v :=
    w.continuous_finsum_smul (g := fun n z ↦ u n z.1) fun n _ _ ↦
      (cu n).continuousAt.comp continuousAt_fst
  -- On a sufficiently small disc, all nonzero weights have large index. Each
  -- such term is close to its value at a, which is already close to the boundary target.
  let F (p : P) := Sum.elim g v p.ofTopology
  refine ⟨⟨F, (continuous_iff _).mpr ⟨cv, ?_⟩⟩, fun _ ↦ rfl⟩
  intro a ε pos
  obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp (lim a) (ε / 3) (by positivity)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt |a|
  let N := max (max i j) (k + 1)
  obtain ⟨m, -, hmin⟩ := Finset.exists_min_image (Finset.range N) lower
    (Finset.nonempty_range_iff.mpr (by unfold N; omega))
  let r := lower m
  have rp : 0 < r := half_pos (dp _)
  refine ⟨min 1 r, lt_min zero_lt_one rp, fun z hz ↦ ?_⟩
  change (z.1 - a) ^ 2 + z.2.val ^ 2 < min 1 r * z.2.val at hz
  have y : 0 < z.2.val := z.2.prop
  have yr : z.2.val < min 1 r := by
    by_contra! bad; nlinarith [mul_le_mul_of_nonneg_right bad y.le, sq_nonneg (z.1 - a)]
  have dist2 : (z.1 - a) ^ 2 < z.2.val := by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 r) y.le, sq_nonneg z.2.val]
  have point (n : ℕ) (nz : w n z ≠ 0) : dist (u n z.1) (g a) ≤ 2 * (ε / 3) := by
    obtain ⟨low, high⟩ := hw n (subset_closure nz)
    have big : N ≤ n := by
      by_contra! small
      have le : r ≤ lower n := hmin n (Finset.mem_range.mpr small)
      exact (not_lt_of_ge le) (low.trans (lt_min_iff.mp yr).2)
    have ik : i ≤ n := ((le_max_left i j).trans (le_max_left ..)).trans big
    have jk : j ≤ n := ((le_max_right i j).trans (le_max_left ..)).trans big
    have kn : k + 1 ≤ n := (le_max_right ..).trans big
    have sm : z.2.val < d n := high.resolve_left (by omega)
    have delta := min_le_right (err n) ((μ n) ^ 2 / 4)
    have dn : dist z.1 a < μ n := by rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith [hp n]
    have bound : |z.1 - a| < 1 := by rw [abs_lt]; constructor <;> nlinarith [min_le_left 1 r]
    have an : |a| < (n : ℝ) := hk.trans_le (by exact_mod_cast (show k ≤ n by omega))
    have ab := abs_lt.mp an; have zb := abs_lt.mp bound
    have zbox : z.1 ∈ box n := ⟨by linarith, by linarith⟩
    have abox : a ∈ box n := ⟨by linarith, by linarith⟩
    have close := near n _ zbox _ abox dn
    have small : err n ≤ err j := by dsimp [err]; gcongr
    rw [two_mul]
    apply (dist_triangle _ (u n a) _).trans
    exact (add_le_add (close.le.trans (small.trans hj.le)) (hi n ik).le)
  change dist (v z) (g a) < ε
  apply lt_of_le_of_lt _ (show 2 * (ε / 3) < ε by linarith)
  exact w.finsum_smul_mem_convex (g := fun n z ↦ u n z.1) (mem_univ z) point
    (convex_closedBall (g a) (2 * (ε / 3)))

/-- **Exactly the Baire-one functions occur as boundary traces.**

A real function on the boundary line of the Niemytzki plane extends to a continuous
real function on the entire plane if and only if it is of Baire class one for the ordinary
real-line topology: a pointwise limit of a sequence of ordinarily continuous functions.

Source: Boundary-trace characterization derived here. W. Bielas,
[*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707), abstract
only, for tangent-disc terminology, not the extension assertion. -/
theorem trace_iff (g : ℝ → ℝ) : (∃ F : C(P, ℝ), ∀ a, F (mark a) = g a) ↔ IsBaireOne g := by
  constructor
  · rintro ⟨F, eq⟩
    obtain ⟨ci, cb⟩ := (continuous_iff _).mp F.continuous
    let y (n : ℕ) : Ioi (0 : ℝ) := ⟨1 / ((n : ℝ) + 1), show (0 : ℝ) < _ by positivity⟩
    refine ⟨fun n a ↦ F (up (a, y n)), fun n ↦ ci.comp (continuous_id.prodMk continuous_const), ?_⟩
    intro a; apply Metric.tendsto_atTop.mpr; intro ε pos
    obtain ⟨r, rp, small⟩ := cb a ε pos; obtain ⟨k, hk⟩ := exists_nat_one_div_lt rp
    refine ⟨k, fun n kn ↦ ?_⟩; rw [← eq]; apply small
    change (a - a) ^ 2 + (y n).val ^ 2 < r * (y n).val
    have le : (y n).val ≤ (y k).val := by dsimp [y]; gcongr
    have lt : (y n).val < r := le.trans_lt hk
    nlinarith [(y n).prop, mul_pos (y n).prop (sub_pos.mpr lt)]
  · rintro ⟨u, cu, lim⟩; exact extend_seq u cu g lim

end Niemytzki
