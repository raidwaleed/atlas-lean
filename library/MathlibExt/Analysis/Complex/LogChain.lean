/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import MathlibExt.Topology.Homotopy.PathOpenCoverGrid

/-!
# A chain of logarithm branches along a path

The cover is on the parameter interval, not on the image of the path. A return to the same
point can therefore use a different branch.
-/

namespace MathlibExt

open Set
open scoped Real

/-- Given a continuous nonvanishing complex path on `[0,1]` and a continuous logarithm `L`
of the path, there is a finite strict partition and a parameter `u i` for each closed arc.
On the disc centered at `γ (u i)` with radius `‖γ (u i)‖`, the translated principal logarithm
of the normalized variable is holomorphic and exponentiates to the identity. The disc contains
the arc, the branch recovers `L` there, and adjacent branches agree on their full overlap. -/
public theorem logarithm_chain_of_continuous_lift (γ L : ℝ → ℂ)
    (hγ : ContinuousOn γ (Icc 0 1)) (hL : ContinuousOn L (Icc 0 1))
    (h : ∀ t ∈ Icc 0 1, γ t ≠ 0 ∧ Complex.exp (L t) = γ t) :
    let D := fun u => Metric.ball (γ u) ‖γ u‖
    let F := fun u z => L u + Complex.log (z / γ u)
    ∃ (n : ℕ) (t u : ℕ → ℝ), 0 < n ∧ t 0 = 0 ∧ t n = 1 ∧ (∀ i < n, t i < t (i + 1)) ∧
      (∀ i < n, u i ∈ Icc 0 1 ∧ DifferentiableOn ℂ (F (u i)) (D (u i)) ∧
        (∀ z ∈ D (u i), Complex.exp (F (u i) z) = z) ∧
        ∀ r ∈ Icc (t i) (t (i + 1)), γ r ∈ D (u i) ∧ F (u i) (γ r) = L r) ∧
      ∀ i, i + 1 < n → EqOn (F (u i)) (F (u (i + 1))) (D (u i) ∩ D (u (i + 1))) := by
  intro D F
  let V (u : unitInterval) : Set unitInterval :=
    {r | γ r ∈ D u ∧ (L r - L u).im ∈ Ioo (-π) π}
  have hopen (u : unitInterval) : IsOpen (V u) :=
    (Metric.isOpen_ball.preimage hγ.domRestrict).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp (hL.domRestrict.sub continuous_const)))
  have hcover : ⋃ u, V u = univ := by
    refine eq_univ_of_forall fun r => mem_iUnion.mpr ⟨r, ?_, ?_⟩
    · exact Metric.mem_ball_self (norm_pos_iff.mpr (h r r.property).1)
    · simp [Real.pi_pos]
  obtain ⟨_ | n, hn, hsub⟩ := exists_uniformGrid_subordinate _
    (TopologicalSpace.IsOpenCover.of_sets hopen hcover) Path.id
  · exact (Nat.not_succ_le_zero _ hn).elim
  choose u hu using hsub
  let t := unitInterval.uniformGrid (n + 1)
  have hlt (i : ℕ) (hi : i < n + 1) : t i < t (i + 1) :=
    unitInterval.uniformGrid_strictMono n (Fin.castSucc_lt_succ (i := ⟨i, hi⟩))
  have arc (i : ℕ) (hi : i < n + 1) (r : ℝ) (hr : r ∈ Icc (t i : ℝ) (t (i + 1) : ℝ)) :
      γ r ∈ D (u i) ∧ F (u i) (γ r) = L r := by
    have hr₀ := Icc_subset_Icc (t i).property.1 (t (i + 1)).property.2 hr
    have hcell := hu i
    rw [Path.range_subpath_of_le _ _ _ (hlt i hi).le] at hcell
    have hrV : (⟨r, hr₀⟩ : unitInterval) ∈ V (u i) := hcell ⟨⟨r, hr₀⟩, hr, rfl⟩
    obtain ⟨hd, hl, hupp⟩ := hrV
    refine ⟨hd, ?_⟩
    have hq : γ r / γ (u i) = Complex.exp (L r - L (u i)) := by
      rw [Complex.exp_sub, (h r hr₀).2, (h _ (u i).property).2]
    dsimp only [F]
    rw [hq, Complex.log_exp hl hupp.le, add_sub_cancel]
  have branch (v : unitInterval) : DifferentiableOn ℂ (F v) (D v) ∧
      ∀ z ∈ D v, Complex.exp (F v z) = z := by
    obtain ⟨hne, he⟩ := h v v.property
    have slit (z : ℂ) (hz : z ∈ D v) : z / γ v ∈ Complex.slitPlane := by
      apply Complex.ball_one_subset_slitPlane
      rw [mem_ball_iff_norm, div_sub_one hne, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
      exact mem_ball_iff_norm.mp hz
    refine ⟨(differentiableOn_const _).add ((differentiableOn_id.div_const _).clog slit), ?_⟩
    intro z hz
    dsimp only [F]
    rw [Complex.exp_add, he, Complex.exp_log (Complex.slitPlane_ne_zero (slit z hz)),
      mul_div_cancel₀ _ hne]
  refine ⟨n + 1, fun i => t i, fun i => u i, hn, ?_, ?_, hlt, ?_, ?_⟩
  · simp [t]
  · simp [t, unitInterval.uniformGrid_top hn le_rfl]
  · exact fun i hi => ⟨(u i).property, (branch (u i)).1, (branch (u i)).2, arc i hi⟩
  intro i hi
  have hi₀ := Nat.lt_of_succ_lt hi
  obtain ⟨ha, he⟩ := arc i hi₀ _ (right_mem_Icc.mpr (hlt i hi₀).le)
  obtain ⟨hb, hf⟩ := arc (i + 1) hi _ (left_mem_Icc.mpr (hlt (i + 1) hi).le)
  obtain ⟨dfa, expa⟩ := branch (u i)
  obtain ⟨dfb, expb⟩ := branch (u (i + 1))
  exact Complex.isCoveringMap_exp.eqOn_of_comp_eqOn
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    (dfa.continuousOn.mono inter_subset_left) (dfb.continuousOn.mono inter_subset_right)
    (fun z hz => Subtype.ext ((expa z hz.1).trans (expb z hz.2).symm))
    ⟨ha, hb⟩ (he.trans hf.symm)

end MathlibExt
