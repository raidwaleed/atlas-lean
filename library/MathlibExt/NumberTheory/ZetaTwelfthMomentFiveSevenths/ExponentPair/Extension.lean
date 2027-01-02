/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth phases on a half-line, extended to the whole line

The exponential sum estimates of this chapter take phases of class `C^k` on all of `ℝ`, while the
logarithmic phase and its dual phases are smooth only on a half-line. A phase of class `C^k` on
`(p, ∞)` agrees near every point of `(c, ∞)`, for `p < c`, with a phase of class `C^k` on `ℝ`: its
composition with a smooth map that is the identity on `[c, ∞)` and takes values in `(p, ∞)`.
The iterated derivatives of the two agree on `(c, ∞)`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Filter Set
open scoped Topology

/- For `p < c`, a smooth map that is the identity on `[c, ∞)` and at least `(p + c) / 2`
everywhere. -/
private def clampLow (p c x : ℝ) : ℝ :=
  (p + c) / 2 + (x - (p + c) / 2) * Real.smoothTransition ((x - (p + c) / 2) / ((c - p) / 2))

private lemma contDiff_clampLow (p c : ℝ) {n : ℕ} : ContDiff ℝ n (clampLow p c) := by
  unfold clampLow
  have h : ContDiff ℝ n Real.smoothTransition := by
    exact_mod_cast Real.smoothTransition.contDiff (n := n)
  fun_prop

private lemma clampLow_eq {p c x : ℝ} (hpc : p < c) (hx : c ≤ x) : clampLow p c x = x := by
  unfold clampLow
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by linarith)]; linarith

private lemma clampLow_gt {p c : ℝ} (hpc : p < c) (x : ℝ) : p < clampLow p c x := by
  unfold clampLow
  rcases le_total x ((p + c) / 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))]
    linarith
  · have := Real.smoothTransition.nonneg ((x - (p + c) / 2) / ((c - p) / 2))
    nlinarith

/- Iterated derivatives of locally equal functions agree on an open set. -/
public lemma iterate_deriv_eq_of_eventuallyEq {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ x ∈ U, f =ᶠ[𝓝 x] g) (k : ℕ) : ∀ x ∈ U, deriv^[k] f =ᶠ[𝓝 x] deriv^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x hx
    simp only [Function.iterate_succ']
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (ih y hy).deriv_eq

/- For `p < c`, a `C^k` phase on `(p, ∞)` agrees near every point of `(c, ∞)` with a `C^k` phase
on `ℝ`. -/
public lemma exists_contDiff_extend_Ioi {f : ℝ → ℝ} {p c : ℝ} {n : ℕ} (hpc : p < c)
    (hf : ContDiffOn ℝ n f (Ioi p)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ n F ∧ ∀ x ∈ Ioi c, F =ᶠ[𝓝 x] f := by
  refine ⟨f ∘ clampLow p c, hf.comp_contDiff (contDiff_clampLow p c) fun x => clampLow_gt hpc x,
    fun x hx => ?_⟩
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp only [Function.comp_apply, clampLow_eq hpc (le_of_lt hy)]

private lemma clampLow_le_max {p c : ℝ} (hpc : p < c) (x : ℝ) : clampLow p c x ≤ max x ((p + c) /
    2) := by
  unfold clampLow
  rcases le_total x ((p + c) / 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))]
    simp
  · have h1 := Real.smoothTransition.le_one ((x - (p + c) / 2) / ((c - p) / 2))
    have h2 : (x - (p + c) / 2) * Real.smoothTransition ((x - (p + c) / 2) / ((c - p) / 2)) ≤
        x - (p + c) / 2 := by nlinarith
    exact le_trans (by linarith) (le_max_left _ _)

/- For `p < c ≤ d < q`, a smooth map that is the identity on `[c, d]` and takes values in
`(p, q)`. -/
private def clampTwo (p c d q x : ℝ) : ℝ := -(clampLow (-q) (-d) (-(clampLow p c x)))

private lemma contDiff_clampTwo (p c d q : ℝ) {n : ℕ} : ContDiff ℝ n (clampTwo p c d q) := by
  unfold clampTwo
  exact ((contDiff_clampLow (-q) (-d)).comp (contDiff_clampLow p c).neg).neg

private lemma clampTwo_eq {p c d q x : ℝ} (hpc : p < c) (hdq : d < q) (hcx : c ≤ x) (hxd : x ≤ d) :
    clampTwo p c d q x = x := by
  unfold clampTwo
  rw [clampLow_eq hpc hcx, clampLow_eq (by linarith) (by linarith), neg_neg]

private lemma clampTwo_mem {p c d q : ℝ} (hpc : p < c) (hcd : c ≤ d) (hdq : d < q) (x : ℝ) :
    clampTwo p c d q x ∈ Ioo p q := by
  unfold clampTwo
  have h1 := clampLow_gt hpc x
  have h2 := clampLow_gt (by linarith : -q < -d) (-(clampLow p c x))
  have h3 := clampLow_le_max (by linarith : -q < -d) (-(clampLow p c x))
  constructor
  · rcases le_total (-(clampLow p c x)) ((-q + -d) / 2) with h | h
    · rw [max_eq_right h] at h3; linarith
    · rw [max_eq_left h] at h3; linarith
  · linarith

/- A `C^k` phase on `(p, q)` agrees near `(c, d)` with a `C^k` phase on `ℝ`, for `p < c ≤ d < q`. -/
public lemma exists_contDiff_extend_Ioo {f : ℝ → ℝ} {p c d q : ℝ} {n : ℕ} (hpc : p < c)
    (hcd : c ≤ d) (hdq : d < q) (hf : ContDiffOn ℝ n f (Ioo p q)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ n F ∧ ∀ x ∈ Ioo c d, F =ᶠ[𝓝 x] f := by
  refine ⟨f ∘ clampTwo p c d q, hf.comp_contDiff (contDiff_clampTwo p c d q)
    (clampTwo_mem hpc hcd hdq), fun x hx => ?_⟩
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp only [Function.comp_apply, clampTwo_eq hpc hdq hy.1.le hy.2.le]

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
