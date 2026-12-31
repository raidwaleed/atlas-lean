/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassFunction
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDiskGrowth
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDisks
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauLowerBound

/-!
# A-points of Selberg-class derivatives in windows of unit height

For a positive derivative order and a nonzero target or a nonzero coefficient beyond the first,
the number of a-points with multiplicity in a fixed strip and a unit height window is `O(log T)`.

## References

* [M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui,
  *On the a-Points of the kth Derivative of an L-Function in the Selberg Class*
  (§2 and Lemma 4, p. 8)][chaudhary2024apoints]
-/

namespace MetaMathlibExt

open Filter Asymptotics Complex Set Metric

@[expose] public section

namespace SelbergClassFunction

/-- **Holomorphy of Selberg class functions away from $s = 1$.** For a function $F$ in the
Selberg class, $F$ is complex differentiable at every $s \in \mathbb{C}$ with $s \ne 1$.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Section 2. -/
theorem differentiableAt_toFun (F : SelbergClassFunction) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ F.toFun s := by
  simpa using (F.analyticAt_iteratedDeriv 0 hs).differentiableAt

/-- **Counting function of a-points of derivatives.** Let $F$ be a function in the Selberg class,
$k \in \mathbb{N}$, $a \in \mathbb{C}$ and $E_2, E_1, T \in \mathbb{R}$. Then $N_k(a; T, F)$ is the
number of points $\rho$ with $F^{(k)}(\rho) = a$, where $F^{(k)}$ is the $k$-th derivative of $F$,
in the rectangle $E_2 < \operatorname{Re} \rho < E_1$, $0 < \operatorname{Im} \rho < T$, each
counted with its multiplicity as a zero of $F^{(k)} - a$.

A point near which $F^{(k)} - a$ vanishes identically is given multiplicity $0$.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Theorem 1 and Section 2. -/
noncomputable def aPointCount (F : SelbergClassFunction) (k : ℕ) (a : ℂ) (E₂ E₁ T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | E₂ < ρ.re ∧ ρ.re < E₁ ∧ 0 < ρ.im ∧ ρ.im < T ∧
      iteratedDeriv k F.toFun ρ = a},
    analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - a) ρ

private lemma rectangle_subset {E₂ E₁ σ T : ℝ} (hσ : E₁ < σ) {z : ℂ}
    (h₁ : E₂ < z.re) (h₂ : z.re < E₁) (h₃ : T ≤ z.im) (h₄ : z.im < T + 1) :
    z ∈ closedBall (σ + T * I : ℂ) (|σ - E₂| + 2) := by
  rw [mem_closedBall, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im,
    I_re, I_im, mul_zero, mul_one, add_zero, zero_add]
  rw [abs_of_nonpos (by linarith : z.re - σ ≤ 0), abs_of_nonneg (sub_nonneg.mpr h₃)]
  linarith [le_abs_self (σ - E₂)]

end SelbergClassFunction

open SelbergClassFunction

/-- **Lemma 4 (a-points of derivatives in windows of unit height).** Let $F$ be a function in the
Selberg class with Dirichlet coefficients $a(n)$, let $k \ge 1$, and let $a \in \mathbb{C}$ be such
that $a \ne 0$ or $a(n) \ne 0$ for some $n \ge 2$. Let $E_2, E_1$ be real numbers and let
$N_k(a; T, F)$ be the number of a-points of the $k$-th derivative $F^{(k)}$, counted with
multiplicity, in $E_2 < \operatorname{Re} s < E_1$, $0 < \operatorname{Im} s < T$. Then
$N_k(a; T + 1, F) - N_k(a; T, F) = O(\log T)$ as $T \to \infty$.

The paper takes $E_1$ and $E_2$ from Lemmas 1 and 3; the bound is stated here for every strip.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Lemma 4 (`integers-2024-A11-lem-4`). -/
public theorem SelbergClassFunction.aPointCount_unit_window (F : SelbergClassFunction)
    (k : ℕ) (hk : 1 ≤ k) (a : ℂ) (hF : a ≠ 0 ∨ ∃ n, 2 ≤ n ∧ F.coeff n ≠ 0) (E₂ E₁ : ℝ) :
    (fun T : ℝ ↦ (F.aPointCount k a E₂ E₁ (T + 1) : ℝ) - F.aPointCount k a E₂ E₁ T)
      =O[atTop] Real.log := by
  obtain ⟨E, -, hE⟩ := F.exists_no_aPoint_right k hk a hF
  obtain ⟨σ, hσ, c, hc, hcenter⟩ := ((eventually_gt_atTop E₁).and
    (F.eventually_lower_bound_iteratedDeriv_sub k a hE)).exists
  let r := |σ - E₂| + 2
  have hr : 2 ≤ r := by linarith [abs_nonneg (σ - E₂)]
  obtain ⟨C, hC, hbound⟩ := F.exists_norm_iteratedDeriv_sub_le_on_disk k a σ hc
  let f := fun z ↦ iteratedDeriv k F.toFun z - a
  let S (T : ℝ) := {z : ℂ | E₂ < z.re ∧ z.re < E₁ ∧ 0 < z.im ∧ z.im < T ∧
    iteratedDeriv k F.toFun z = a}
  refine IsBigO.of_bound (C * r / Real.log 3) ?_
  filter_upwards [hbound, eventually_ge_atTop (100 * r)] with T hb hT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  let p : ℂ := σ + T * I
  have han : AnalyticOnNhd ℂ f (closedBall p (4 * (8 * r))) := by
    intro z hz
    have hne : z ≠ 1 := by
      rintro rfl
      have h := (abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hz)
      simp [p] at h
      linarith [le_abs_self T]
    exact (F.analyticAt_iteratedDeriv k hne).fun_sub analyticAt_const
  have hball := F.finite_aPoints_of_isCompact k a hE (isCompact_closedBall p (8 * r))
  have hcount := (zero_count_and_norm_logDeriv_sub_le (S := hball.toFinset)
    (by positivity : 0 < 8 * r) (by positivity : 0 < C * r * Real.log T) han
    (norm_pos_iff.mp (hc.trans_le (hcenter T)))
    (fun z hz ↦ (hb r (by linarith) hT z (by convert hz using 2; ring)).trans
      (mul_le_mul_of_nonneg_right (hcenter T) (Real.exp_pos _).le))
    (by simp [f, sub_eq_zero])).1
  have hmono : S T ⊆ S (T + 1) := fun z ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, by linarith, h₅⟩
  have hfin : (S (T + 1)).Finite := (F.finite_aPoints_of_isCompact k a hE
    (isCompact_Icc.reProdIm isCompact_Icc)).subset fun z ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦
      ⟨⟨⟨h₁.le, h₂.le⟩, h₃.le, h₄.le⟩, h₅⟩
  -- Strict upper height in the cumulative count puts the lower edge in this difference.
  have hdiff : (hfin.sdiff (t := S T)).toFinset ⊆ hball.toFinset := by
    intro z hz
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h⟩ := (Set.Finite.mem_toFinset _).mp hz
    exact hball.mem_toFinset.mpr ⟨closedBall_subset_closedBall (by linarith)
      (rectangle_subset hσ h₁ h₂ (le_of_not_gt fun hz ↦ h ⟨h₁, h₂, h₃, hz, h₅⟩) h₄), h₅⟩
  have hsplit : F.aPointCount k a E₂ E₁ (T + 1) = F.aPointCount k a E₂ E₁ T +
      ∑ z ∈ (hfin.sdiff (t := S T)).toFinset, analyticOrderNatAt f z := by
    rw [← finsum_mem_eq_finite_toFinset_sum]
    exact (finsum_mem_add_sdiff hmono hfin).symm
  rw [hsplit, Nat.cast_add, add_sub_cancel_left, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg hlogT.le, div_mul_eq_mul_div, Nat.cast_sum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hdiff fun _ _ _ ↦ Nat.cast_nonneg _).trans hcount

end

end MetaMathlibExt
