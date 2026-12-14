/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.ScalarConservationLaw

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rankine–Hugoniot characterization across a smooth shock curve

This module proves the Rankine–Hugoniot jump condition characterizing integral weak solutions of
a 1D scalar conservation law $u_t + (f(u))_x = 0$ across a $C^1$ shock curve $x = \gamma(t)$
on $(0, T)$ (Evans §3.4.1; Lax 1957 §2):

* Changing variables to $y = x - \gamma(t)$ rectifies the shock curve to the fixed vertical line
  $y = 0$, transforming each side into a fixed rectangle $[-R, 0] \times [0, T]$ or
  $[0, R] \times [0, T]$.
* Applying Fubini's theorem and the 1D fundamental theorem of calculus on each fixed rectangle
  yields the master integration-by-parts identity
  $$\int_0^T \int_{\mathbb{R}} (u \varphi_t + f(u) \varphi_x)\,dx\,dt
    + \int_{\mathbb{R}} u_0(x)\varphi(x, 0)\,dx
    = -\int_0^T \int_{x \ne \gamma(t)} (u_t + (f(u))_x)\varphi\,dx\,dt
      + \int_0^T \bigl[\gamma'(t)(u_+(t) - u_-(t))
        - (f(u_+(t)) - f(u_-(t)))\bigr]\varphi(\gamma(t), t)\,dt.$$
* Testing against localized $C_c^\infty$ bump functions off the shock gives the classical PDE
  $u_t + (f(u))_x = 0$ away from $x = \gamma(t)$, and then testing against product bumps
  $\chi(x)\eta(t)$ with $\chi \equiv 1$ along $\gamma([0, T])$ yields the Rankine–Hugoniot
  condition $\gamma'(t)(u_+(t) - u_-(t)) = f(u_+(t)) - f(u_-(t))$.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §3.4.1, pp. 139–141.
* P. D. Lax, *Hyperbolic systems of conservation laws II*, Comm. Pure Appl. Math. 10 (1957),
  537–566, §2, pp. 542–544.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.ScalarConservationLawWanted
  (spacetimePoint spacetimeTestDomain IsIntegralWeakSolution)

@[expose] public section

namespace MathlibExt.Analysis.RankineHugoniotWanted

section Helpers

/-- Linear isometric equivalence identifying $\mathbb{R}$ with $E_1$. -/
private noncomputable def e1 : ℝ ≃ₗᵢ[ℝ] E 1 where
  toFun r := EuclideanSpace.single 0 r
  invFun x := x 0
  map_add' r s := by ext i; fin_cases i; simp
  map_smul' c r := by ext i; fin_cases i; simp
  left_inv r := by simp
  right_inv x := by ext i; fin_cases i; simp
  norm_map' r := by simp

private lemma e1_apply (r : ℝ) : (e1 r : E 1) = EuclideanSpace.single 0 r := rfl

private lemma e1_coord (r : ℝ) : (e1 r) 0 = r := by simp [e1_apply]

private lemma e1_coord_eq (x : E 1) : e1 (x 0) = x := e1.apply_symm_apply x

private lemma spacetimePoint_zero (x : E 1) (t : ℝ) : spacetimePoint x t 0 = t := by
  simp [spacetimePoint]

private lemma spacetimePoint_one (x : E 1) (t : ℝ) : spacetimePoint x t 1 = x 0 := by
  simp [spacetimePoint]

private lemma integral_E1_eq_real (g : E 1 → ℝ) :
    ∫ x : E 1, g x = ∫ r : ℝ, g (e1 r) := by
  have hmp : MeasurePreserving e1 volume volume := e1.measurePreserving
  exact (hmp.integral_comp e1.toHomeomorph.measurableEmbedding g).symm

private lemma integral_shift_right (g : ℝ → ℝ) (c : ℝ) :
    ∫ y : ℝ, g (y + c) = ∫ x : ℝ, g x :=
  (measurePreserving_add_right volume c).integral_comp (measurableEmbedding_addRight c) g

/-- Continuous linear equivalence identifying `(x, t) : ℝ × ℝ` with `spacetimePoint (e1 x) t`. -/
private noncomputable def spacetimeEquiv1 : (ℝ × ℝ) ≃L[ℝ] E 2 where
  toFun p := spacetimePoint (e1 p.1) p.2
  invFun z := (z 1, z 0)
  map_add' p q := by
    ext i; fin_cases i <;> simp [spacetimePoint_zero, spacetimePoint_one, e1_coord]
  map_smul' c p := by
    ext i; fin_cases i <;> simp [spacetimePoint_zero, spacetimePoint_one, e1_coord]
  left_inv p := by
    ext <;> simp [spacetimePoint_zero, spacetimePoint_one, e1_coord]
  right_inv z := by
    ext i; fin_cases i <;> simp [spacetimePoint_zero, spacetimePoint_one, e1_coord]
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa [spacetimePoint] using continuous_snd
    · simpa [spacetimePoint, e1_apply] using continuous_fst
  continuous_invFun :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.prodMk (EuclideanSpace.proj (0 : Fin 2)).continuous

private lemma spacetimeEquiv1_apply (p : ℝ × ℝ) :
    spacetimeEquiv1 p = spacetimePoint (e1 p.1) p.2 := rfl

private lemma spacetimePoint_e1_add_x (x t h : ℝ) :
    spacetimePoint (e1 (x + h)) t =
      spacetimePoint (e1 x) t + h • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [spacetimePoint_zero, spacetimePoint_one, e1_coord]

private lemma hasDerivAt_spacetime_x {φ : E 2 → ℝ} (hφ : Differentiable ℝ φ) (x t : ℝ) :
    HasDerivAt (fun y => φ (spacetimePoint (e1 y) t))
      (partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 x) t)) x := by
  have hpath : HasDerivAt (fun y : ℝ => spacetimePoint (e1 y) t)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
    have h1 : (fun y : ℝ => spacetimePoint (e1 y) t) =
        fun y => spacetimePoint (e1 x) t + (y - x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext y
      rw [← spacetimePoint_e1_add_x, add_sub_cancel]
    rw [h1]
    simpa using (((hasDerivAt_id x).sub_const x).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (spacetimePoint (e1 x) t)
  exact (hφ (spacetimePoint (e1 x) t)).hasFDerivAt.comp_hasDerivAt x hpath

private lemma hasDerivAt_e1_comp {g : E 1 → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g (e1 x)) :
    HasDerivAt (fun y => g (e1 y)) (partialDeriv 0 g (e1 x)) x := by
  have hpath : HasDerivAt (fun y : ℝ => e1 y) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x :=
    e1.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
  exact hg.hasFDerivAt.comp_hasDerivAt x hpath

private lemma hasDerivAt_prodMk {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : ℝ → E₁} {g : ℝ → E₂}
    {f' : E₁} {g' : E₂} {x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => (f t, g t)) (f', g') x := by
  simpa [HasDerivAt] using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private lemma continuousOn_derivWithin_Icc {T : ℝ} (hT : 0 < T) {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 T)) :
    ContinuousOn (derivWithin γ (Icc 0 T)) (Icc 0 T) := by
  have h1 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
    (hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc hT) (by simp))
  exact h1.congr fun t _ => by simp [derivWithin]

/-- On a closed rectangle `[a, b] × [0, T]`, a `C¹` function `W(y, t)` and a `C¹` function
`Φ(y, t)` vanishing at `t = T` satisfy the integrated-in-time IBP identity. -/
private lemma rect_ibp_time {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {W Φ : ℝ → ℝ → ℝ}
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) (Icc a b ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T))
    (hΦT : ∀ y ∈ Icc a b, Φ y T = 0) :
    let dWt : ℝ → ℝ → ℝ := fun y t =>
      fderivWithin ℝ (Function.uncurry W) (Icc a b ×ˢ Icc 0 T) (y, t) (0, 1)
    let dΦt : ℝ → ℝ → ℝ := fun y t =>
      fderivWithin ℝ (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) (y, t) (0, 1)
    ∫ t in (0 : ℝ)..T, ∫ y in a..b, W y t * dΦt y t =
      -(∫ y in a..b, W y 0 * Φ y 0) - ∫ t in (0 : ℝ)..T, ∫ y in a..b, dWt y t * Φ y t := by
  intro dWt dΦt
  have huniq : UniqueDiffOn ℝ (Icc a b ×ˢ Icc 0 T) :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hW_cont : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Icc 0 T) := hW.continuousOn
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) := hΦ.continuousOn
  have hdWt_cont : ContinuousOn (Function.uncurry dWt) (Icc a b ×ˢ Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      (hW.continuousOn_fderivWithin huniq (by simp))
  have hdΦt_cont : ContinuousOn (Function.uncurry dΦt) (Icc a b ×ˢ Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      (hΦ.continuousOn_fderivWithin huniq (by simp))
  have hswap : ∀ (F : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 T) →
      ∫ t in (0 : ℝ)..T, ∫ y in a..b, F y t = ∫ y in a..b, ∫ t in (0 : ℝ)..T, F y t := by
    intro F hF
    simp_rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hab.le]
    symm
    have hint : Integrable (Function.uncurry F)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 T))) := by
      rw [Measure.prod_restrict]
      exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint
  rw [hswap (fun y t => W y t * dΦt y t) (hW_cont.mul hdΦt_cont),
    hswap (fun y t => dWt y t * Φ y t) (hdWt_cont.mul hΦ_cont)]
  have h1d : ∀ y ∈ Ioo a b,
      ∫ t in (0 : ℝ)..T, W y t * dΦt y t =
        -(W y 0 * Φ y 0) - ∫ t in (0 : ℝ)..T, dWt y t * Φ y t := by
    intro y hy
    have hyIcc : y ∈ Icc a b := Set.Ioo_subset_Icc_self hy
    have h1 : ContinuousOn (fun t => (y, t)) (Icc 0 T) := continuousOn_const.prodMk continuousOn_id
    have hprod_cont : ContinuousOn (fun t => W y t * Φ y t) (Icc 0 T) :=
      (hW_cont.comp h1 fun t ht => ⟨hyIcc, ht⟩).mul (hΦ_cont.comp h1 fun t ht => ⟨hyIcc, ht⟩)
    have hderiv : ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s => W y s * Φ y s) (dWt y t * Φ y t + W y t * dΦt y t) t := by
      intro t ht
      have hmem : (y, t) ∈ interior (Icc a b ×ˢ Icc 0 T) := by
        rw [interior_prod_eq, interior_Icc, interior_Icc]; exact ⟨hy, ht⟩
      have hW_at : HasFDerivAt (Function.uncurry W)
          (fderivWithin ℝ (Function.uncurry W) (Icc a b ×ˢ Icc 0 T) (y, t)) (y, t) :=
        (hW.differentiableOn (by simp) (y, t) (interior_subset hmem)).hasFDerivWithinAt.hasFDerivAt
          (mem_interior_iff_mem_nhds.mp hmem)
      have hΦ_at : HasFDerivAt (Function.uncurry Φ)
          (fderivWithin ℝ (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) (y, t)) (y, t) :=
        (hΦ.differentiableOn (by simp) (y, t) (interior_subset hmem)).hasFDerivWithinAt.hasFDerivAt
          (mem_interior_iff_mem_nhds.mp hmem)
      have hpath : HasDerivAt (fun s : ℝ => (y, s)) ((0 : ℝ), (1 : ℝ)) t :=
        hasDerivAt_prodMk (hasDerivAt_const t y) (hasDerivAt_id t)
      exact (hW_at.comp_hasDerivAt t hpath).mul (hΦ_at.comp_hasDerivAt t hpath)
    have hint1 : IntervalIntegrable (fun t => dWt y t * Φ y t) volume 0 T :=
      ((hdWt_cont.comp h1 fun t ht => ⟨hyIcc, ht⟩).mul
        (hΦ_cont.comp h1 fun t ht => ⟨hyIcc, ht⟩)).intervalIntegrable_of_Icc hT.le
    have hint2 : IntervalIntegrable (fun t => W y t * dΦt y t) volume 0 T :=
      ((hW_cont.comp h1 fun t ht => ⟨hyIcc, ht⟩).mul
        (hdΦt_cont.comp h1 fun t ht => ⟨hyIcc, ht⟩)).intervalIntegrable_of_Icc hT.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hprod_cont hderiv
      (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, hΦT y hyIcc, mul_zero, zero_sub] at hftc
    linarith
  have hcongr :
      ∫ y in a..b, ∫ t in (0 : ℝ)..T, W y t * dΦt y t =
        ∫ y in a..b, (-(W y 0 * Φ y 0) - ∫ t in (0 : ℝ)..T, dWt y t * Φ y t) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h1d
  rw [hcongr]
  have hi0 : IntervalIntegrable (fun y => -(W y 0 * Φ y 0)) volume a b := by
    have h1 : ContinuousOn (fun y => (y, (0 : ℝ))) (Icc a b) :=
      continuousOn_id.prodMk continuousOn_const
    exact (((hW_cont.comp h1 fun y hy => ⟨hy, left_mem_Icc.mpr hT.le⟩).mul
      (hΦ_cont.comp h1 fun y hy => ⟨hy, left_mem_Icc.mpr hT.le⟩)).neg).intervalIntegrable_of_Icc
      hab.le
  have hi1 : IntervalIntegrable (fun y => ∫ t in (0 : ℝ)..T, dWt y t * Φ y t) volume a b := by
    have hint_prod : Integrable (fun p : ℝ × ℝ => dWt p.1 p.2 * Φ p.1 p.2)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 T))) := by
      rw [Measure.prod_restrict]
      exact ((hdWt_cont.mul hΦ_cont).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    have hleft : IntegrableOn (fun y => ∫ t in Ioc 0 T, dWt y t * Φ y t) (Ioc a b) volume :=
      hint_prod.integral_prod_left
    exact hleft.congr_fun
      (fun y _ => (intervalIntegral.integral_of_le hT.le).symm) measurableSet_Ioc
  rw [intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_neg]

/-- On a closed rectangle `[a, b] × [0, T]`, a `C¹` function `G(y, t)` and a `C¹` function
`Φ(y, t)` satisfy the integrated-in-space IBP identity. -/
private lemma rect_ibp_space {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {G Φ : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (Icc a b ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T)) :
    let dGy : ℝ → ℝ → ℝ := fun y t =>
      fderivWithin ℝ (Function.uncurry G) (Icc a b ×ˢ Icc 0 T) (y, t) (1, 0)
    let dΦy : ℝ → ℝ → ℝ := fun y t =>
      fderivWithin ℝ (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) (y, t) (1, 0)
    ∀ t ∈ Ioo 0 T,
      ∫ y in a..b, G y t * dΦy y t =
        (G b t * Φ b t - G a t * Φ a t) - ∫ y in a..b, dGy y t * Φ y t := by
  intro dGy dΦy t ht
  have huniq : UniqueDiffOn ℝ (Icc a b ×ˢ Icc 0 T) :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc 0 T) := hG.continuousOn
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) := hΦ.continuousOn
  have hdGy_cont : ContinuousOn (Function.uncurry dGy) (Icc a b ×ˢ Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hG.continuousOn_fderivWithin huniq (by simp))
  have hdΦy_cont : ContinuousOn (Function.uncurry dΦy) (Icc a b ×ˢ Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hΦ.continuousOn_fderivWithin huniq (by simp))
  have htIcc : t ∈ Icc 0 T := Set.Ioo_subset_Icc_self ht
  have h1 : ContinuousOn (fun y => (y, t)) (Icc a b) := continuousOn_id.prodMk continuousOn_const
  have hprod_cont : ContinuousOn (fun y => G y t * Φ y t) (Icc a b) :=
    (hG_cont.comp h1 fun y hy => ⟨hy, htIcc⟩).mul (hΦ_cont.comp h1 fun y hy => ⟨hy, htIcc⟩)
  have hderiv : ∀ y ∈ Ioo a b,
      HasDerivAt (fun z => G z t * Φ z t) (dGy y t * Φ y t + G y t * dΦy y t) y := by
    intro y hy
    have hmem : (y, t) ∈ interior (Icc a b ×ˢ Icc 0 T) := by
      rw [interior_prod_eq, interior_Icc, interior_Icc]; exact ⟨hy, ht⟩
    have hG_at : HasFDerivAt (Function.uncurry G)
        (fderivWithin ℝ (Function.uncurry G) (Icc a b ×ˢ Icc 0 T) (y, t)) (y, t) :=
      (hG.differentiableOn (by simp) (y, t) (interior_subset hmem)).hasFDerivWithinAt.hasFDerivAt
        (mem_interior_iff_mem_nhds.mp hmem)
    have hΦ_at : HasFDerivAt (Function.uncurry Φ)
        (fderivWithin ℝ (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) (y, t)) (y, t) :=
      (hΦ.differentiableOn (by simp) (y, t) (interior_subset hmem)).hasFDerivWithinAt.hasFDerivAt
        (mem_interior_iff_mem_nhds.mp hmem)
    have hpath : HasDerivAt (fun z : ℝ => (z, t)) ((1 : ℝ), (0 : ℝ)) y :=
      hasDerivAt_prodMk (hasDerivAt_id y) (hasDerivAt_const y t)
    have hG_d : HasDerivAt (fun z => G z t) (dGy y t) y := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hG_at.comp_hasDerivAt y hpath
    have hΦ_d : HasDerivAt (fun z => Φ z t) (dΦy y t) y := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hΦ_at.comp_hasDerivAt y hpath
    exact hG_d.mul hΦ_d
  have hint1 : IntervalIntegrable (fun y => dGy y t * Φ y t) volume a b :=
    ((hdGy_cont.comp h1 fun y hy => ⟨hy, htIcc⟩).mul
      (hΦ_cont.comp h1 fun y hy => ⟨hy, htIcc⟩)).intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable (fun y => G y t * dΦy y t) volume a b :=
    ((hG_cont.comp h1 fun y hy => ⟨hy, htIcc⟩).mul
      (hdΦy_cont.comp h1 fun y hy => ⟨hy, htIcc⟩)).intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hprod_cont hderiv
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- On one side (`Icc a b ×ˢ Icc 0 T`), the weak-solution integral integrates by parts to the
interior PDE residual plus the boundary terms at `t = 0` and `y = a, b`. -/
private lemma side_green_identity {T a b : ℝ} (hT : 0 < T) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    {v : E 1 → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (Function.uncurry v)
      ((fun p : ℝ × ℝ => (e1 (p.1 + γ p.2), p.2)) '' (Icc a b ×ˢ Icc 0 T)))
    (hv_open : ∀ y ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (Function.uncurry v) (e1 (y + γ t), t))
    {φ : E 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφT : ∀ y ∈ Icc a b, φ (spacetimePoint (e1 (y + γ T)) T) = 0) :
    let U : ℝ → ℝ → ℝ := fun y t => v (e1 (y + γ t)) t
    let Φ : ℝ → ℝ → ℝ := fun y t => φ (spacetimePoint (e1 (y + γ t)) t)
    let R_res : ℝ → ℝ → ℝ := fun y t =>
      deriv (fun s => v (e1 (y + γ t)) s) t +
        partialDeriv 0 (fun z => f (v z t)) (e1 (y + γ t))
    ∫ t in Ioo 0 T, ∫ y in a..b,
      (U y t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
        f (U y t) * partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t)) =
      -(∫ y in a..b, U y 0 * Φ y 0) +
      (∫ t in Ioo 0 T,
        ((f (U b t) - deriv γ t * U b t) * Φ b t - (f (U a t) - deriv γ t * U a t) * Φ a t)) -
      ∫ t in Ioo 0 T, ∫ y in a..b, R_res y t * Φ y t := by
  intro U Φ R_res
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hΨ_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (e1 (p.1 + γ p.2), p.2)) (Icc a b ×ˢ Icc 0 T) := by
    have hγ_p : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => γ p.2) (Icc a b ×ˢ Icc 0 T) :=
      hγ.comp contDiffOn_snd (fun _ hp => hp.2)
    exact (e1.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_fst.add hγ_p)).prodMk
      contDiffOn_snd
  have hU_cd : ContDiffOn ℝ 1 (Function.uncurry U) (Icc a b ×ˢ Icc 0 T) :=
    hv.comp hΨ_cd (fun p hp => ⟨p, hp, rfl⟩)
  have hΦ_cd : ContDiffOn ℝ 1 (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hγ_p : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => γ p.2) (Icc a b ×ˢ Icc 0 T) :=
      hγ.comp contDiffOn_snd (fun _ hp => hp.2)
    have hmap : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => spacetimePoint (e1 (p.1 + γ p.2)) p.2)
        (Icc a b ×ˢ Icc 0 T) :=
      spacetimeEquiv1.contDiff.comp_contDiffOn ((contDiffOn_fst.add hγ_p).prodMk contDiffOn_snd)
    exact hφ1.comp_contDiffOn hmap
  have hγ'_cont : ContinuousOn (derivWithin γ (Icc 0 T)) (Icc 0 T) :=
    continuousOn_derivWithin_Icc hT hγ
  have hG_cd : ContDiffOn ℝ 1 (Function.uncurry (fun y t => f (U y t))) (Icc a b ×ˢ Icc 0 T) :=
    hf.comp_contDiffOn hU_cd
  have huniq : UniqueDiffOn ℝ (Icc a b ×ˢ Icc 0 T) :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  let dUt : ℝ → ℝ → ℝ := fun y t =>
    fderivWithin ℝ (Function.uncurry U) (Icc a b ×ˢ Icc 0 T) (y, t) (0, 1)
  let dUy : ℝ → ℝ → ℝ := fun y t =>
    fderivWithin ℝ (Function.uncurry U) (Icc a b ×ˢ Icc 0 T) (y, t) (1, 0)
  let dΦt : ℝ → ℝ → ℝ := fun y t =>
    fderivWithin ℝ (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) (y, t) (0, 1)
  let dΦy : ℝ → ℝ → ℝ := fun y t =>
    fderivWithin ℝ (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) (y, t) (1, 0)
  let dfUy : ℝ → ℝ → ℝ := fun y t =>
    fderivWithin ℝ (Function.uncurry (fun y t => f (U y t))) (Icc a b ×ˢ Icc 0 T) (y, t) (1, 0)
  have hinterior : ∀ t ∈ Ioo 0 T, ∀ y ∈ Ioo a b,
      dΦt y t = partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          deriv γ t * partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t) ∧
      dΦy y t = partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t) ∧
      dUt y t - deriv γ t * dUy y t + dfUy y t = R_res y t := by
    intro t ht y hy
    have hmem : (y, t) ∈ interior (Icc a b ×ˢ Icc 0 T) := by
      rw [interior_prod_eq, interior_Icc, interior_Icc]; exact ⟨hy, ht⟩
    have hnhds : Icc a b ×ˢ Icc 0 T ∈ nhds (y, t) := mem_interior_iff_mem_nhds.mp hmem
    have hγ_at : HasDerivAt γ (deriv γ t) t := by
      have ht_int : t ∈ interior (Icc 0 T) := by rw [interior_Icc]; exact ht
      exact ((hγ.differentiableOn (by simp) t (Set.Ioo_subset_Icc_self ht)).differentiableAt
        (mem_interior_iff_mem_nhds.mp ht_int)).hasDerivAt
    have hΦ_at : HasFDerivAt (Function.uncurry Φ)
        (fderivWithin ℝ (Function.uncurry Φ) (Icc a b ×ˢ Icc 0 T) (y, t)) (y, t) :=
      (hΦ_cd.differentiableOn (by simp) (y, t) (interior_subset hmem)).hasFDerivWithinAt.hasFDerivAt
        hnhds
    have hU_at : HasFDerivAt (Function.uncurry U)
        (fderivWithin ℝ (Function.uncurry U) (Icc a b ×ˢ Icc 0 T) (y, t)) (y, t) :=
      (hU_cd.differentiableOn (by simp) (y, t) (interior_subset hmem)).hasFDerivWithinAt.hasFDerivAt
        hnhds
    have hfU_at : HasFDerivAt (Function.uncurry (fun y t => f (U y t)))
        (fderivWithin ℝ (Function.uncurry (fun y t => f (U y t)))
          (Icc a b ×ˢ Icc 0 T) (y, t)) (y, t) :=
      (hG_cd.differentiableOn (by simp) (y, t) (interior_subset hmem)).hasFDerivWithinAt.hasFDerivAt
        hnhds
    have hpath_t : HasDerivAt (fun s : ℝ => (y, s)) ((0 : ℝ), (1 : ℝ)) t :=
      hasDerivAt_prodMk (hasDerivAt_const t y) (hasDerivAt_id t)
    have hpath_y : HasDerivAt (fun z : ℝ => (z, t)) ((1 : ℝ), (0 : ℝ)) y :=
      hasDerivAt_prodMk (hasDerivAt_id y) (hasDerivAt_const y t)
    have hdΦt_hd : HasDerivAt (fun s => Φ y s) (dΦt y t) t := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hΦ_at.comp_hasDerivAt t hpath_t
    have hdΦy_hd : HasDerivAt (fun z => Φ z t) (dΦy y t) y := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hΦ_at.comp_hasDerivAt y hpath_y
    have hdUt_hd : HasDerivAt (fun s => U y s) (dUt y t) t := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hU_at.comp_hasDerivAt t hpath_t
    have hdUy_hd : HasDerivAt (fun z => U z t) (dUy y t) y := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hU_at.comp_hasDerivAt y hpath_y
    have hdfUy_hd : HasDerivAt (fun z => f (U z t)) (dfUy y t) y := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hfU_at.comp_hasDerivAt y hpath_y
    have hsp_t : HasDerivAt (fun s => spacetimePoint (e1 (y + γ s)) s)
        (deriv γ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
      have harg : HasDerivAt (fun s => (y + γ s, s)) (deriv γ t, (1 : ℝ)) t :=
        hasDerivAt_prodMk (hγ_at.const_add y) (hasDerivAt_id t)
      have hvec : spacetimeEquiv1 (deriv γ t, (1 : ℝ)) =
          deriv γ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;>
          simp [spacetimeEquiv1_apply, spacetimePoint_zero, spacetimePoint_one, e1_coord]
      rw [← hvec]
      exact (spacetimeEquiv1.hasFDerivAt.comp_hasDerivAt t harg)
    have hΦt_chain : HasDerivAt (fun s => Φ y s)
        (partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          deriv γ t * partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t)) t := by
      let g : ℝ → E 2 := fun s => spacetimePoint (e1 (y + γ s)) s
      have hsp_g : HasDerivAt g
          (deriv γ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := hsp_t
      have hc : HasDerivAt (fun s => Φ y s)
          (fderiv ℝ φ (g t)
            (deriv γ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
              EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) t := by
        simpa only [Function.comp_def, g, Φ] using
          (hφ_diff (g t)).hasFDerivAt.comp_hasDerivAt t hsp_g
      convert hc using 1
      simp only [g, map_add, map_smul, smul_eq_mul, partialDeriv, Fin.succ_zero_eq_one]
      ring
    have hΦy_chain : HasDerivAt (fun z => Φ z t)
        (partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t)) y := by
      have hc := (hasDerivAt_spacetime_x hφ_diff (y + γ t) t).comp y
        ((hasDerivAt_id y).add_const (γ t))
      simpa only [Function.comp_def, Φ, id_eq, mul_one] using hc
    have hv_at := hv_open y hy t ht
    have hv_t_hd : HasDerivAt (fun s => v (e1 (y + γ t)) s)
        (fderiv ℝ (Function.uncurry v) (e1 (y + γ t), t) (0, 1)) t := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hv_at.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_prodMk (hasDerivAt_const t (e1 (y + γ t))) (hasDerivAt_id t))
    have hv_x_hd : HasDerivAt (fun z => v (e1 z) t)
        (fderiv ℝ (Function.uncurry v) (e1 (y + γ t), t) (e1 1, 0)) (y + γ t) := by
      have h1 : HasDerivAt (fun z : ℝ => e1 z) (e1 1) (y + γ t) :=
        e1.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (y + γ t) (hasDerivAt_id (y + γ t))
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hv_at.hasFDerivAt.comp_hasDerivAt (y + γ t)
          (hasDerivAt_prodMk h1 (hasDerivAt_const (y + γ t) t))
    have hUt_chain : HasDerivAt (fun s => U y s)
        (deriv γ t * fderiv ℝ (Function.uncurry v) (e1 (y + γ t), t) (e1 1, 0) +
          fderiv ℝ (Function.uncurry v) (e1 (y + γ t), t) (0, 1)) t := by
      have harg : HasDerivAt (fun s => (e1 (y + γ s), s)) (deriv γ t • e1 1, (1 : ℝ)) t := by
        have h2 : HasDerivAt (fun s => y + γ s) (deriv γ t) t := hγ_at.const_add y
        have h3 : HasDerivAt (fun s => e1 (y + γ s)) (deriv γ t • e1 1) t := by
          have h : HasDerivAt (fun s => e1 (y + γ s)) (e1 (deriv γ t)) t :=
            e1.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h2
          rwa [show e1 (deriv γ t) = deriv γ t • e1 1 by
            rw [← map_smul, smul_eq_mul, mul_one]] at h
        exact hasDerivAt_prodMk h3 (hasDerivAt_id t)
      let g : ℝ → E 1 × ℝ := fun s => (e1 (y + γ s), s)
      have harg_g : HasDerivAt g (deriv γ t • e1 1, (1 : ℝ)) t := harg
      have hv_g : HasFDerivAt (Function.uncurry v) (fderiv ℝ (Function.uncurry v) (g t)) (g t) :=
        hv_at.hasFDerivAt
      have hc : HasDerivAt (fun s => U y s)
          (fderiv ℝ (Function.uncurry v) (g t) (deriv γ t • e1 1, (1 : ℝ))) t := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, g, U] using
          hv_g.comp_hasDerivAt t harg_g
      convert hc using 1
      have hvec : (deriv γ t • e1 1, (1 : ℝ)) =
          deriv γ t • (e1 1, (0 : ℝ)) + ((0 : E 1), (1 : ℝ)) := by ext <;> simp
      rw [hvec, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul]
    have hUy_chain : HasDerivAt (fun z => U z t)
        (fderiv ℝ (Function.uncurry v) (e1 (y + γ t), t) (e1 1, 0)) y := by
      have hc := hv_x_hd.comp y ((hasDerivAt_id y).add_const (γ t))
      simpa only [Function.comp_def, U, id_eq, mul_one] using hc
    have hfv_diff : DifferentiableAt ℝ (fun z => f (v z t)) (e1 (y + γ t)) := by
      have hv_z : DifferentiableAt ℝ (fun z => v z t) (e1 (y + γ t)) := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
          hv_at.comp (e1 (y + γ t))
            ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) t))
      exact (hf.differentiable (by simp) _).comp (e1 (y + γ t)) hv_z
    have hdfUy_chain : HasDerivAt (fun z => f (U z t))
        (partialDeriv 0 (fun z => f (v z t)) (e1 (y + γ t))) y := by
      have hc := (hasDerivAt_e1_comp hfv_diff).comp y ((hasDerivAt_id y).add_const (γ t))
      simpa only [Function.comp_def, U, id_eq, mul_one] using hc
    refine ⟨hdΦt_hd.unique hΦt_chain, hdΦy_hd.unique hΦy_chain, ?_⟩
    dsimp only [R_res]
    rw [hdUt_hd.unique hUt_chain, hdUy_hd.unique hUy_chain, hdfUy_hd.unique hdfUy_chain,
      ← hv_t_hd.deriv]
    ring
  have hibp_t := rect_ibp_time hab hT hU_cd hΦ_cd hφT
  have hibp_f := rect_ibp_space hab hT hG_cd hΦ_cd
  have hibp_u := rect_ibp_space hab hT hU_cd hΦ_cd
  have hdΦt_c : ContinuousOn (Function.uncurry dΦt) (Icc a b ×ˢ Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      (hΦ_cd.continuousOn_fderivWithin huniq (by simp))
  have hdΦy_c : ContinuousOn (Function.uncurry dΦy) (Icc a b ×ˢ Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hΦ_cd.continuousOn_fderivWithin huniq (by simp))
  have hdUt_c : ContinuousOn (Function.uncurry dUt) (Icc a b ×ˢ Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      (hU_cd.continuousOn_fderivWithin huniq (by simp))
  have hdUy_c : ContinuousOn (Function.uncurry dUy) (Icc a b ×ˢ Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hU_cd.continuousOn_fderivWithin huniq (by simp))
  have hdfUy_c : ContinuousOn (Function.uncurry dfUy) (Icc a b ×ˢ Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hG_cd.continuousOn_fderivWithin huniq (by simp))
  have hlhs_congr :
      ∫ t in Ioo 0 T, ∫ y in a..b,
        (U y t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          f (U y t) * partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t)) =
      ∫ t in Ioo 0 T,
        ((∫ y in a..b, U y t * dΦt y t) +
          ((∫ y in a..b, f (U y t) * dΦy y t) - deriv γ t * ∫ y in a..b, U y t * dΦy y t)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have htIcc : t ∈ Icc 0 T := Set.Ioo_subset_Icc_self ht
    have h1 : ContinuousOn (fun y => (y, t)) (Icc a b) := continuousOn_id.prodMk continuousOn_const
    have hi1 : IntervalIntegrable (fun y => U y t * dΦt y t) volume a b :=
      ((hU_cd.continuousOn.comp h1 fun y hy => ⟨hy, htIcc⟩).mul
        (hdΦt_c.comp h1 fun y hy => ⟨hy, htIcc⟩)).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun y => f (U y t) * dΦy y t) volume a b :=
      ((hG_cd.continuousOn.comp h1 fun y hy => ⟨hy, htIcc⟩).mul
        (hdΦy_c.comp h1 fun y hy => ⟨hy, htIcc⟩)).intervalIntegrable_of_Icc hab.le
    have hi3 : IntervalIntegrable (fun y => deriv γ t * (U y t * dΦy y t)) volume a b :=
      (((hU_cd.continuousOn.comp h1 fun y hy => ⟨hy, htIcc⟩).mul
        (hdΦy_c.comp h1 fun y hy => ⟨hy, htIcc⟩)).intervalIntegrable_of_Icc hab.le).const_mul _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi2 hi3,
      ← intervalIntegral.integral_add hi1 (hi2.sub hi3),
      intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    obtain ⟨h1', h2', _⟩ := hinterior t ht y hy
    rw [h1', h2']
    ring
  rw [hlhs_congr]
  have hbound_congr :
      ∀ t ∈ Ioo 0 T,
        ((∫ y in a..b, f (U y t) * dΦy y t) - deriv γ t * ∫ y in a..b, U y t * dΦy y t) =
        ((f (U b t) - deriv γ t * U b t) * Φ b t - (f (U a t) - deriv γ t * U a t) * Φ a t) -
        (∫ y in a..b, (dfUy y t - deriv γ t * dUy y t) * Φ y t) := by
    intro t ht
    have htIcc : t ∈ Icc 0 T := Set.Ioo_subset_Icc_self ht
    have h1 : ContinuousOn (fun y => (y, t)) (Icc a b) := continuousOn_id.prodMk continuousOn_const
    have hi_f : IntervalIntegrable (fun y => dfUy y t * Φ y t) volume a b :=
      ((hdfUy_c.comp h1 fun y hy => ⟨hy, htIcc⟩).mul
        (hΦ_cd.continuousOn.comp h1 fun y hy => ⟨hy, htIcc⟩)).intervalIntegrable_of_Icc hab.le
    have hi_u : IntervalIntegrable (fun y => deriv γ t * (dUy y t * Φ y t)) volume a b :=
      (((hdUy_c.comp h1 fun y hy => ⟨hy, htIcc⟩).mul
        (hΦ_cd.continuousOn.comp h1 fun y hy => ⟨hy, htIcc⟩)).intervalIntegrable_of_Icc
        hab.le).const_mul _
    rw [hibp_f t ht, hibp_u t ht]
    have hsub_int :
        (∫ y in a..b, (dfUy y t - deriv γ t * dUy y t) * Φ y t) =
          (∫ y in a..b, dfUy y t * Φ y t) - deriv γ t * ∫ y in a..b, dUy y t * Φ y t := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_f hi_u]
      refine intervalIntegral.integral_congr fun y _ => by ring
    rw [hsub_int]
    ring
  have hderiv_eq : ∀ t ∈ Ioo 0 T, deriv γ t = derivWithin γ (Icc 0 T) t := fun t ht =>
    (derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc]; exact ht))).symm
  have hrect_int : ∀ (F : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 T) →
      IntegrableOn (fun t => ∫ y in a..b, F y t) (Ioo 0 T) volume := by
    intro F hF
    have hprod : Integrable (Function.uncurry F)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 T))) := by
      rw [Measure.prod_restrict]
      exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hright : IntegrableOn (fun t => ∫ y in Ioc a b, F y t) (Ioc 0 T) volume :=
      hprod.integral_prod_right
    exact (hright.mono_set Set.Ioo_subset_Ioc_self).congr_fun
      (fun t _ => (intervalIntegral.integral_of_le hab.le).symm) measurableSet_Ioo
  have hint_t1 := hrect_int (fun y t => U y t * dΦt y t) (hU_cd.continuousOn.mul hdΦt_c)
  have hint_t2 := hrect_int (fun y t => dUt y t * Φ y t) (hdUt_c.mul hΦ_cd.continuousOn)
  have hint_bdry : IntegrableOn (fun t =>
      (f (U b t) - deriv γ t * U b t) * Φ b t - (f (U a t) - deriv γ t * U a t) * Φ a t)
      (Ioo 0 T) volume := by
    have hcont : ContinuousOn (fun t =>
        (f (U b t) - derivWithin γ (Icc 0 T) t * U b t) * Φ b t -
        (f (U a t) - derivWithin γ (Icc 0 T) t * U a t) * Φ a t) (Icc 0 T) := by
      have hb1 : ContinuousOn (fun t => (b, t)) (Icc 0 T) :=
        continuousOn_const.prodMk continuousOn_id
      have ha1 : ContinuousOn (fun t => (a, t)) (Icc 0 T) :=
        continuousOn_const.prodMk continuousOn_id
      have hUb := hU_cd.continuousOn.comp hb1 fun t ht => ⟨right_mem_Icc.mpr hab.le, ht⟩
      have hUa := hU_cd.continuousOn.comp ha1 fun t ht => ⟨left_mem_Icc.mpr hab.le, ht⟩
      have hΦb := hΦ_cd.continuousOn.comp hb1 fun t ht => ⟨right_mem_Icc.mpr hab.le, ht⟩
      have hΦa := hΦ_cd.continuousOn.comp ha1 fun t ht => ⟨left_mem_Icc.mpr hab.le, ht⟩
      have hfUb := hG_cd.continuousOn.comp hb1 fun t ht => ⟨right_mem_Icc.mpr hab.le, ht⟩
      have hfUa := hG_cd.continuousOn.comp ha1 fun t ht => ⟨left_mem_Icc.mpr hab.le, ht⟩
      exact ((hfUb.sub (hγ'_cont.mul hUb)).mul hΦb).sub ((hfUa.sub (hγ'_cont.mul hUa)).mul hΦa)
    exact ((hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun t ht => by simp only [hderiv_eq t ht]) measurableSet_Ioo
  have hint_sp : IntegrableOn (fun t =>
      ∫ y in a..b, (dfUy y t - deriv γ t * dUy y t) * Φ y t) (Ioo 0 T) volume := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        (dfUy p.1 p.2 - derivWithin γ (Icc 0 T) p.2 * dUy p.1 p.2) * Φ p.1 p.2)
        (Icc a b ×ˢ Icc 0 T) :=
      (hdfUy_c.sub ((hγ'_cont.comp continuousOn_snd
        fun (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc 0 T) => hp.2).mul hdUy_c)).mul
        hΦ_cd.continuousOn
    exact (hrect_int (fun y t => (dfUy y t - derivWithin γ (Icc 0 T) t * dUy y t) * Φ y t)
      hcont).congr_fun
      (fun t ht => intervalIntegral.integral_congr fun y _ => by simp only [hderiv_eq t ht])
      measurableSet_Ioo
  have hcongr2 :
      ∫ t in Ioo 0 T,
        ((∫ y in a..b, U y t * dΦt y t) +
          ((∫ y in a..b, f (U y t) * dΦy y t) - deriv γ t * ∫ y in a..b, U y t * dΦy y t)) =
      ∫ t in Ioo 0 T,
        ((∫ y in a..b, U y t * dΦt y t) +
          (((f (U b t) - deriv γ t * U b t) * Φ b t - (f (U a t) - deriv γ t * U a t) * Φ a t) -
            ∫ y in a..b, (dfUy y t - deriv γ t * dUy y t) * Φ y t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hbound_congr t ht]
  have hint_bs : IntegrableOn (fun t =>
      ((f (U b t) - deriv γ t * U b t) * Φ b t - (f (U a t) - deriv γ t * U a t) * Φ a t) -
        ∫ y in a..b, (dfUy y t - deriv γ t * dUy y t) * Φ y t) (Ioo 0 T) volume :=
    hint_bdry.sub hint_sp
  rw [hcongr2, integral_add hint_t1 hint_bs, integral_sub hint_bdry hint_sp]
  have hibp_t' :
      ∫ t in Ioo 0 T, ∫ y in a..b, U y t * dΦt y t =
        -(∫ y in a..b, U y 0 * Φ y 0) - ∫ t in Ioo 0 T, ∫ y in a..b, dUt y t * Φ y t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_of_le hT.le]
    exact hibp_t
  have hcomb :
      (∫ t in Ioo 0 T, ∫ y in a..b, dUt y t * Φ y t) +
        (∫ t in Ioo 0 T, ∫ y in a..b, (dfUy y t - deriv γ t * dUy y t) * Φ y t) =
      ∫ t in Ioo 0 T, ∫ y in a..b, R_res y t * Φ y t := by
    rw [← integral_add hint_t2 hint_sp]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have htIcc : t ∈ Icc 0 T := Set.Ioo_subset_Icc_self ht
    have h1 : ContinuousOn (fun y => (y, t)) (Icc a b) := continuousOn_id.prodMk continuousOn_const
    have hi1 : IntervalIntegrable (fun y => dUt y t * Φ y t) volume a b :=
      ((hdUt_c.comp h1 fun y hy => ⟨hy, htIcc⟩).mul
        (hΦ_cd.continuousOn.comp h1 fun y hy => ⟨hy, htIcc⟩)).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun y => (dfUy y t - deriv γ t * dUy y t) * Φ y t)
        volume a b :=
      (((hdfUy_c.comp h1 fun y hy => ⟨hy, htIcc⟩).sub
          ((hdUy_c.comp h1 fun y hy => ⟨hy, htIcc⟩).const_mul _)).mul
        (hΦ_cd.continuousOn.comp h1 fun y hy => ⟨hy, htIcc⟩)).intervalIntegrable_of_Icc hab.le
    rw [← intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    obtain ⟨_, _, hres⟩ := hinterior t ht y hy
    rw [← hres]
    ring
  rw [hibp_t']
  linarith

/-- Continuity of the PDE residual `u_t + (f(u))_x` at any point `(x₀, t₀)` off the shock curve. -/
private lemma continuousAt_pde_res_of_ne {T : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    {u uMinus uPlus : E 1 → ℝ → ℝ}
    (hMinus : ContDiffOn ℝ 1 (Function.uncurry uMinus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ p.1 0 ≤ γ p.2})
    (hPlus : ContDiffOn ℝ 1 (Function.uncurry uPlus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ γ p.2 ≤ p.1 0})
    (hMinus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → x 0 < γ t → u x t = uMinus x t)
    (hPlus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → γ t < x 0 → u x t = uPlus x t)
    {x₀ : E 1} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (hne : x₀ 0 ≠ γ t₀) :
    ContinuousAt (Function.uncurry fun x t =>
      deriv (fun s => u x s) t + partialDeriv 0 (fun y => f (u y t)) x) (x₀, t₀) := by
  have haux : ∀ (v : E 1 → ℝ → ℝ) (S : Set (E 1 × ℝ)),
      IsOpen S → (x₀, t₀) ∈ S → ContDiffOn ℝ 1 (Function.uncurry v) S →
      (∀ p ∈ S, u p.1 p.2 = v p.1 p.2) →
      ContinuousAt (Function.uncurry fun x t =>
        deriv (fun s => u x s) t + partialDeriv 0 (fun y => f (u y t)) x) (x₀, t₀) := by
    intro v S hS_open hmem hv_cd huv
    have hcont_df := hv_cd.continuousOn_fderivWithin hS_open.uniqueDiffOn (by simp)
    have hct : ContinuousAt (fun p : E 1 × ℝ => fderiv ℝ (Function.uncurry v) p (0, 1))
        (x₀, t₀) := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : E 1), (1 : ℝ))).continuous.comp_continuousOn
        hcont_df).continuousAt (hS_open.mem_nhds hmem)
      refine h1.congr ?_
      filter_upwards [hS_open.mem_nhds hmem] with p hp
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
        fderivWithin_of_isOpen hS_open hp]
    have hcx : ContinuousAt
        (fun p : E 1 × ℝ =>
          deriv f (v p.1 p.2) *
            fderiv ℝ (Function.uncurry v) p (EuclideanSpace.single 0 1, 0)) (x₀, t₀) := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        hcont_df).continuousAt (hS_open.mem_nhds hmem)
      have h1' : ContinuousAt
          (fun p : E 1 × ℝ =>
            fderiv ℝ (Function.uncurry v) p (EuclideanSpace.single 0 1, 0)) (x₀, t₀) := by
        refine h1.congr ?_
        filter_upwards [hS_open.mem_nhds hmem] with p hp
        simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
          fderivWithin_of_isOpen hS_open hp]
      exact ((hf.continuous_deriv le_rfl).continuousAt.comp
        (hv_cd.continuousOn.continuousAt (hS_open.mem_nhds hmem))).mul h1'
    refine (hct.add hcx).congr ?_
    filter_upwards [hS_open.mem_nhds hmem] with p hp
    have hv_at : DifferentiableAt ℝ (Function.uncurry v) p :=
      (hv_cd.differentiableOn (by simp) p hp).differentiableAt (hS_open.mem_nhds hp)
    have hev_t : (fun s => u p.1 s) =ᶠ[nhds p.2] (fun s => v p.1 s) := by
      have hnh := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hS_open.mem_nhds hp)
      filter_upwards [hnh] with s hs
      exact huv (p.1, s) hs
    have hev_x : (fun z => f (u z p.2)) =ᶠ[nhds p.1] (fun z => f (v z p.2)) := by
      have hnh := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hS_open.mem_nhds hp)
      filter_upwards [hnh] with z hz
      exact congrArg f (huv (z, p.2) hz)
    have hdt : deriv (fun s => v p.1 s) p.2 = fderiv ℝ (Function.uncurry v) p (0, 1) := by
      have hd : HasDerivAt (fun s => v p.1 s) (fderiv ℝ (Function.uncurry v) p (0, 1)) p.2 := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
          hv_at.hasFDerivAt.comp_hasDerivAt p.2
            (hasDerivAt_prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
      exact hd.deriv
    have hdx : partialDeriv 0 (fun z => f (v z p.2)) p.1 =
        deriv f (v p.1 p.2) * fderiv ℝ (Function.uncurry v) p (EuclideanSpace.single 0 1, 0) := by
      have h1 : HasFDerivAt (fun z => v z p.2)
          ((fderiv ℝ (Function.uncurry v) p).comp
            ((ContinuousLinearMap.id ℝ (E 1)).prod (0 : E 1 →L[ℝ] ℝ))) p.1 := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
          hv_at.hasFDerivAt.comp p.1
            ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
      have h2 : HasFDerivAt (fun z => f (v z p.2))
          (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (v p.1 p.2))).comp
            ((fderiv ℝ (Function.uncurry v) p).comp
              ((ContinuousLinearMap.id ℝ (E 1)).prod (0 : E 1 →L[ℝ] ℝ))))) p.1 :=
        ((hf.differentiable (by simp) (v p.1 p.2)).hasDerivAt.hasFDerivAt).comp p.1 h1
      rw [partialDeriv, h2.fderiv]
      simp [mul_comm]
    have hdx_u : partialDeriv 0 (fun y => f (u y p.2)) p.1 =
        partialDeriv 0 (fun z => f (v z p.2)) p.1 := by
      simp only [partialDeriv, hev_x.fderiv_eq]
    dsimp only [Pi.add_apply, Function.uncurry]
    rw [hev_t.deriv_eq, hdt, hdx_u, hdx]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hopen : IsOpen {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ p.1 0 < γ p.2} := by
      rw [Metric.isOpen_iff]
      intro p ⟨hp2, hplt⟩
      have hcγ := hγ.continuousOn.continuousAt
        (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc]; exact hp2))
      have hcd : ContinuousAt (fun q : E 1 × ℝ => γ q.2 - q.1 0) p :=
        (hcγ.comp continuous_snd.continuousAt).sub
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt.comp
            continuous_fst.continuousAt)
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp2)
          (hcd.eventually (Ioi_mem_nhds (sub_pos.mpr hplt))))
      exact ⟨ε, hε, fun q hq => ⟨(hb hq).1, sub_pos.mp (hb hq).2⟩⟩
    exact haux uMinus _ hopen ⟨ht₀, hlt⟩
      (hMinus.mono fun p hp => ⟨Set.Ioo_subset_Icc_self hp.1, hp.2.le⟩)
      (fun p hp => hMinus_eq p.1 p.2 (Set.Ioo_subset_Ico_self hp.1) hp.2)
  · have hopen : IsOpen {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ γ p.2 < p.1 0} := by
      rw [Metric.isOpen_iff]
      intro p ⟨hp2, hpgt⟩
      have hcγ := hγ.continuousOn.continuousAt
        (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc]; exact hp2))
      have hcd : ContinuousAt (fun q : E 1 × ℝ => q.1 0 - γ q.2) p :=
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt.comp
          continuous_fst.continuousAt).sub (hcγ.comp continuous_snd.continuousAt)
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp2)
          (hcd.eventually (Ioi_mem_nhds (sub_pos.mpr hpgt))))
      exact ⟨ε, hε, fun q hq => ⟨(hb hq).1, sub_pos.mp (hb hq).2⟩⟩
    exact haux uPlus _ hopen ⟨ht₀, hgt⟩
      (hPlus.mono fun p hp => ⟨Set.Ioo_subset_Icc_self hp.1, hp.2.le⟩)
      (fun p hp => hPlus_eq p.1 p.2 (Set.Ioo_subset_Ico_self hp.1) hp.2)

/-- Master Rankine–Hugoniot Green's identity for any test function `φ` on
`spacetimeTestDomain T`. -/
private lemma rankine_hugoniot_master {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    {u uMinus uPlus : E 1 → ℝ → ℝ}
    (hMinus : ContDiffOn ℝ 1 (Function.uncurry uMinus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ p.1 0 ≤ γ p.2})
    (hPlus : ContDiffOn ℝ 1 (Function.uncurry uPlus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ γ p.2 ≤ p.1 0})
    (hMinus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → x 0 < γ t → u x t = uMinus x t)
    (hPlus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → γ t < x 0 → u x t = uPlus x t)
    {φ : E 2 → ℝ} (hφ : IsTestFunctionOn (spacetimeTestDomain T) φ) :
    ∃ R : ℝ, 0 < R ∧
      (∀ t ∈ Icc 0 T, ∀ y : ℝ, R ≤ |y| → φ (spacetimePoint (e1 (y + γ t)) t) = 0) ∧
      ((∫ t in Ioo 0 T, ∫ x : E 1,
          (u x t * partialDeriv 0 φ (spacetimePoint x t) +
            ∑ i : Fin 1, EuclideanSpace.single 0 (f (u x t)) i *
              partialDeriv i.succ φ (spacetimePoint x t))) +
          ∫ x : E 1, u x 0 * φ (spacetimePoint x 0) =
        -(∫ t in Ioo 0 T, ∫ y in (-R)..0,
            (deriv (fun s => u (e1 (y + γ t)) s) t +
              partialDeriv 0 (fun z => f (u z t)) (e1 (y + γ t))) *
              φ (spacetimePoint (e1 (y + γ t)) t)) -
        (∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
            (deriv (fun s => u (e1 (y + γ t)) s) t +
              partialDeriv 0 (fun z => f (u z t)) (e1 (y + γ t))) *
              φ (spacetimePoint (e1 (y + γ t)) t)) +
        ∫ t in Ioo 0 T,
          (deriv γ t * (uPlus (e1 (γ t)) t - uMinus (e1 (γ t)) t) -
            (f (uPlus (e1 (γ t)) t) - f (uMinus (e1 (γ t)) t))) *
            φ (spacetimePoint (e1 (γ t)) t)) := by
  rcases hφ with ⟨hφ_cd, hφ_supp, hφ_sub⟩
  obtain ⟨Mφ, hMφ⟩ := hφ_supp.isBounded.subset_closedBall (0 : E 2)
  obtain ⟨Mγ, hMγ⟩ :=
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max Mφ 0 + max Mγ 0 + 1
  have hR : 0 < R := by positivity
  have hφ_not_tsupp : ∀ t ∈ Icc 0 T, ∀ y : ℝ, R ≤ |y| →
      spacetimePoint (e1 (y + γ t)) t ∉ tsupport φ := by
    intro t ht y hy hmem
    have hnorm : ‖spacetimePoint (e1 (y + γ t)) t‖ ≤ Mφ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hMφ hmem
    have hcoord : |y + γ t| ≤ ‖spacetimePoint (e1 (y + γ t)) t‖ := by
      have h1 := PiLp.norm_apply_le (spacetimePoint (e1 (y + γ t)) t) (1 : Fin 2)
      simpa [spacetimePoint_one, e1_coord] using h1
    have hγ_le : |γ t| ≤ Mγ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hMγ ⟨t, ht, rfl⟩
    have htri : |y| ≤ |y + γ t| + |γ t| := by
      have := abs_add_le (y + γ t) (-γ t); simpa [abs_neg] using this
    have : Mφ ≤ max Mφ 0 := le_max_left _ _
    have : Mγ ≤ max Mγ 0 := le_max_left _ _
    dsimp only [R] at hy
    linarith
  have hφ_zero_far : ∀ t ∈ Icc 0 T, ∀ y : ℝ, R ≤ |y| →
      φ (spacetimePoint (e1 (y + γ t)) t) = 0 :=
    fun t ht y hy => image_eq_zero_of_notMem_tsupport (hφ_not_tsupp t ht y hy)
  have hφT : ∀ y : ℝ, φ (spacetimePoint (e1 (y + γ T)) T) = 0 := by
    intro y
    by_contra hne
    have hmem := hφ_sub (subset_tsupport φ hne)
    simp [spacetimeTestDomain, spacetimePoint_zero] at hmem
  have hopen_minus : IsOpen {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ p.1 0 < γ p.2} := by
    rw [Metric.isOpen_iff]
    intro p ⟨hp2, hplt⟩
    have hcont_γ := hγ.continuousOn.continuousAt
      (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc]; exact hp2))
    have hcont_diff : ContinuousAt (fun q : E 1 × ℝ => γ q.2 - q.1 0) p :=
      (hcont_γ.comp continuous_snd.continuousAt).sub
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt.comp continuous_fst.continuousAt)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp2)
        (hcont_diff.eventually (Ioi_mem_nhds (sub_pos.mpr hplt))))
    exact ⟨ε, hε, fun q hq => ⟨(hball hq).1, sub_pos.mp (hball hq).2⟩⟩
  have hopen_plus : IsOpen {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ γ p.2 < p.1 0} := by
    rw [Metric.isOpen_iff]
    intro p ⟨hp2, hpgt⟩
    have hcont_γ := hγ.continuousOn.continuousAt
      (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc]; exact hp2))
    have hcont_diff : ContinuousAt (fun q : E 1 × ℝ => q.1 0 - γ q.2) p :=
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt.comp
        continuous_fst.continuousAt).sub (hcont_γ.comp continuous_snd.continuousAt)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp2)
        (hcont_diff.eventually (Ioi_mem_nhds (sub_pos.mpr hpgt))))
    exact ⟨ε, hε, fun q hq => ⟨(hball hq).1, sub_pos.mp (hball hq).2⟩⟩
  have hMinus_open : ∀ y ∈ Ioo (-R) 0, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (Function.uncurry uMinus) (e1 (y + γ t), t) := by
    intro y hy t ht
    have hmem : (e1 (y + γ t), t) ∈ {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ p.1 0 < γ p.2} :=
      ⟨ht, by simp [e1_coord, hy.2]⟩
    have hsub : {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ p.1 0 < γ p.2} ⊆
        {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ p.1 0 ≤ γ p.2} :=
      fun p hp => ⟨Set.Ioo_subset_Icc_self hp.1, hp.2.le⟩
    exact (hMinus.differentiableOn (by simp) _ (hsub hmem)).differentiableAt
      (Filter.mem_of_superset (hopen_minus.mem_nhds hmem) hsub)
  have hPlus_open : ∀ y ∈ Ioo 0 R, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (Function.uncurry uPlus) (e1 (y + γ t), t) := by
    intro y hy t ht
    have hmem : (e1 (y + γ t), t) ∈ {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ γ p.2 < p.1 0} :=
      ⟨ht, by simp [e1_coord, hy.1]⟩
    have hsub : {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ γ p.2 < p.1 0} ⊆
        {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ γ p.2 ≤ p.1 0} :=
      fun p hp => ⟨Set.Ioo_subset_Icc_self hp.1, hp.2.le⟩
    exact (hPlus.differentiableOn (by simp) _ (hsub hmem)).differentiableAt
      (Filter.mem_of_superset (hopen_plus.mem_nhds hmem) hsub)
  have hG_minus := side_green_identity hT (neg_lt_zero.mpr hR) hf hγ
    (hMinus.mono (by
      rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      exact ⟨ht, by simp [e1_coord]; linarith [hy.2]⟩))
    hMinus_open hφ_cd (fun y _ => hφT y)
  have hG_plus := side_green_identity hT hR hf hγ
    (hPlus.mono (by
      rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      exact ⟨ht, by simp [e1_coord]; linarith [hy.1]⟩))
    hPlus_open hφ_cd (fun y _ => hφT y)
  have hφ_negR : ∀ t ∈ Icc 0 T, φ (spacetimePoint (e1 (-R + γ t)) t) = 0 :=
    fun t ht => hφ_zero_far t ht (-R) (by rw [abs_neg, abs_of_pos hR])
  have hφ_posR : ∀ t ∈ Icc 0 T, φ (spacetimePoint (e1 (R + γ t)) t) = 0 :=
    fun t ht => hφ_zero_far t ht R (by rw [abs_of_pos hR])
  have hspatial : ∀ t ∈ Ioo 0 T,
      ∫ x : E 1,
        (u x t * partialDeriv 0 φ (spacetimePoint x t) +
          ∑ i : Fin 1, EuclideanSpace.single 0 (f (u x t)) i *
            partialDeriv i.succ φ (spacetimePoint x t)) =
      (∫ y in (-R)..0,
          (uMinus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
            f (uMinus (e1 (y + γ t)) t) *
              partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t))) +
      (∫ y in (0 : ℝ)..R,
          (uPlus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
            f (uPlus (e1 (y + γ t)) t) *
              partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t))) := by
    intro t ht
    rw [integral_E1_eq_real]
    simp only [Fin.sum_univ_one, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
    rw [← integral_shift_right _ (γ t)]
    have hsupp_zero : ∀ y : ℝ, y ∉ Icc (-R) R →
        u (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          f (u (e1 (y + γ t)) t) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t) = 0 := by
      intro y hy
      have hge : R ≤ |y| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hfderiv0 : fderiv ℝ φ (spacetimePoint (e1 (y + γ t)) t) = 0 := by
        have hev : φ =ᶠ[nhds (spacetimePoint (e1 (y + γ t)) t)] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (hφ_not_tsupp t (Set.Ioo_subset_Icc_self ht) y hge)
        rw [hev.fderiv_eq]
        exact fderiv_const_apply 0
      simp only [partialDeriv, hfderiv0, zero_apply, mul_zero, add_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hsp : Continuous (fun y => spacetimePoint (e1 (y + γ t)) t) :=
      spacetimeEquiv1.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const)
    have hp0 : Continuous (fun y => partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).continuous.comp
        (hφ_cd.continuous_fderiv (by simp))).comp hsp
    have hp1 : Continuous (fun y =>
        partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t)) :=
      ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (0 : Fin 1).succ (1 : ℝ))).continuous.comp
        (hφ_cd.continuous_fderiv (by simp))).comp hsp
    have hcm : ContinuousOn (fun y =>
        uMinus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          f (uMinus (e1 (y + γ t)) t) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t)) (Icc (-R) 0) := by
      have harg : ContinuousOn (fun y => (e1 (y + γ t), t)) (Icc (-R) 0) :=
        (e1.continuous.comp_continuousOn (continuousOn_id.add continuousOn_const)).prodMk
          continuousOn_const
      have huM := hMinus.continuousOn.comp harg fun y hy =>
        ⟨Set.Ioo_subset_Icc_self ht, by simp [e1_coord]; linarith [hy.2]⟩
      exact (huM.mul hp0.continuousOn).add
        ((hf.continuous.comp_continuousOn huM).mul hp1.continuousOn)
    have hcp : ContinuousOn (fun y =>
        uPlus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          f (uPlus (e1 (y + γ t)) t) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t)) (Icc 0 R) := by
      have harg : ContinuousOn (fun y => (e1 (y + γ t), t)) (Icc 0 R) :=
        (e1.continuous.comp_continuousOn (continuousOn_id.add continuousOn_const)).prodMk
          continuousOn_const
      have huP := hPlus.continuousOn.comp harg fun y hy =>
        ⟨Set.Ioo_subset_Icc_self ht, by simp [e1_coord]; linarith [hy.1]⟩
      exact (huP.mul hp0.continuousOn).add
        ((hf.continuous.comp_continuousOn huP).mul hp1.continuousOn)
    have hi_m : IntervalIntegrable (fun y =>
        u (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          f (u (e1 (y + γ t)) t) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t)) volume (-R) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      refine ((hcm.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro y hy
      dsimp only
      rw [hMinus_eq (e1 (y + γ t)) t (Set.Ioo_subset_Ico_self ht) (by simp [e1_coord, hy.2])]
    have hi_p : IntervalIntegrable (fun y =>
        u (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          f (u (e1 (y + γ t)) t) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t)) volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
      refine ((hcp.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro y hy
      dsimp only
      rw [hPlus_eq (e1 (y + γ t)) t (Set.Ioo_subset_Ico_self ht) (by simp [e1_coord, hy.1])]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_m hi_p]
    congr 1
    · rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      rw [hMinus_eq (e1 (y + γ t)) t (Set.Ioo_subset_Ico_self ht) (by simp [e1_coord, hy.2])]
    · rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      rw [hPlus_eq (e1 (y + γ t)) t (Set.Ioo_subset_Ico_self ht) (by simp [e1_coord, hy.1])]
  have hinit :
      ∫ x : E 1, u x 0 * φ (spacetimePoint x 0) =
        (∫ y in (-R)..0, uMinus (e1 (y + γ 0)) 0 * φ (spacetimePoint (e1 (y + γ 0)) 0)) +
        (∫ y in (0 : ℝ)..R, uPlus (e1 (y + γ 0)) 0 * φ (spacetimePoint (e1 (y + γ 0)) 0)) := by
    rw [integral_E1_eq_real, ← integral_shift_right _ (γ 0)]
    have hsupp0 : ∀ y : ℝ, y ∉ Icc (-R) R →
        u (e1 (y + γ 0)) 0 * φ (spacetimePoint (e1 (y + γ 0)) 0) = 0 := by
      intro y hy
      have hge : R ≤ |y| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hφ_zero_far 0 (left_mem_Icc.mpr hT.le) y hge, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp0,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hφ0 : Continuous (fun y => φ (spacetimePoint (e1 (y + γ 0)) 0)) :=
      hφ_cd.continuous.comp (spacetimeEquiv1.continuous.comp
        ((continuous_id.add continuous_const).prodMk continuous_const))
    have hcm : ContinuousOn (fun y =>
        uMinus (e1 (y + γ 0)) 0 * φ (spacetimePoint (e1 (y + γ 0)) 0)) (Icc (-R) 0) := by
      have harg : ContinuousOn (fun y => (e1 (y + γ 0), (0 : ℝ))) (Icc (-R) 0) :=
        (e1.continuous.comp_continuousOn (continuousOn_id.add continuousOn_const)).prodMk
          continuousOn_const
      exact (hMinus.continuousOn.comp harg fun y hy =>
        ⟨left_mem_Icc.mpr hT.le, by simp [e1_coord]; linarith [hy.2]⟩).mul hφ0.continuousOn
    have hcp : ContinuousOn (fun y =>
        uPlus (e1 (y + γ 0)) 0 * φ (spacetimePoint (e1 (y + γ 0)) 0)) (Icc 0 R) := by
      have harg : ContinuousOn (fun y => (e1 (y + γ 0), (0 : ℝ))) (Icc 0 R) :=
        (e1.continuous.comp_continuousOn (continuousOn_id.add continuousOn_const)).prodMk
          continuousOn_const
      exact (hPlus.continuousOn.comp harg fun y hy =>
        ⟨left_mem_Icc.mpr hT.le, by simp [e1_coord]; linarith [hy.1]⟩).mul hφ0.continuousOn
    have him : IntervalIntegrable (fun y =>
        u (e1 (y + γ 0)) 0 * φ (spacetimePoint (e1 (y + γ 0)) 0)) volume (-R) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      refine ((hcm.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro y hy
      dsimp only
      rw [hMinus_eq (e1 (y + γ 0)) 0 ⟨le_rfl, hT⟩ (by simp [e1_coord, hy.2])]
    have hip : IntervalIntegrable (fun y =>
        u (e1 (y + γ 0)) 0 * φ (spacetimePoint (e1 (y + γ 0)) 0)) volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
      refine ((hcp.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro y hy
      dsimp only
      rw [hPlus_eq (e1 (y + γ 0)) 0 ⟨le_rfl, hT⟩ (by simp [e1_coord, hy.1])]
    rw [← intervalIntegral.integral_add_adjacent_intervals him hip]
    congr 1
    · rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      rw [hMinus_eq (e1 (y + γ 0)) 0 ⟨le_rfl, hT⟩ (by simp [e1_coord, hy.2])]
    · rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      rw [hPlus_eq (e1 (y + γ 0)) 0 ⟨le_rfl, hT⟩ (by simp [e1_coord, hy.1])]
  have hint_m : IntegrableOn (fun t => ∫ y in (-R)..0,
      (uMinus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
        f (uMinus (e1 (y + γ t)) t) *
          partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t))) (Ioo 0 T) volume := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        uMinus (e1 (p.1 + γ p.2)) p.2 * partialDeriv 0 φ (spacetimePoint (e1 (p.1 + γ p.2)) p.2) +
          f (uMinus (e1 (p.1 + γ p.2)) p.2) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (p.1 + γ p.2)) p.2))
        (Icc (-R) 0 ×ˢ Icc 0 T) := by
      have harg : ContinuousOn (fun p : ℝ × ℝ => (e1 (p.1 + γ p.2), p.2)) (Icc (-R) 0 ×ˢ Icc 0 T) :=
        (e1.continuous.comp_continuousOn
          (continuousOn_fst.add
            (hγ.continuousOn.comp continuousOn_snd
              fun (p : ℝ × ℝ) (hp : p ∈ Icc (-R) 0 ×ˢ Icc 0 T) => hp.2))).prodMk
          continuousOn_snd
      have huM := hMinus.continuousOn.comp harg fun p hp =>
        ⟨hp.2, by simp [e1_coord]; linarith [hp.1.2]⟩
      have hsp : ContinuousOn (fun p : ℝ × ℝ => spacetimePoint (e1 (p.1 + γ p.2)) p.2)
          (Icc (-R) 0 ×ˢ Icc 0 T) :=
        spacetimeEquiv1.continuous.comp_continuousOn
          ((continuousOn_fst.add
            (hγ.continuousOn.comp continuousOn_snd
              fun (p : ℝ × ℝ) (hp : p ∈ Icc (-R) 0 ×ˢ Icc 0 T) => hp.2)).prodMk
            continuousOn_snd)
      have hp0 := ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).continuous.comp
        (hφ_cd.continuous_fderiv (by simp))).comp_continuousOn hsp
      have hp1 := ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (0 : Fin 1).succ (1 : ℝ))).continuous.comp
        (hφ_cd.continuous_fderiv (by simp))).comp_continuousOn hsp
      exact (huM.mul hp0).add ((hf.continuous.comp_continuousOn huM).mul hp1)
    have hprod : Integrable (fun p : ℝ × ℝ =>
        uMinus (e1 (p.1 + γ p.2)) p.2 * partialDeriv 0 φ (spacetimePoint (e1 (p.1 + γ p.2)) p.2) +
          f (uMinus (e1 (p.1 + γ p.2)) p.2) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (p.1 + γ p.2)) p.2))
        ((volume.restrict (Ioc (-R) 0)).prod (volume.restrict (Ioc 0 T))) := by
      rw [Measure.prod_restrict]
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hright : IntegrableOn (fun t => ∫ y in Ioc (-R) 0,
        (uMinus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          f (uMinus (e1 (y + γ t)) t) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t))) (Ioc 0 T) volume :=
      hprod.integral_prod_right
    exact (hright.mono_set Set.Ioo_subset_Ioc_self).congr_fun
      (fun t _ => (intervalIntegral.integral_of_le (by linarith)).symm) measurableSet_Ioo
  have hint_p : IntegrableOn (fun t => ∫ y in (0 : ℝ)..R,
      (uPlus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
        f (uPlus (e1 (y + γ t)) t) *
          partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t))) (Ioo 0 T) volume := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        uPlus (e1 (p.1 + γ p.2)) p.2 * partialDeriv 0 φ (spacetimePoint (e1 (p.1 + γ p.2)) p.2) +
          f (uPlus (e1 (p.1 + γ p.2)) p.2) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (p.1 + γ p.2)) p.2))
        (Icc 0 R ×ˢ Icc 0 T) := by
      have harg : ContinuousOn (fun p : ℝ × ℝ => (e1 (p.1 + γ p.2), p.2)) (Icc 0 R ×ˢ Icc 0 T) :=
        (e1.continuous.comp_continuousOn
          (continuousOn_fst.add
            (hγ.continuousOn.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 R ×ˢ Icc 0 T) =>
              hp.2))).prodMk
          continuousOn_snd
      have huP := hPlus.continuousOn.comp harg fun p hp =>
        ⟨hp.2, by simp [e1_coord]; linarith [hp.1.1]⟩
      have hsp : ContinuousOn (fun p : ℝ × ℝ => spacetimePoint (e1 (p.1 + γ p.2)) p.2)
          (Icc 0 R ×ˢ Icc 0 T) :=
        spacetimeEquiv1.continuous.comp_continuousOn
          ((continuousOn_fst.add
            (hγ.continuousOn.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 R ×ˢ Icc 0 T) =>
              hp.2)).prodMk
            continuousOn_snd)
      have hp0 := ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).continuous.comp
        (hφ_cd.continuous_fderiv (by simp))).comp_continuousOn hsp
      have hp1 := ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (0 : Fin 1).succ (1 : ℝ))).continuous.comp
        (hφ_cd.continuous_fderiv (by simp))).comp_continuousOn hsp
      exact (huP.mul hp0).add ((hf.continuous.comp_continuousOn huP).mul hp1)
    have hprod : Integrable (fun p : ℝ × ℝ =>
        uPlus (e1 (p.1 + γ p.2)) p.2 * partialDeriv 0 φ (spacetimePoint (e1 (p.1 + γ p.2)) p.2) +
          f (uPlus (e1 (p.1 + γ p.2)) p.2) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (p.1 + γ p.2)) p.2))
        ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 T))) := by
      rw [Measure.prod_restrict]
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hright : IntegrableOn (fun t => ∫ y in Ioc 0 R,
        (uPlus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
          f (uPlus (e1 (y + γ t)) t) *
            partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t))) (Ioc 0 T) volume :=
      hprod.integral_prod_right
    exact (hright.mono_set Set.Ioo_subset_Ioc_self).congr_fun
      (fun t _ => (intervalIntegral.integral_of_le hR.le).symm) measurableSet_Ioo
  have hderiv_eq : ∀ t ∈ Ioo 0 T, deriv γ t = derivWithin γ (Icc 0 T) t := fun t ht =>
    (derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc]; exact ht))).symm
  have hγ'_cont := continuousOn_derivWithin_Icc hT hγ
  have hbdry_int_m : IntegrableOn (fun t =>
      (f (uMinus (e1 (0 + γ t)) t) - deriv γ t * uMinus (e1 (0 + γ t)) t) *
        φ (spacetimePoint (e1 (0 + γ t)) t) -
      (f (uMinus (e1 (-R + γ t)) t) - deriv γ t * uMinus (e1 (-R + γ t)) t) *
        φ (spacetimePoint (e1 (-R + γ t)) t)) (Ioo 0 T) volume := by
    have hcont : ContinuousOn (fun t =>
        (f (uMinus (e1 (γ t)) t) - derivWithin γ (Icc 0 T) t * uMinus (e1 (γ t)) t) *
          φ (spacetimePoint (e1 (γ t)) t)) (Icc 0 T) := by
      have harg : ContinuousOn (fun t => (e1 (γ t), t)) (Icc 0 T) :=
        (e1.continuous.comp_continuousOn hγ.continuousOn).prodMk continuousOn_id
      have huM := hMinus.continuousOn.comp harg fun t ht => ⟨ht, by simp [e1_coord]⟩
      have hφ0 := hφ_cd.continuous.comp_continuousOn
        (spacetimeEquiv1.continuous.comp_continuousOn (hγ.continuousOn.prodMk continuousOn_id))
      exact ((hf.continuous.comp_continuousOn huM).sub (hγ'_cont.mul huM)).mul hφ0
    exact ((hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun t ht => by
        simp only [zero_add, hderiv_eq t ht, hφ_negR t (Set.Ioo_subset_Icc_self ht), mul_zero,
          sub_zero]) measurableSet_Ioo
  have hbdry_int_p : IntegrableOn (fun t =>
      (f (uPlus (e1 (R + γ t)) t) - deriv γ t * uPlus (e1 (R + γ t)) t) *
        φ (spacetimePoint (e1 (R + γ t)) t) -
      (f (uPlus (e1 (0 + γ t)) t) - deriv γ t * uPlus (e1 (0 + γ t)) t) *
        φ (spacetimePoint (e1 (0 + γ t)) t)) (Ioo 0 T) volume := by
    have hcont : ContinuousOn (fun t =>
        -((f (uPlus (e1 (γ t)) t) - derivWithin γ (Icc 0 T) t * uPlus (e1 (γ t)) t) *
          φ (spacetimePoint (e1 (γ t)) t))) (Icc 0 T) := by
      have harg : ContinuousOn (fun t => (e1 (γ t), t)) (Icc 0 T) :=
        (e1.continuous.comp_continuousOn hγ.continuousOn).prodMk continuousOn_id
      have huP := hPlus.continuousOn.comp harg fun t ht => ⟨ht, by simp [e1_coord]⟩
      have hφ0 := hφ_cd.continuous.comp_continuousOn
        (spacetimeEquiv1.continuous.comp_continuousOn (hγ.continuousOn.prodMk continuousOn_id))
      exact (((hf.continuous.comp_continuousOn huP).sub (hγ'_cont.mul huP)).mul hφ0).neg
    exact ((hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun t ht => by
        simp only [zero_add, hderiv_eq t ht, hφ_posR t (Set.Ioo_subset_Icc_self ht), mul_zero,
          zero_sub]) measurableSet_Ioo
  have hres_m_eq :
      ∫ t in Ioo 0 T, ∫ y in (-R)..0,
        (deriv (fun s => uMinus (e1 (y + γ t)) s) t +
          partialDeriv 0 (fun z => f (uMinus z t)) (e1 (y + γ t))) *
          φ (spacetimePoint (e1 (y + γ t)) t) =
      ∫ t in Ioo 0 T, ∫ y in (-R)..0,
        (deriv (fun s => u (e1 (y + γ t)) s) t +
          partialDeriv 0 (fun z => f (u z t)) (e1 (y + γ t))) *
          φ (spacetimePoint (e1 (y + γ t)) t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hmem : (e1 (y + γ t), t) ∈ {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ p.1 0 < γ p.2} :=
      ⟨ht, by simp [e1_coord, hy.2]⟩
    have hev_t : (fun s => u (e1 (y + γ t)) s) =ᶠ[nhds t] (fun s => uMinus (e1 (y + γ t)) s) := by
      have hnh := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hopen_minus.mem_nhds hmem)
      filter_upwards [hnh] with s hs
      exact hMinus_eq (e1 (y + γ t)) s (Set.Ioo_subset_Ico_self hs.1) hs.2
    have hev_x : (fun z => f (u z t)) =ᶠ[nhds (e1 (y + γ t))] (fun z => f (uMinus z t)) := by
      have hnh := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hopen_minus.mem_nhds hmem)
      filter_upwards [hnh] with z hz
      exact congrArg f (hMinus_eq z t (Set.Ioo_subset_Ico_self hz.1) hz.2)
    rw [hev_t.deriv_eq, partialDeriv, partialDeriv, hev_x.fderiv_eq]
  have hres_p_eq :
      ∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
        (deriv (fun s => uPlus (e1 (y + γ t)) s) t +
          partialDeriv 0 (fun z => f (uPlus z t)) (e1 (y + γ t))) *
          φ (spacetimePoint (e1 (y + γ t)) t) =
      ∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
        (deriv (fun s => u (e1 (y + γ t)) s) t +
          partialDeriv 0 (fun z => f (u z t)) (e1 (y + γ t))) *
          φ (spacetimePoint (e1 (y + γ t)) t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hmem : (e1 (y + γ t), t) ∈ {p : E 1 × ℝ | p.2 ∈ Ioo 0 T ∧ γ p.2 < p.1 0} :=
      ⟨ht, by simp [e1_coord, hy.1]⟩
    have hev_t : (fun s => u (e1 (y + γ t)) s) =ᶠ[nhds t] (fun s => uPlus (e1 (y + γ t)) s) := by
      have hnh := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hopen_plus.mem_nhds hmem)
      filter_upwards [hnh] with s hs
      exact hPlus_eq (e1 (y + γ t)) s (Set.Ioo_subset_Ico_self hs.1) hs.2
    have hev_x : (fun z => f (u z t)) =ᶠ[nhds (e1 (y + γ t))] (fun z => f (uPlus z t)) := by
      have hnh := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hopen_plus.mem_nhds hmem)
      filter_upwards [hnh] with z hz
      exact congrArg f (hPlus_eq z t (Set.Ioo_subset_Ico_self hz.1) hz.2)
    rw [hev_t.deriv_eq, partialDeriv, partialDeriv, hev_x.fderiv_eq]
  refine ⟨R, hR, hφ_zero_far, ?_⟩
  have hmain :
      ∫ t in Ioo 0 T, ∫ x : E 1,
        (u x t * partialDeriv 0 φ (spacetimePoint x t) +
          ∑ i : Fin 1, EuclideanSpace.single 0 (f (u x t)) i *
            partialDeriv i.succ φ (spacetimePoint x t)) =
      (∫ t in Ioo 0 T, ∫ y in (-R)..0,
          (uMinus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
            f (uMinus (e1 (y + γ t)) t) *
              partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t))) +
      (∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
          (uPlus (e1 (y + γ t)) t * partialDeriv 0 φ (spacetimePoint (e1 (y + γ t)) t) +
            f (uPlus (e1 (y + γ t)) t) *
              partialDeriv (0 : Fin 1).succ φ (spacetimePoint (e1 (y + γ t)) t))) := by
    rw [← integral_add hint_m hint_p]
    exact setIntegral_congr_fun measurableSet_Ioo hspatial
  have hjump_add :
      (∫ t in Ioo 0 T,
          ((f (uMinus (e1 (0 + γ t)) t) - deriv γ t * uMinus (e1 (0 + γ t)) t) *
              φ (spacetimePoint (e1 (0 + γ t)) t) -
            (f (uMinus (e1 (-R + γ t)) t) - deriv γ t * uMinus (e1 (-R + γ t)) t) *
              φ (spacetimePoint (e1 (-R + γ t)) t))) +
      (∫ t in Ioo 0 T,
          ((f (uPlus (e1 (R + γ t)) t) - deriv γ t * uPlus (e1 (R + γ t)) t) *
              φ (spacetimePoint (e1 (R + γ t)) t) -
            (f (uPlus (e1 (0 + γ t)) t) - deriv γ t * uPlus (e1 (0 + γ t)) t) *
              φ (spacetimePoint (e1 (0 + γ t)) t))) =
      ∫ t in Ioo 0 T,
        (deriv γ t * (uPlus (e1 (γ t)) t - uMinus (e1 (γ t)) t) -
          (f (uPlus (e1 (γ t)) t) - f (uMinus (e1 (γ t)) t))) *
          φ (spacetimePoint (e1 (γ t)) t) := by
    rw [← integral_add hbdry_int_m hbdry_int_p]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [zero_add, hφ_negR t (Set.Ioo_subset_Icc_self ht),
      hφ_posR t (Set.Ioo_subset_Icc_self ht), mul_zero, sub_zero, zero_sub]
    ring
  rw [hmain, hinit, hG_minus, hG_plus, hres_m_eq, hres_p_eq]
  linarith [hjump_add]

/-- A continuous function on `Ioo 0 T` whose integral against every localized `ContDiffBump`
around `t₀ ∈ Ioo 0 T` vanishes must vanish at `t₀`. -/
private lemma eq_zero_of_integral_bump_eq_zero_1d {T t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    {J : ℝ → ℝ} (hJ : ContinuousOn J (Ioo 0 T))
    (hvanish : ∀ r : ℝ, 0 < r → t₀ - r > 0 → t₀ + r < T →
      ∀ η : ContDiffBump t₀, η.rOut = r → ∫ t in Ioo 0 T, J t * η t = 0) :
    J t₀ = 0 := by
  by_contra hne
  wlog hpos : 0 < J t₀ generalizing J
  · have hneg : 0 < (-J) t₀ := by
      simp only [Pi.neg_apply]
      have : J t₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      linarith
    have h0 := this hJ.neg (by
      intro r hr h1 h2 η hη
      have h := hvanish r hr h1 h2 η hη
      simp only [Pi.neg_apply, neg_mul, integral_neg, h, neg_zero]) (ne_of_gt hneg) hneg
    exact h0
  have hJat : ContinuousAt J t₀ := hJ.continuousAt (isOpen_Ioo.mem_nhds ht₀)
  obtain ⟨δ, hδ, hJpos⟩ := Metric.continuousAt_iff.mp hJat (J t₀ / 2) (by linarith)
  let r : ℝ := min (min t₀ (T - t₀)) δ / 2
  have hr : 0 < r := by
    have : 0 < t₀ := ht₀.1
    have : 0 < T - t₀ := sub_pos.mpr ht₀.2
    positivity
  have h1 : t₀ - r > 0 := by
    have : r ≤ t₀ / 2 := by
      dsimp only [r]
      linarith [min_le_left (min t₀ (T - t₀)) δ, min_le_left t₀ (T - t₀)]
    linarith [ht₀.1]
  have h2 : t₀ + r < T := by
    have : r ≤ (T - t₀) / 2 := by
      dsimp only [r]
      linarith [min_le_left (min t₀ (T - t₀)) δ, min_le_right t₀ (T - t₀)]
    linarith [ht₀.2]
  have hrδ : r < δ := by
    dsimp only [r]
    linarith [min_le_right (min t₀ (T - t₀)) δ]
  let η : ContDiffBump t₀ := ⟨r / 2, r, by positivity, by linarith⟩
  have hzero := hvanish r hr h1 h2 η rfl
  have hsub_out : Icc (t₀ - r) (t₀ + r) ⊆ Ioo 0 T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_in : Icc (t₀ - r / 2) (t₀ + r / 2) ⊆ Ioo 0 T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlow : ∀ t ∈ Icc (t₀ - r / 2) (t₀ + r / 2), J t₀ / 2 ≤ J t * η t := by
    intro t ht
    have hdist_in : dist t t₀ ≤ r / 2 := by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hη1 : η t = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall.mpr hdist_in)
    have hJ_gt : J t₀ / 2 < J t := by
      have := hJpos (lt_of_le_of_lt hdist_in (by linarith))
      rw [Real.dist_eq, abs_lt] at this; linarith
    rw [hη1, mul_one]
    exact hJ_gt.le
  have hint_all : IntegrableOn (fun t => J t * η t) (Ioo 0 T) volume := by
    have hcont : ContinuousOn (fun t => J t * η t) (Icc (t₀ - r) (t₀ + r)) :=
      (hJ.mono hsub_out).mul η.continuous.continuousOn
    rw [← integrable_indicator_iff measurableSet_Ioo]
    have heq : Set.indicator (Ioo 0 T) (fun t => J t * η t) =
        Set.indicator (Icc (t₀ - r) (t₀ + r)) (fun t => J t * η t) := by
      ext t
      by_cases ht : t ∈ Icc (t₀ - r) (t₀ + r)
      · simp [ht, hsub_out ht]
      · have hdist : r ≤ dist t t₀ := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
          rw [Real.dist_eq]
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [ht, η.zero_of_le_dist hdist]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact hcont.integrableOn_compact isCompact_Icc
  have hge1 : ∫ t in Icc (t₀ - r / 2) (t₀ + r / 2), J t * η t ≤ ∫ t in Ioo 0 T, J t * η t :=
    setIntegral_mono_set hint_all
      (Filter.Eventually.of_forall fun t => by
        dsimp only [Pi.zero_apply]
        by_cases hball : t ∈ Metric.ball t₀ r
        · have hJ_gt : J t₀ / 2 < J t := by
            have := hJpos (lt_trans (Metric.mem_ball.mp hball) hrδ)
            rw [Real.dist_eq, abs_lt] at this; linarith
          exact mul_nonneg (by linarith) η.nonneg
        · rw [η.zero_of_le_dist (by simpa [Metric.mem_ball] using hball), mul_zero])
      (Filter.Eventually.of_forall hsub_in)
  have hge2 : ∫ _ in Icc (t₀ - r / 2) (t₀ + r / 2), (J t₀ / 2) ≤
      ∫ t in Icc (t₀ - r / 2) (t₀ + r / 2), J t * η t :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hint_all.mono_set hsub_in) measurableSet_Icc hlow
  have hval : ∫ _ in Icc (t₀ - r / 2) (t₀ + r / 2), (J t₀ / 2) = r * (J t₀ / 2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul]
    have hlen : (t₀ + r / 2) - (t₀ - r / 2) = r := by ring
    rw [hlen, ENNReal.toReal_ofReal hr.le]
  have hpos_rhs : 0 < r * (J t₀ / 2) := by positivity
  linarith

/-- Positivity of a split double integral when the continuous nonneg integrand is bounded below
by `c > 0` on a width-`2δ` horizontal slice inside either `(-R, 0]` or `(0, R]` for each
`t ∈ [t₀ - δ, t₀ + δ] ⊆ (0, T)`. -/
private lemma pos_split_double_integral {T R t₀ δ c : ℝ} (hR : 0 < R)
    (hδ : 0 < δ) (hc : 0 < c) {G : ℝ → ℝ → ℝ}
    (ht_sub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T)
    (hG_cont : ∀ a b : ℝ, ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc 0 T))
    (hG_nonneg : ∀ y t : ℝ, t ∈ Ioo 0 T → 0 ≤ G y t)
    (hG_box : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      ∃ a₁ b₁ : ℝ, b₁ - a₁ = 2 * δ ∧
        (Icc a₁ b₁ ⊆ Ioc (-R) 0 ∨ Icc a₁ b₁ ⊆ Ioc 0 R) ∧
        ∀ y ∈ Icc a₁ b₁, c ≤ G y t) :
    0 < (∫ t in Ioo 0 T, ∫ y in (-R)..0, G y t) +
        (∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R, G y t) := by
  have hint_side : ∀ (a b : ℝ), a < b →
      IntegrableOn (fun t => ∫ y in a..b, G y t) (Ioo 0 T) volume := by
    intro a b hab
    have hprod : Integrable (Function.uncurry G)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 T))) := by
      rw [Measure.prod_restrict]
      exact ((hG_cont a b).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hright : IntegrableOn (fun t => ∫ y in Ioc a b, G y t) (Ioc 0 T) volume :=
      hprod.integral_prod_right
    exact (hright.mono_set Set.Ioo_subset_Ioc_self).congr_fun
      (fun t _ => (intervalIntegral.integral_of_le hab.le).symm) measurableSet_Ioo
  have hint_m := hint_side (-R) 0 (neg_lt_zero.mpr hR)
  have hint_p := hint_side 0 R hR
  have hnonneg_m : ∀ t ∈ Ioo 0 T, 0 ≤ ∫ y in (-R)..0, G y t := fun t ht =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ => hG_nonneg y t ht
  have hnonneg_p : ∀ t ∈ Ioo 0 T, 0 ≤ ∫ y in (0 : ℝ)..R, G y t := fun t ht =>
    intervalIntegral.integral_nonneg hR.le fun y _ => hG_nonneg y t ht
  have hinner_low : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      2 * δ * c ≤ (∫ y in (-R)..0, G y t) + (∫ y in (0 : ℝ)..R, G y t) := by
    intro t ht
    have htIoo := ht_sub ht
    obtain ⟨a₁, b₁, hba, hsub_or, hlow_y⟩ := hG_box t ht
    have hlen_y : ∫ _ in Icc a₁ b₁, c = 2 * δ * c := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul, hba,
        ENNReal.toReal_ofReal (by positivity)]
    have hslice : ∀ a b : ℝ, IntegrableOn (fun y => G y t) (Ioc a b) volume := fun a b => by
      have hcont : ContinuousOn (fun y => G y t) (Icc a b) :=
        (hG_cont a b).comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy => ⟨hy, Set.Ioo_subset_Icc_self htIoo⟩
      exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rcases hsub_or with hsub_y | hsub_y
    · have h1 : 2 * δ * c ≤ ∫ y in (-R)..0, G y t := by
        rw [intervalIntegral.integral_of_le (by linarith), ← hlen_y]
        exact le_trans
          (setIntegral_mono_on (integrableOn_const (by simp))
            ((hslice (-R) 0).mono_set hsub_y) measurableSet_Icc hlow_y)
          (setIntegral_mono_set (hslice (-R) 0)
            (Filter.Eventually.of_forall fun y => hG_nonneg y t htIoo)
            (Filter.Eventually.of_forall hsub_y))
      linarith [hnonneg_p t htIoo]
    · have h1 : 2 * δ * c ≤ ∫ y in (0 : ℝ)..R, G y t := by
        rw [intervalIntegral.integral_of_le hR.le, ← hlen_y]
        exact le_trans
          (setIntegral_mono_on (integrableOn_const (by simp))
            ((hslice 0 R).mono_set hsub_y) measurableSet_Icc hlow_y)
          (setIntegral_mono_set (hslice 0 R)
            (Filter.Eventually.of_forall fun y => hG_nonneg y t htIoo)
            (Filter.Eventually.of_forall hsub_y))
      linarith [hnonneg_m t htIoo]
  have htotal_int := hint_m.add hint_p
  rw [← integral_add hint_m hint_p]
  have hge1 :
      ∫ t in Icc (t₀ - δ) (t₀ + δ), ((∫ y in (-R)..0, G y t) + (∫ y in (0 : ℝ)..R, G y t)) ≤
      ∫ t in Ioo 0 T, ((∫ y in (-R)..0, G y t) + (∫ y in (0 : ℝ)..R, G y t)) :=
    setIntegral_mono_set htotal_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        add_nonneg (hnonneg_m t ht) (hnonneg_p t ht))
      (Filter.Eventually.of_forall ht_sub)
  have hge2 :
      ∫ _ in Icc (t₀ - δ) (t₀ + δ), (2 * δ * c) ≤
      ∫ t in Icc (t₀ - δ) (t₀ + δ), ((∫ y in (-R)..0, G y t) + (∫ y in (0 : ℝ)..R, G y t)) :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (htotal_int.mono_set ht_sub) measurableSet_Icc hinner_low
  have hval : ∫ _ in Icc (t₀ - δ) (t₀ + δ), (2 * δ * c) = (2 * δ) * (2 * δ * c) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul]
    have hlen : (t₀ + δ) - (t₀ - δ) = 2 * δ := by ring
    rw [hlen, ENNReal.toReal_ofReal (by positivity)]
  have hpos_val : 0 < (2 * δ) * (2 * δ * c) := by positivity
  linarith

/-- Interior PDE `u_t + (f(u))_x = 0` off the shock curve for an integral weak solution. -/
private lemma pde_of_weak_solution {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    {u uMinus uPlus : E 1 → ℝ → ℝ}
    (hMinus : ContDiffOn ℝ 1 (Function.uncurry uMinus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ p.1 0 ≤ γ p.2})
    (hPlus : ContDiffOn ℝ 1 (Function.uncurry uPlus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ γ p.2 ≤ p.1 0})
    (hMinus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → x 0 < γ t → u x t = uMinus x t)
    (hPlus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → γ t < x 0 → u x t = uPlus x t)
    (hweak : ∀ φ : E 2 → ℝ, IsTestFunctionOn (spacetimeTestDomain T) φ →
      (∫ t in Ioo 0 T, ∫ x : E 1,
        (u x t * partialDeriv 0 φ (spacetimePoint x t) +
          ∑ i : Fin 1, EuclideanSpace.single 0 (f (u x t)) i *
            partialDeriv i.succ φ (spacetimePoint x t))) +
        ∫ x : E 1, u x 0 * φ (spacetimePoint x 0) = 0)
    (x₀ : E 1) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 T) (hne : x₀ 0 ≠ γ t₀) :
    deriv (fun s => u x₀ s) t₀ + partialDeriv 0 (fun y => f (u y t₀)) x₀ = 0 := by
  let res : E 1 → ℝ → ℝ := fun x t =>
    deriv (fun s => u x s) t + partialDeriv 0 (fun y => f (u y t)) x
  have hres_cont : ContinuousAt (Function.uncurry res) (x₀, t₀) :=
    continuousAt_pde_res_of_ne hf hγ hMinus hPlus hMinus_eq hPlus_eq ht₀ hne
  by_contra hres_ne
  obtain ⟨sgn, _, hpos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * res x₀ t₀ := by
    rcases lt_or_gt_of_ne hres_ne with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hcont_γ : ContinuousAt γ t₀ :=
    hγ.continuousOn.continuousAt
      (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc]; exact ht₀))
  have hnhds_sign : {p : E 1 × ℝ | sgn * res x₀ t₀ / 2 < sgn * res p.1 p.2} ∈
      nhds (x₀, t₀) :=
    (continuousAt_const.mul hres_cont).eventually
      (Ioi_mem_nhds (show sgn * res x₀ t₀ / 2 < sgn * res x₀ t₀ by linarith))
  have hnhds_t : {p : E 1 × ℝ | p.2 ∈ Ioo 0 T} ∈ nhds (x₀, t₀) :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds ht₀
  have hnhds_shock : {p : E 1 × ℝ | p.1 0 ≠ γ p.2} ∈ nhds (x₀, t₀) := by
    have hcd : ContinuousAt (fun p : E 1 × ℝ => p.1 0 - γ p.2) (x₀, t₀) :=
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt.comp
        continuous_fst.continuousAt).sub (hcont_γ.comp continuous_snd.continuousAt)
    filter_upwards [hcd.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))] with p hp
    exact sub_ne_zero.mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hnhds_sign hnhds_t) hnhds_shock)
  let r : ℝ := ε / 2
  have hr : 0 < r := by positivity
  let χ : ContDiffBump (x₀ 0) := ⟨r / 2, r, by positivity, by linarith⟩
  let η : ContDiffBump t₀ := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : E 2 → ℝ := fun z => χ (z 1) * η (z 0)
  have hφ_box : ∀ z : E 2, z ∈ tsupport φ → |z 1 - x₀ 0| ≤ r ∧ |z 0 - t₀| ≤ r := by
    intro z hz
    have hsub : tsupport φ ⊆ {w : E 2 | |w 1 - x₀ 0| ≤ r ∧ |w 0 - t₀| ≤ r} := by
      refine closure_minimal ?_ ?_
      · intro w hw
        have hd1 : dist (w 1) (x₀ 0) < r := by
          by_contra hge; exact left_ne_zero_of_mul hw (χ.zero_of_le_dist (not_lt.mp hge))
        have hd2 : dist (w 0) t₀ < r := by
          by_contra hge; exact right_ne_zero_of_mul hw (η.zero_of_le_dist (not_lt.mp hge))
        exact ⟨(Real.dist_eq _ _ ▸ hd1).le, (Real.dist_eq _ _ ▸ hd2).le⟩
      · exact (isClosed_le ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub
            continuous_const).abs continuous_const).inter
          (isClosed_le ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub
            continuous_const).abs continuous_const)
    exact hsub hz
  have hφ_in_ball : ∀ x t : ℝ, |x - x₀ 0| ≤ r → |t - t₀| ≤ r →
      (e1 x, t) ∈ Metric.ball (x₀, t₀) ε := by
    intro x t hx ht
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, ← e1_coord_eq x₀, ← map_sub, e1.norm_map, Real.norm_eq_abs]
      dsimp only [r] at hx; linarith
    · rw [Real.dist_eq]; dsimp only [r] at ht; linarith
  have hφ_test : IsTestFunctionOn (spacetimeTestDomain T) φ := by
    refine ⟨?_, ?_, ?_⟩
    · exact (χ.contDiff.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff).mul
        (η.contDiff.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff)
    · rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset
        (isCompact_closedBall (0 : E 2) (|x₀ 0| + |t₀| + 2 * r)) isClosed_closure ?_
      intro z hz
      obtain ⟨h1, h2⟩ := hφ_box z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hn : ‖z‖ ≤ |z 0| + |z 1| := by
        have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
          simp [Real.norm_eq_abs]
        have hle_sq : ‖z‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
          nlinarith [sq_abs (z 0), sq_abs (z 1),
            mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]
        nlinarith [norm_nonneg z, abs_nonneg (z 0), abs_nonneg (z 1)]
      have hz0 : |z 0| ≤ |t₀| + r := by
        have := abs_add_le (z 0 - t₀) t₀; simp only [sub_add_cancel] at this; linarith
      have hz1 : |z 1| ≤ |x₀ 0| + r := by
        have := abs_add_le (z 1 - x₀ 0) (x₀ 0); simp only [sub_add_cancel] at this; linarith
      linarith
    · intro z hz
      obtain ⟨h1, h2⟩ := hφ_box z hz
      exact (hball (hφ_in_ball (z 1) (z 0) h1 h2)).1.2.2
  obtain ⟨R, hR, hfar, hmaster⟩ :=
    rankine_hugoniot_master hT hf hγ hMinus hPlus hMinus_eq hPlus_eq hφ_test
  rw [hweak φ hφ_test] at hmaster
  have hφ_shock : ∀ t ∈ Ioo 0 T, φ (spacetimePoint (e1 (γ t)) t) = 0 := by
    intro t _
    by_contra hne0
    obtain ⟨h1, h2⟩ := hφ_box _ (subset_tsupport φ hne0)
    rw [spacetimePoint_one, e1_coord] at h1
    rw [spacetimePoint_zero] at h2
    have hsh := (hball (hφ_in_ball (γ t) t h1 h2)).2
    simp [e1_coord] at hsh
  have hjump_zero :
      ∫ t in Ioo 0 T,
        (deriv γ t * (uPlus (e1 (γ t)) t - uMinus (e1 (γ t)) t) -
          (f (uPlus (e1 (γ t)) t) - f (uMinus (e1 (γ t)) t))) *
          φ (spacetimePoint (e1 (γ t)) t) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hφ_shock t ht, mul_zero]]
    simp
  rw [hjump_zero, add_zero] at hmaster
  have hφ_nonneg : ∀ x t : ℝ, 0 ≤ φ (spacetimePoint (e1 x) t) := fun x t =>
    mul_nonneg χ.nonneg η.nonneg
  have hφ_eval : ∀ x t : ℝ, φ (spacetimePoint (e1 x) t) = χ x * η t := fun x t => by
    simp [φ, spacetimePoint_zero, spacetimePoint_one, e1_coord]
  have hzero_comb :
      (∫ t in Ioo 0 T, ∫ y in (-R)..0,
          sgn * res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t)) +
      (∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
          sgn * res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t)) = 0 := by
    have h1 : ∫ t in Ioo 0 T, ∫ y in (-R)..0,
          sgn * res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t) =
        sgn * ∫ t in Ioo 0 T, ∫ y in (-R)..0,
          res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by ring
    have h2 : ∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
          sgn * res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t) =
        sgn * ∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
          res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by ring
    rw [h1, h2, ← mul_add]
    have hsum0 :
        (∫ t in Ioo 0 T, ∫ y in (-R)..0,
            res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t)) +
        (∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
            res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t)) = 0 := by
      dsimp only [res]; linarith
    rw [hsum0, mul_zero]
  have hterm_nonneg : ∀ (y t : ℝ), t ∈ Ioo 0 T →
      0 ≤ sgn * res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t) := by
    intro y t _
    by_cases hφ0 : φ (spacetimePoint (e1 (y + γ t)) t) = 0
    · rw [hφ0, mul_zero]
    · obtain ⟨h1, h2⟩ := hφ_box _ (subset_tsupport φ hφ0)
      rw [spacetimePoint_one, e1_coord] at h1
      rw [spacetimePoint_zero] at h2
      have hgt : sgn * res x₀ t₀ / 2 < sgn * res (e1 (y + γ t)) t :=
        (hball (hφ_in_ball (y + γ t) t h1 h2)).1.1
      exact mul_nonneg (by linarith) (hφ_nonneg _ _)
  have hsupp_cont : ∀ (a b : ℝ),
      ContinuousOn (fun p : ℝ × ℝ =>
        sgn * res (e1 (p.1 + γ p.2)) p.2 * φ (spacetimePoint (e1 (p.1 + γ p.2)) p.2))
        (Icc a b ×ˢ Icc 0 T) := by
    intro a b p hp
    by_cases hts : spacetimePoint (e1 (p.1 + γ p.2)) p.2 ∈ tsupport φ
    · obtain ⟨h1, h2⟩ := hφ_box _ hts
      rw [spacetimePoint_one, e1_coord] at h1
      rw [spacetimePoint_zero] at h2
      have hpb := hball (hφ_in_ball (p.1 + γ p.2) p.2 h1 h2)
      have hγ_c : ContinuousAt γ p.2 :=
        hγ.continuousOn.continuousAt
          (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc]; exact hpb.1.2))
      let g : ℝ × ℝ → E 1 × ℝ := fun q => (e1 (q.1 + γ q.2), q.2)
      have hres_p : ContinuousAt (Function.uncurry res) (g p) :=
        continuousAt_pde_res_of_ne hf hγ hMinus hPlus hMinus_eq hPlus_eq hpb.1.2 hpb.2
      have harg_c : ContinuousAt g p :=
        (e1.continuous.continuousAt.comp
          (continuous_fst.continuousAt.add (hγ_c.comp continuous_snd.continuousAt))).prodMk
          continuous_snd.continuousAt
      have hφ_c : ContinuousAt (fun q : ℝ × ℝ => φ (spacetimePoint (e1 (q.1 + γ q.2)) q.2)) p :=
        hφ_test.1.continuous.continuousAt.comp
          (spacetimeEquiv1.continuous.continuousAt.comp
            ((continuous_fst.continuousAt.add
              (hγ_c.comp continuous_snd.continuousAt)).prodMk continuous_snd.continuousAt))
      have hres_comp : ContinuousAt (fun q : ℝ × ℝ => res (e1 (q.1 + γ q.2)) q.2) p :=
        hres_p.comp harg_c
      exact ((continuousAt_const.mul hres_comp).mul hφ_c).continuousWithinAt
    · have hsp_c : ContinuousWithinAt
          (fun q : ℝ × ℝ => spacetimePoint (e1 (q.1 + γ q.2)) q.2)
          (Icc a b ×ˢ Icc 0 T) p :=
        spacetimeEquiv1.continuous.comp_continuousOn
          ((continuousOn_fst.add
            (hγ.continuousOn.comp continuousOn_snd
              fun (q : ℝ × ℝ) (hq : q ∈ Icc a b ×ˢ Icc 0 T) => hq.2)).prodMk
            continuousOn_snd) p hp
      have hev0 : (fun q : ℝ × ℝ =>
          sgn * res (e1 (q.1 + γ q.2)) q.2 * φ (spacetimePoint (e1 (q.1 + γ q.2)) q.2))
          =ᶠ[nhdsWithin p (Icc a b ×ˢ Icc 0 T)] 0 := by
        filter_upwards [hsp_c.eventually (notMem_tsupport_iff_eventuallyEq.mp hts)] with q hq
        simp only [Pi.zero_apply] at hq ⊢
        rw [hq, mul_zero]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev0 (by
        rw [image_eq_zero_of_notMem_tsupport hts, mul_zero]; rfl)
  obtain ⟨δt, hδt, hγ_close⟩ := Metric.continuousAt_iff.mp hcont_γ
    (min (r / 8) (|x₀ 0 - γ t₀| / 4)) (by
      have : 0 < |x₀ 0 - γ t₀| := abs_pos.mpr (sub_ne_zero.mpr hne); positivity)
  let δ₁ : ℝ := min (min (r / 4) (δt / 2)) (|x₀ 0 - γ t₀| / 4)
  have hδ₁ : 0 < δ₁ := by
    have : 0 < |x₀ 0 - γ t₀| := abs_pos.mpr (sub_ne_zero.mpr hne); positivity
  have hδ₁_r : δ₁ ≤ r / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ₁_γ : δ₁ < δt :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hδ₁_sh : δ₁ ≤ |x₀ 0 - γ t₀| / 4 := min_le_right _ _
  have ht_sub : Icc (t₀ - δ₁) (t₀ + δ₁) ⊆ Ioo 0 T := fun t ht =>
    (hball (hφ_in_ball (x₀ 0) t (by simp [hr.le])
      (by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))).1.2
  have hbox_ge : ∀ t ∈ Icc (t₀ - δ₁) (t₀ + δ₁), ∀ x ∈ Icc (x₀ 0 - δ₁) (x₀ 0 + δ₁),
      sgn * res x₀ t₀ / 2 ≤ sgn * res (e1 x) t * φ (spacetimePoint (e1 x) t) := by
    intro t ht x hx
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [χ]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hη1 : η t = 1 := η.one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [η]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [hφ_eval, hχ1, hη1, mul_one, mul_one]
    exact ((hball (hφ_in_ball x t
      (by rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))).1.1).le
  have hbox_in_R : ∀ t ∈ Icc (t₀ - δ₁) (t₀ + δ₁), ∀ x ∈ Icc (x₀ 0 - δ₁) (x₀ 0 + δ₁),
      |x - γ t| < R := by
    intro t ht x hx
    by_contra hge
    have h0 := hfar t (Set.Ioo_subset_Icc_self (ht_sub ht)) (x - γ t) (not_lt.mp hge)
    rw [sub_add_cancel, hφ_eval] at h0
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [χ]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hη1 : η t = 1 := η.one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [η]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [hχ1, hη1, mul_one] at h0
    norm_num at h0
  have hpos_int :
      0 < (∫ t in Ioo 0 T, ∫ y in (-R)..0,
            sgn * res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t)) +
          (∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
            sgn * res (e1 (y + γ t)) t * φ (spacetimePoint (e1 (y + γ t)) t)) := by
    refine pos_split_double_integral hR hδ₁ (by positivity : 0 < sgn * res x₀ t₀ / 2)
      ht_sub hsupp_cont hterm_nonneg fun t ht => ?_
    have hγ_t : |γ t - γ t₀| < |x₀ 0 - γ t₀| / 4 := by
      have hd : dist t t₀ < δt := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact lt_of_lt_of_le (by simpa [Real.dist_eq] using hγ_close hd) (min_le_right _ _)
    have hγ_t_abs := abs_lt.mp hγ_t
    refine ⟨x₀ 0 - δ₁ - γ t, x₀ 0 + δ₁ - γ t, by ring, ?_, fun y hy =>
      hbox_ge t ht (y + γ t) ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have habs : |x₀ 0 - γ t₀| = γ t₀ - x₀ 0 := by rw [abs_of_neg (by linarith)]; ring
      intro y hy
      have hx_in : y + γ t ∈ Icc (x₀ 0 - δ₁) (x₀ 0 + δ₁) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hyR := abs_lt.mp (by simpa [add_sub_cancel_right] using hbox_in_R t ht (y + γ t) hx_in)
      exact ⟨hyR.1, by linarith [hy.2, hγ_t_abs.1, habs, hδ₁_sh]⟩
    · right
      have habs : |x₀ 0 - γ t₀| = x₀ 0 - γ t₀ := abs_of_pos (by linarith)
      intro y hy
      have hx_in : y + γ t ∈ Icc (x₀ 0 - δ₁) (x₀ 0 + δ₁) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hyR := abs_lt.mp (by simpa [add_sub_cancel_right] using hbox_in_R t ht (y + γ t) hx_in)
      exact ⟨by linarith [hy.1, hγ_t_abs.2, habs, hδ₁_sh], hyR.2.le⟩
  linarith

end Helpers

/-- **Rankine–Hugoniot characterization across a smooth shock curve.** Let `f` be a scalar
`C¹` flux, `T > 0`, and `γ` be `C¹` on `[0, T]`. Identify the spatial coordinate of `E 1`
with its coordinate `0`, and the scalar flux with `s ↦ EuclideanSpace.single 0 (f s)`.
Suppose `u ∈ L^∞(ℝ × (0, T))` has separate representatives `uMinus` and `uPlus` that are
`C¹` on the closed sides `0 ≤ t ≤ T, x ≤ γ(t)` and `0 ≤ t ≤ T, x ≥ γ(t)`, respectively.
They agree with `u` on their strict sides for `0 ≤ t < T`, including at time zero;
thus the essentially bounded data `u₀(x) = u(x, 0)` are the initial trace away from the
single point `x = γ(0)`. No compatibility of the two representatives on the shock is assumed.
The one-sided shock traces are `u₋(t) = uMinus(γ(t), t)` and
`u₊(t) = uPlus(γ(t), t)`.

Then `u` is an integral weak solution with data `u₀` if and only if
`u_t + (f(u))_x = 0` at every point with `0 < t < T` and `x ≠ γ(t)`, and
`γ'(t) * (u₊(t) - u₋(t)) = f(u₊(t)) - f(u₋(t))` for every `0 < t < T`.
The multiplicative jump identity includes the case of equal traces.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 139–141, https://doi.org/10.1090/gsm/019;
P. D. Lax, *Hyperbolic systems of conservation laws II*,
Comm. Pure Appl. Math. 10 (1957), 537–566, Section 2, pp. 542–544,
https://doi.org/10.1002/cpa.3160100406. -/
public theorem integral_weak_solution_iff_rankine_hugoniot
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    {u uMinus uPlus : E 1 → ℝ → ℝ}
    (hu : MemLp (Function.uncurry u) ∞ (volume.prod (volume.restrict (Ioo 0 T))))
    (hu₀ : MemLp (fun x => u x 0) ∞ volume)
    (hMinus : ContDiffOn ℝ 1 (Function.uncurry uMinus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ p.1 0 ≤ γ p.2})
    (hPlus : ContDiffOn ℝ 1 (Function.uncurry uPlus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ γ p.2 ≤ p.1 0})
    (hMinus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → x 0 < γ t →
      u x t = uMinus x t)
    (hPlus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → γ t < x 0 →
      u x t = uPlus x t) :
    MathlibExt.Analysis.ScalarConservationLawWanted.IsIntegralWeakSolution T
        (fun s => EuclideanSpace.single 0 (f s)) (fun x => u x 0) u ↔
      (∀ (x : E 1) (t : ℝ), t ∈ Ioo 0 T → x 0 ≠ γ t →
        deriv (fun s => u x s) t + partialDeriv 0 (fun y => f (u y t)) x = 0) ∧
      (∀ t ∈ Ioo 0 T,
        deriv γ t * (uPlus (EuclideanSpace.single 0 (γ t)) t -
          uMinus (EuclideanSpace.single 0 (γ t)) t) =
        f (uPlus (EuclideanSpace.single 0 (γ t)) t) -
          f (uMinus (EuclideanSpace.single 0 (γ t)) t)) := by
  have hF_lip : LocallyLipschitz (fun s : ℝ => EuclideanSpace.single (0 : Fin 1) (f s)) :=
    e1.lipschitzWith.locallyLipschitz.comp hf.locallyLipschitz
  constructor
  · intro ⟨_, _, _, hweak⟩
    have hpde := pde_of_weak_solution hT hf hγ hMinus hPlus hMinus_eq hPlus_eq hweak
    refine ⟨hpde, fun t₀ ht₀ => ?_⟩
    let J : ℝ → ℝ := fun t =>
      deriv γ t * (uPlus (e1 (γ t)) t - uMinus (e1 (γ t)) t) -
        (f (uPlus (e1 (γ t)) t) - f (uMinus (e1 (γ t)) t))
    have hJ_cont : ContinuousOn J (Ioo 0 T) := by
      have hγ'_c : ContinuousOn (deriv γ) (Ioo 0 T) :=
        ((continuousOn_derivWithin_Icc hT hγ).mono Set.Ioo_subset_Icc_self).congr fun t ht =>
          (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
      have harg : ContinuousOn (fun t => (e1 (γ t), t)) (Ioo 0 T) :=
        (e1.continuous.comp_continuousOn (hγ.continuousOn.mono Set.Ioo_subset_Icc_self)).prodMk
          continuousOn_id
      have huP_c := hPlus.continuousOn.comp harg fun t ht =>
        ⟨Set.Ioo_subset_Icc_self ht, by simp [e1_coord]⟩
      have huM_c := hMinus.continuousOn.comp harg fun t ht =>
        ⟨Set.Ioo_subset_Icc_self ht, by simp [e1_coord]⟩
      exact (hγ'_c.mul (huP_c.sub huM_c)).sub
        ((hf.continuous.comp_continuousOn huP_c).sub (hf.continuous.comp_continuousOn huM_c))
    obtain ⟨Mγ, hMγ⟩ :=
      (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max Mγ 0 + 1
    let χ : ContDiffBump (0 : ℝ) := ⟨M, M + 1, by positivity, by linarith⟩
    have hχ_one : ∀ t ∈ Icc 0 T, χ (γ t) = 1 := by
      intro t ht
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have h1 : |γ t| ≤ Mγ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hMγ ⟨t, ht, rfl⟩
      have h2 : Mγ ≤ max Mγ 0 := le_max_left _ _
      linarith
    have hJ0 : J t₀ = 0 := by
      refine eq_zero_of_integral_bump_eq_zero_1d ht₀ hJ_cont ?_
      intro r hr h1 h2 η hη
      let φ : E 2 → ℝ := fun z => χ (z 1) * η (z 0)
      have hφ_test : IsTestFunctionOn (spacetimeTestDomain T) φ := by
        refine ⟨?_, ?_, ?_⟩
        · exact (χ.contDiff.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff).mul
            (η.contDiff.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff)
        · rw [HasCompactSupport]
          have hsub : tsupport φ ⊆ {w : E 2 | |w 1| ≤ M + 1 ∧ |w 0 - t₀| ≤ r} := by
            refine closure_minimal ?_ ?_
            · intro w hw
              have hd1 : |w 1| ≤ M + 1 := by
                by_contra hgt
                exact left_ne_zero_of_mul hw
                  (χ.zero_of_le_dist (by simpa [Real.dist_eq] using (not_le.mp hgt).le))
              have hd2 : |w 0 - t₀| ≤ r := by
                by_contra hgt
                exact right_ne_zero_of_mul hw
                  (η.zero_of_le_dist (by rw [hη, Real.dist_eq]; exact (not_le.mp hgt).le))
              exact ⟨hd1, hd2⟩
            · exact (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous.abs
                  continuous_const).inter
                (isClosed_le ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub
                  continuous_const).abs continuous_const)
          refine IsCompact.of_isClosed_subset
            (isCompact_closedBall (0 : E 2) (M + 1 + |t₀| + r)) isClosed_closure ?_
          intro z hz
          obtain ⟨hz1, hz0⟩ := hsub hz
          rw [Metric.mem_closedBall, dist_zero_right]
          have hn : ‖z‖ ≤ |z 0| + |z 1| := by
            have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
              simp [Real.norm_eq_abs]
            have hle_sq : ‖z‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
              nlinarith [sq_abs (z 0), sq_abs (z 1),
                mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]
            nlinarith [norm_nonneg z, abs_nonneg (z 0), abs_nonneg (z 1)]
          have hz0' : |z 0| ≤ |t₀| + r := by
            have := abs_add_le (z 0 - t₀) t₀; simp only [sub_add_cancel] at this; linarith
          linarith
        · intro z hz
          have hsub : tsupport φ ⊆ {w : E 2 | |w 0 - t₀| ≤ r} := by
            refine closure_minimal ?_
              (isClosed_le ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub
                continuous_const).abs continuous_const)
            intro w hw
            by_contra hgt
            exact right_ne_zero_of_mul hw
              (η.zero_of_le_dist (by rw [hη, Real.dist_eq]; exact (not_le.mp hgt).le))
          have hz0 : |z 0 - t₀| ≤ r := hsub hz
          have := abs_le.mp hz0
          change z 0 < T
          linarith
      obtain ⟨R, hR, _, hmaster⟩ :=
        rankine_hugoniot_master hT hf hγ hMinus hPlus hMinus_eq hPlus_eq hφ_test
      rw [hweak φ hφ_test] at hmaster
      have hres_m0 :
          ∫ t in Ioo 0 T, ∫ y in (-R)..0,
            (deriv (fun s => u (e1 (y + γ t)) s) t +
              partialDeriv 0 (fun z => f (u z t)) (e1 (y + γ t))) *
              φ (spacetimePoint (e1 (y + γ t)) t) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        rw [hpde (e1 (y + γ t)) t ht (by simp [e1_coord, ne_of_lt hy.2]), zero_mul]
      have hres_p0 :
          ∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
            (deriv (fun s => u (e1 (y + γ t)) s) t +
              partialDeriv 0 (fun z => f (u z t)) (e1 (y + γ t))) *
              φ (spacetimePoint (e1 (y + γ t)) t) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        rw [hpde (e1 (y + γ t)) t ht (by simp [e1_coord, ne_of_gt hy.1]), zero_mul]
      rw [hres_m0, hres_p0, neg_zero, sub_zero, zero_add] at hmaster
      have hcongr :
          ∫ t in Ioo 0 T, J t * η t =
            ∫ t in Ioo 0 T,
              (deriv γ t * (uPlus (e1 (γ t)) t - uMinus (e1 (γ t)) t) -
                (f (uPlus (e1 (γ t)) t) - f (uMinus (e1 (γ t)) t))) *
                φ (spacetimePoint (e1 (γ t)) t) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have hφt : φ (spacetimePoint (e1 (γ t)) t) = η t := by
          simp [φ, spacetimePoint_zero, spacetimePoint_one, e1_coord,
            hχ_one t (Set.Ioo_subset_Icc_self ht)]
        rw [hφt]
      rw [hcongr, ← hmaster]
    exact sub_eq_zero.mp hJ0
  · intro ⟨hpde, hrh⟩
    refine ⟨hF_lip, hu₀, hu, fun φ hφ => ?_⟩
    obtain ⟨R, hR, _, hmaster⟩ :=
      rankine_hugoniot_master hT hf hγ hMinus hPlus hMinus_eq hPlus_eq hφ
    rw [hmaster]
    have hres_m0 :
        ∫ t in Ioo 0 T, ∫ y in (-R)..0,
          (deriv (fun s => u (e1 (y + γ t)) s) t +
            partialDeriv 0 (fun z => f (u z t)) (e1 (y + γ t))) *
            φ (spacetimePoint (e1 (y + γ t)) t) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [hpde (e1 (y + γ t)) t ht (by simp [e1_coord, ne_of_lt hy.2]), zero_mul]
    have hres_p0 :
        ∫ t in Ioo 0 T, ∫ y in (0 : ℝ)..R,
          (deriv (fun s => u (e1 (y + γ t)) s) t +
            partialDeriv 0 (fun z => f (u z t)) (e1 (y + γ t))) *
            φ (spacetimePoint (e1 (y + γ t)) t) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [hpde (e1 (y + γ t)) t ht (by simp [e1_coord, ne_of_gt hy.1]), zero_mul]
    have hjump0 :
        ∫ t in Ioo 0 T,
          (deriv γ t * (uPlus (e1 (γ t)) t - uMinus (e1 (γ t)) t) -
            (f (uPlus (e1 (γ t)) t) - f (uMinus (e1 (γ t)) t))) *
            φ (spacetimePoint (e1 (γ t)) t) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have h := hrh t ht
      simp only [e1_apply]
      rw [h, sub_self, zero_mul]
    rw [hres_m0, hres_p0, hjump0]
    ring

end MathlibExt.Analysis.RankineHugoniotWanted
