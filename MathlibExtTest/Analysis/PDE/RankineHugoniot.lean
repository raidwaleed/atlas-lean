/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.RankineHugoniot
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Analysis.PDE.RankineHugoniot`

1. Positive nonzero test (`test_rankine_hugoniot_burgers_shock`):
   Inviscid Burgers' equation $u_t + (\frac{1}{2} u^2)_x = 0$ on $(0, 1)$ with piecewise-constant
   shock $u_L = 2$ for $x < t$ and $u_R = 0$ for $x \ge t$ along $\gamma(t) = t$ (nonzero shock
   speed $\gamma'(t) = 1 = \frac{f(0) - f(2)}{0 - 2}$), verifying `IsIntegralWeakSolution` via
   `integral_weak_solution_iff_rankine_hugoniot`.
2. Genuine negative boundary test (`test_boundary_wrong_shock_speed_not_weak_solution`):
   same Burgers flux and jump $u_L = 2, u_R = 0$ (interior PDE holds everywhere off the shock!),
   but wrong shock speed $\gamma(t) = 2 t$ ($\gamma'(t) = 2 \ne 1$), proving
   `¬ IsIntegralWeakSolution` via `integral_weak_solution_iff_rankine_hugoniot`.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.ScalarConservationLawWanted (IsIntegralWeakSolution)
open MathlibExt.Analysis.RankineHugoniotWanted

namespace MathlibExtTest.Analysis.PDE.RankineHugoniot

/-- Inviscid Burgers flux $f(s) = s^2 / 2$. -/
private noncomputable def burgersFlux (s : ℝ) : ℝ := s ^ 2 / 2

private lemma burgersFlux_contDiff : ContDiff ℝ 1 burgersFlux :=
  (contDiff_id.pow 2).div_const 2

/-- Piecewise-constant shock wave of speed $c$: $u(x, t) = 2$ for $x < c t$ and $0$ otherwise. -/
private noncomputable def shockWave (c : ℝ) (x : E 1) (t : ℝ) : ℝ :=
  if x 0 < c * t then 2 else 0

private lemma shockWave_memLp (c : ℝ) :
    MemLp (Function.uncurry (shockWave c)) ∞ (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  refine memLp_top_of_bound ?_ 2 ?_
  · have hmeas : Measurable (Function.uncurry (shockWave c)) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
        measurable_fst) (measurable_const.mul measurable_snd)
    exact hmeas.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.uncurry, shockWave]
    split_ifs <;> norm_num

private lemma shockWave_init_memLp (c : ℝ) :
    MemLp (fun x : E 1 => shockWave c x 0) ∞ volume := by
  refine memLp_top_of_bound ?_ 2 ?_
  · have hmeas : Measurable (fun x : E 1 => shockWave c x 0) :=
      Measurable.ite (measurableSet_lt (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
        measurable_const) measurable_const measurable_const
    exact hmeas.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    simp only [shockWave]
    split_ifs <;> norm_num

private lemma shockWave_interior_pde (c : ℝ) (x : E 1) (t : ℝ) (_ht : t ∈ Ioo (0 : ℝ) 1)
    (hne : x 0 ≠ c * t) :
    deriv (fun s => shockWave c x s) t +
      partialDeriv 0 (fun y => burgersFlux (shockWave c y t)) x = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev_t : (fun s => shockWave c x s) =ᶠ[nhds t] fun _ => (2 : ℝ) := by
      have hc : ContinuousAt (fun s => c * s - x 0) t :=
        (continuous_const.mul continuous_id).continuousAt.sub continuousAt_const
      filter_upwards [hc.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))] with s hs
      simp [shockWave, sub_pos.mp hs]
    have hev_x : (fun y => burgersFlux (shockWave c y t)) =ᶠ[nhds x] fun _ => burgersFlux 2 := by
      have hc : ContinuousAt (fun y : E 1 => c * t - y 0) x :=
        continuousAt_const.sub (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt
      filter_upwards [hc.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))] with y hy
      simp [shockWave, sub_pos.mp hy]
    rw [hev_t.deriv_eq, deriv_const, partialDeriv, hev_x.fderiv_eq, fderiv_const_apply]
    simp
  · have hev_t : (fun s => shockWave c x s) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      have hc : ContinuousAt (fun s => x 0 - c * s) t :=
        continuousAt_const.sub (continuous_const.mul continuous_id).continuousAt
      filter_upwards [hc.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))] with s hs
      have : ¬ x 0 < c * s := not_lt.mpr (sub_pos.mp hs).le
      simp [shockWave, this]
    have hev_x : (fun y => burgersFlux (shockWave c y t)) =ᶠ[nhds x] fun _ => burgersFlux 0 := by
      have hc : ContinuousAt (fun y : E 1 => y 0 - c * t) x :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt.sub continuousAt_const
      filter_upwards [hc.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))] with y hy
      have : ¬ y 0 < c * t := not_lt.mpr (sub_pos.mp hy).le
      simp [shockWave, this]
    rw [hev_t.deriv_eq, deriv_const, partialDeriv, hev_x.fderiv_eq, fderiv_const_apply]
    simp

/-- Positive nonzero test: Burgers shock $u_L = 2, u_R = 0$ with Rankine–Hugoniot speed
$\gamma(t) = t$ ($\gamma'(t) = 1 = (f(0) - f(2)) / (0 - 2)$) is an integral weak solution. -/
theorem test_rankine_hugoniot_burgers_shock :
    IsIntegralWeakSolution 1 (fun s => EuclideanSpace.single 0 (burgersFlux s))
      (fun x => shockWave 1 x 0) (shockWave 1) := by
  rw [integral_weak_solution_iff_rankine_hugoniot (hT := one_pos)
    (hf := burgersFlux_contDiff) (γ := fun t => 1 * t)
    (hγ := (contDiff_const.mul contDiff_id).contDiffOn)
    (uMinus := fun _ _ => 2) (uPlus := fun _ _ => 0)
    (hu := shockWave_memLp 1) (hu₀ := shockWave_init_memLp 1)
    (hMinus := contDiffOn_const) (hPlus := contDiffOn_const)
    (hMinus_eq := fun x t _ hlt => by simp only [shockWave, hlt, ↓reduceIte])
    (hPlus_eq := fun x t _ hgt => by simp only [shockWave, not_lt.mpr hgt.le, ↓reduceIte])]
  refine ⟨shockWave_interior_pde 1, fun t _ => ?_⟩
  have hd : deriv (fun s : ℝ => 1 * s) t = 1 := by
    simp
  rw [hd]
  norm_num [burgersFlux]

/-- Negative boundary test: dropping only the Rankine–Hugoniot jump condition (same Burgers flux
and jump $u_L = 2, u_R = 0$, interior PDE holds everywhere off the shock, but wrong shock speed
$\gamma(t) = 2 t$ with $\gamma'(t) = 2 \ne 1$) yields a non-weak-solution. -/
theorem test_boundary_wrong_shock_speed_not_weak_solution :
    ¬ IsIntegralWeakSolution 1 (fun s => EuclideanSpace.single 0 (burgersFlux s))
      (fun x => shockWave 2 x 0) (shockWave 2) := by
  rw [integral_weak_solution_iff_rankine_hugoniot (hT := one_pos)
    (hf := burgersFlux_contDiff) (γ := fun t => 2 * t)
    (hγ := (contDiff_const.mul contDiff_id).contDiffOn)
    (uMinus := fun _ _ => 2) (uPlus := fun _ _ => 0)
    (hu := shockWave_memLp 2) (hu₀ := shockWave_init_memLp 2)
    (hMinus := contDiffOn_const) (hPlus := contDiffOn_const)
    (hMinus_eq := fun x t _ hlt => by simp [shockWave, hlt])
    (hPlus_eq := fun x t _ hgt => by simp [shockWave, not_lt.mpr hgt.le])]
  intro ⟨_, hrh⟩
  have hhalf := hrh (1 / 2) (by norm_num)
  have hd : deriv (fun s : ℝ => 2 * s) (1 / 2) = 2 := by
    simp
  rw [hd] at hhalf
  norm_num [burgersFlux] at hhalf

end MathlibExtTest.Analysis.PDE.RankineHugoniot
