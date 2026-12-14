/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.WaveFiniteSpeed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Metric MeasureTheory
open scoped Laplacian
open MathlibExt.Analysis.PDE.WaveFiniteSpeedWanted

namespace MathlibExtTest.Analysis.PDE.WaveFiniteSpeed

/-- Traveling wave $u(x, t) = \sin(x_0 - t)$ in 1D ($n = 1$, $c = 1$). -/
private noncomputable def travelingWave (p : EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  Real.sin (p.1 0 - p.2)

private lemma travelingWave_contDiff : ContDiff ℝ 2 travelingWave := by
  have hlin : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ => p.1 0 - p.2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst).sub contDiff_snd
  exact Real.contDiff_sin.comp hlin

private lemma travelingWave_solves_wave (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    iteratedDeriv 2 (fun s => travelingWave (x, s)) t =
      (1 : ℝ) ^ 2 * (Δ (fun y => travelingWave (y, t))) x := by
  have ht1 : ∀ s : ℝ, deriv (fun τ => Real.sin (x 0 - τ)) s = -Real.cos (x 0 - s) := by
    intro s
    have h1 : HasDerivAt (fun τ => x 0 - τ) (-1) s := by
      simpa using (hasDerivAt_const s (x 0)).fun_sub (hasDerivAt_id s)
    have h2 := (Real.hasDerivAt_sin (x 0 - s)).comp s h1
    simpa [Function.comp_def, mul_neg, mul_one] using h2.deriv
  have ht2 : iteratedDeriv 2 (fun s => travelingWave (x, s)) t = -Real.sin (x 0 - t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun s => travelingWave (x, s)) = fun s => -Real.cos (x 0 - s) :=
      funext ht1
    rw [hfun]
    have h1 : HasDerivAt (fun τ => x 0 - τ) (-1) t := by
      simpa using (hasDerivAt_const t (x 0)).fun_sub (hasDerivAt_id t)
    have h2 := ((Real.hasDerivAt_cos (x 0 - t)).comp t h1).neg
    simpa [Function.comp_def, mul_neg, mul_one, neg_neg] using h2.deriv
  have hx : (Δ (fun y => travelingWave (y, t))) x = -Real.sin (x 0 - t) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 1) ℝ)]
    dsimp only
    rw [Fin.sum_univ_one]
    have hbasis : (EuclideanSpace.basisFun (Fin 1) ℝ) 0 = EuclideanSpace.single 0 1 := by
      ext j
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    rw [hbasis, iteratedFDeriv_two_apply]
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0 - t)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sub_const t
    have hfd1 : ∀ y : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ (fun z => travelingWave (z, t)) y =
          Real.cos (y 0 - t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      intro y
      have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) => z 0 - t)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sub_const t
      exact ((Real.hasDerivAt_sin (y 0 - t)).comp_hasFDerivAt y hp).fderiv
    have hfun : fderiv ℝ (fun z => travelingWave (z, t)) =
        fun y => Real.cos (y 0 - t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
      funext hfd1
    rw [hfun]
    have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => Real.cos (y 0 - t))
        ((-Real.sin (x 0 - t)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (x 0 - t)).comp_hasFDerivAt x hproj
    have hfd2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 1) =>
          Real.cos (y 0 - t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        (((-Real.sin (x 0 - t)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x :=
      hcos.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    rw [hfd2.fderiv]
    simp [EuclideanSpace.proj]
  rw [ht2, hx, one_pow, one_mul]

/-- Positive nonzero test: the 1D traveling wave $u(x, t) = \sin(x_0 - t)$ is nonzero, solves the
wave equation with $c = 1$, has nonpositive energy derivative at $t = 1/2$, and satisfies
$E(1/2) \le E(0)$ on the backward cone from $(0, 1)$. -/
theorem travelingWave_energy_dissipation :
    travelingWave (0, Real.pi / 2) ≠ 0 ∧
    (∃ e' : ℝ, HasDerivAt (waveEnergy 1 travelingWave 0 1) e' (1 / 2) ∧ e' ≤ 0) ∧
    waveEnergy 1 travelingWave 0 1 (1 / 2) ≤ waveEnergy 1 travelingWave 0 1 0 := by
  have hmain := finite_speed_domain_of_dependence 1 le_rfl 1 one_pos travelingWave
    travelingWave_contDiff.contDiffOn (fun x t _ => travelingWave_solves_wave x t) 0 1 one_pos
  refine ⟨?_, hmain.1 (1 / 2) ⟨by norm_num, by norm_num⟩,
    hmain.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  simp [travelingWave, Real.sin_pi_div_two]

/-- Positive test of the domain-of-dependence clause at the apex $(x_0, t_0) = (0, 1)$ in 1D. -/
theorem domain_of_dependence_apex (u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (hwave : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t : ℝ, 0 < t →
      iteratedDeriv 2 (fun s => u (x, s)) t = (1 : ℝ) ^ 2 * (Δ (fun y => u (y, t))) x)
    (hinit : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 * 1),
      u (x, 0) = 0 ∧ derivWithin (fun s => u (x, s)) (Ici 0) 0 = 0) :
    u (0, 1) = 0 := by
  have hmain := finite_speed_domain_of_dependence 1 le_rfl 1 one_pos u hu hwave 0 1 one_pos
  exact hmain.2.2 hinit 1 ⟨by norm_num, le_rfl⟩ 0 (by simp)

/-- Negative boundary test: dropping only the wave-equation hypothesis (`hwave`) falsifies the
domain-of-dependence conclusion. For $u(x, t) = t^2$ with $n = 1$, $c = 1$, $t_0 = 1$, $u$ is
$C^2$ on $\mathbb{R} \times [0, \infty)$ with $u(x, 0) = 0$ and $u_t(x, 0) = 0$ everywhere, yet
$u(0, 1) = 1 \ne 0$ at the apex of the backward cone. -/
theorem wave_equation_hypothesis_necessary :
    let u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun p => p.2 ^ 2
    ContDiffOn ℝ 2 u (univ ×ˢ Ici 0) ∧
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 * 1),
      u (x, 0) = 0 ∧ derivWithin (fun s => u (x, s)) (Ici 0) 0 = 0) ∧
    ¬ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 * (1 - t)),
        u (x, t) = 0) := by
  intro u
  refine ⟨(contDiff_snd.pow 2).contDiffOn, ?_, ?_⟩
  · intro x _
    refine ⟨by simp [u], ?_⟩
    have hd : HasDerivWithinAt (fun s : ℝ => s ^ 2) 0 (Ici 0) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).hasDerivWithinAt
        (s := Ici 0)
      simpa [sq] using h
    simpa [u] using hd.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  · intro hvanish
    have h1 := hvanish 1 ⟨by norm_num, le_rfl⟩ 0 (by simp)
    norm_num [u] at h1

end MathlibExtTest.Analysis.PDE.WaveFiniteSpeed
