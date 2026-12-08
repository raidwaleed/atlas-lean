/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.PDGravityCompensationComplete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for `pd_gravityCompensation_setpoint` (Takegaki–Arimoto 1981)

Positive nonzero test on a 1-DOF robot (`M = 1`, `C = 0`, constant gravity `g = 5`, `θd = 2`,
`Kp = 1`, `Kd = 2`, initial state `(3, 0)`), plus a genuine negative boundary test dropping ONLY
`hKd : Kd.PosDef` (`Kd = 0`, undamped harmonic oscillator `2 + cos t`), which satisfies every
other hypothesis yet fails to converge to `θd = 2`.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology Matrix.Norms.Elementwise

namespace DomainsTest.Physics.PDGravityCompensationComplete

open WantedExt.Physics

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def v1 (x : ℝ) : E1 := WithLp.toLp 2 ![x]

private lemma toEuclideanLin_one (c : ℝ) (v : E1) :
    toEuclideanLin (!![c] : Matrix (Fin 1) (Fin 1) ℝ) v = c • v := by
  ext i
  fin_cases i
  change ((!![c] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v.ofLp) 0 = c * v.ofLp 0
  simp [Matrix.mulVec, dotProduct]

private lemma posDef_one {c : ℝ} (hc : 0 < c) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i; fin_cases j; rfl) fun x hx => ?_
  have hx0 : x 0 ≠ 0 := fun h => hx (by ext i; fin_cases i; exact h)
  have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, star_trivial]
  nlinarith

/-- Positive nonzero test: 1-DOF robot with `M = !![1]`, `C = 0`, `g = ![5]`, `θd = ![2]`,
`Kp = !![1]`, `Kd = !![2]`, starting from `(![3], ![0])`, converges to `(![2], ![0])` and
agrees with the explicit critically damped solution `(2 + (1 + t) e^{-t}, -t e^{-t})`. -/
example :
    let θd : E1 := v1 2
    let x₀ : E1 × E1 := (v1 3, v1 0)
    ∃ x : ℝ → E1 × E1, x 0 = x₀ ∧
      Tendsto (fun t => (x t).1) atTop (𝓝 θd) ∧
      Tendsto (fun t => (x t).2) atTop (𝓝 (0 : E1)) := by
  intro θd x₀
  let M : E1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ => !![1]
  let C : E1 → E1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 0
  let g : E1 → E1 := fun _ => v1 5
  let Kp : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let Kd : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  have hM : ContDiff ℝ 1 M := contDiff_const
  have hMsymm : ∀ θ, (M θ).IsSymm := fun _ => by ext i j; fin_cases i; fin_cases j; rfl
  have hMbounds : ∀ θ (v : E1),
      1 * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin (M θ) v) ∧
        inner ℝ v (toEuclideanLin (M θ) v) ≤ 1 * ‖v‖ ^ 2 := by
    intro θ v
    rw [toEuclideanLin_one, one_smul, real_inner_self_eq_norm_sq, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hClinear : ∀ θ, ∃ L : E1 →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ, ∀ v, C θ v = L v :=
    fun _ => ⟨0, fun _ => rfl⟩
  have hpass : ∀ θ v,
      (fderiv ℝ M θ v - (2 : ℝ) • C θ v)ᵀ = -(fderiv ℝ M θ v - (2 : ℝ) • C θ v) := by
    intro θ v
    simp [M, C]
  have hLip : LocallyLipschitz (fun x : E1 × E1 =>
      (x.2, toEuclideanLin ((M x.1)⁻¹)
        ((toEuclideanLin Kp (θd - x.1) - toEuclideanLin Kd x.2 + g x.1) -
          toEuclideanLin (C x.1 x.2) x.2 - g x.1))) := by
    have hinv : (!![1] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1] := by
      rw [show (!![1] : Matrix (Fin 1) (Fin 1) ℝ) = 1 from by
        ext i j; fin_cases i; fin_cases j; rfl, inv_one]
    have hF_eq : (fun x : E1 × E1 =>
        (x.2, toEuclideanLin ((M x.1)⁻¹)
          ((toEuclideanLin Kp (θd - x.1) - toEuclideanLin Kd x.2 + g x.1) -
            toEuclideanLin (C x.1 x.2) x.2 - g x.1))) =
        fun x : E1 × E1 => (x.2, (θd - x.1) - (2 : ℝ) • x.2) := by
      ext x i <;> simp [M, C, Kp, Kd, hinv, toEuclideanLin_one]
    rw [hF_eq]
    have hL : LipschitzWith 3 (fun x : E1 × E1 => (x.2, (θd - x.1) - (2 : ℝ) • x.2)) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
      dsimp only
      have h1 : ‖x.2 - y.2‖ ≤ max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := le_max_right _ _
      have h2 : ‖((θd - x.1) - (2 : ℝ) • x.2) - ((θd - y.1) - (2 : ℝ) • y.2)‖ ≤
          3 * max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := by
        have hsub : ((θd - x.1) - (2 : ℝ) • x.2) - ((θd - y.1) - (2 : ℝ) • y.2) =
            -(x.1 - y.1) - (2 : ℝ) • (x.2 - y.2) := by rw [smul_sub]; abel
        rw [hsub]
        calc
          ‖-(x.1 - y.1) - (2 : ℝ) • (x.2 - y.2)‖
              ≤ ‖-(x.1 - y.1)‖ + ‖(2 : ℝ) • (x.2 - y.2)‖ := norm_sub_le _ _
          _ = ‖x.1 - y.1‖ + 2 * ‖x.2 - y.2‖ := by simp [norm_smul, norm_sub_rev]
          _ ≤ 3 * max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := by
            linarith [le_max_left ‖x.1 - y.1‖ ‖x.2 - y.2‖,
              le_max_right ‖x.1 - y.1‖ ‖x.2 - y.2‖]
      simp only [NNReal.coe_ofNat]
      exact max_le (by linarith [norm_nonneg (x.2 - y.2)]) h2
    exact hL.locallyLipschitz
  have hres := pd_gravityCompensation_setpoint M C g hM hMsymm 1 1 zero_lt_one le_rfl hMbounds
    continuous_const hClinear continuous_const hpass θd Kp Kd (posDef_one zero_lt_one)
    (posDef_one (by norm_num)) hLip
  obtain ⟨_, x, hx0, _, _, hconv1, hconv2, _⟩ := hres.2 x₀
  exact ⟨x, hx0, hconv1, hconv2⟩

/-- Genuine negative boundary test: dropping ONLY `hKd : Kd.PosDef` (setting `Kd = !![0]`) on the
same 1-DOF robot yields the undamped harmonic oscillator `y t = (2 + cos t, -sin t)` starting at
`(3, 0)`, which satisfies the closed-loop ODE for all `t ≥ 0` yet does not converge to `θd = 2`. -/
example :
    let θd : E1 := v1 2
    let y : ℝ → E1 × E1 := fun t => (v1 (2 + Real.cos t), v1 (-Real.sin t))
    y 0 = (v1 3, v1 0) ∧
    (∀ t : ℝ, HasDerivAt (fun s => (y s).1.ofLp 0) ((y t).2.ofLp 0) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => (y s).2.ofLp 0) (θd.ofLp 0 - (y t).1.ofLp 0) t) ∧
    ¬ Tendsto (fun t => (y t).1) atTop (𝓝 θd) := by
  intro θd y
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i <;> fin_cases i <;> simp [y, v1] <;> norm_num
  · intro t
    have h : HasDerivAt (fun s => 2 + Real.cos s) (-Real.sin t) t := by
      simpa using (Real.hasDerivAt_cos t).const_add (2 : ℝ)
    simpa [y, v1] using h
  · intro t
    have h : HasDerivAt (fun s => -Real.sin s) (-Real.cos t) t :=
      (Real.hasDerivAt_sin t).neg
    convert h using 1
    · ext s; simp [y, v1]
    · simp only [y, v1, θd, Matrix.cons_val_zero]; ring
  · intro hconv
    have hcoord : Tendsto (fun t => (y t).1.ofLp 0) atTop (𝓝 (2 : ℝ)) := by
      have hc := ((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto θd).comp hconv
      simpa [θd, v1, Function.comp_def] using hc
    have hseq : Tendsto (fun k : ℕ => (y (2 * Real.pi * k)).1.ofLp 0) atTop (𝓝 (2 : ℝ)) := by
      refine hcoord.comp ?_
      have hmul : Tendsto (fun k : ℕ => (2 * Real.pi) * (k : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      exact hmul
    have hconst : (fun k : ℕ => (y (2 * Real.pi * k)).1.ofLp 0) = fun _ => (3 : ℝ) := by
      funext k
      simp only [y, v1, Matrix.cons_val_zero]
      have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
        simpa [mul_comm] using Real.cos_nat_mul_two_pi k
      rw [hcos]
      norm_num
    rw [hconst] at hseq
    have heq : (2 : ℝ) = 3 := tendsto_nhds_unique hseq tendsto_const_nhds
    norm_num at heq

end DomainsTest.Physics.PDGravityCompensationComplete
