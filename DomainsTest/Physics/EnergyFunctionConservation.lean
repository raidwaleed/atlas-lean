/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.EnergyFunctionConservation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Domains.Physics.EnergyFunctionConservation`

1. Positive nonzero test (`test_energy_function_conservation_harmonic_oscillator`):
   1D harmonic oscillator $L(t, x, v) = \frac{1}{2} v_0^2 - \frac{1}{2} x_0^2$ with solution
   $q(t) = (\cos t)$, verifying all hypotheses and all three conclusions of
   `energy_function_derivative`, including nonzero conserved energy $h = \frac{1}{2} \ne 0$ and
   nonzero natural-Lagrangian energy $h(0, (1), (2)) = \frac{5}{2} \ne 0$.
2. Genuine negative boundary test (`test_boundary_time_dependent_lagrangian_not_conserved`):
   drops only time-independence ($\partial_t L = 0$) with $L(t, x, v) = \frac{1}{2} v_0^2 + t$ and
   constant solution $q(t) = 0$, verifying that Euler–Lagrange holds while
   $h(0, q(0), q'(0)) = 0 \ne -1 = h(1, q(1), q'(1))$.
-/

open Set Matrix WantedExt.Physics

namespace DomainsTest.Physics.EnergyFunctionConservation

/-- Positive nonzero test: 1D harmonic oscillator
$L(t, x, v) = \frac{1}{2} v_0^2 - \frac{1}{2} x_0^2$ with solution $q(t) = (\cos t)$ has
conserved nonzero energy $h = \frac{1}{2}$. -/
theorem test_energy_function_conservation_harmonic_oscillator :
    let L : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun _ x v => 1 / 2 * (v 0) ^ 2 - 1 / 2 * (x 0) ^ 2
    let q : ℝ → Fin 1 → ℝ := fun t _ => Real.cos t
    let h : (ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun L t x v => fderiv ℝ (fun w => L t x w) v v - L t x v
    (∀ t : ℝ, h L t (q t) (deriv q t) = 1 / 2) ∧
    h L 0 (q 0) (deriv q 0) ≠ 0 ∧
    h (fun _ x v => 1 / 2 * (v ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v) -
      1 / 2 * (x 0) ^ 2) 0 (fun _ => 1) (fun _ => 2) = 5 / 2 := by
  intro L q h
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have hI : IsOpen (univ : Set ℝ) ∧ (univ : Set ℝ).OrdConnected ∧ (univ : Set ℝ).Nonempty :=
    ⟨isOpen_univ, ordConnected_univ, ⟨0, mem_univ _⟩⟩
  have hL : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) => L p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ univ) := by
    refine ContDiff.contDiffOn ?_
    have hv : ContDiff ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.2.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp (contDiff_snd.comp contDiff_snd)
    have hx : ContDiff ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.2.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp (contDiff_fst.comp contDiff_snd)
    exact ((contDiff_const.mul (hv.pow 2)).sub (contDiff_const.mul (hx.pow 2)))
  have hq : ContDiffOn ℝ 2 q univ := by
    refine ContDiff.contDiffOn ?_
    rw [contDiff_pi]
    intro _
    exact Real.contDiff_cos.of_le le_top
  have hq_deriv : ∀ t : ℝ, deriv q t = fun _ => -Real.sin t := fun t => by
    have hd : HasDerivAt q (fun _ => -Real.sin t) t := by
      have hq_eq : q = fun s => Real.cos s • (fun _ : Fin 1 => (1 : ℝ)) := by ext s i; simp [q]
      have hv_eq : (fun _ : Fin 1 => -Real.sin t) = (-Real.sin t) • (fun _ : Fin 1 => (1 : ℝ)) := by
        ext i; simp
      rw [hq_eq, hv_eq]
      exact (Real.hasDerivAt_cos t).smul_const (fun _ : Fin 1 => (1 : ℝ))
    exact hd.deriv
  have hfderiv_v : ∀ (s : ℝ) (x v : Fin 1 → ℝ),
      fderiv ℝ (fun w => L s x w) v = v 0 • proj0 := by
    intro s x v
    have h1 : HasFDerivAt (fun w : Fin 1 → ℝ => w 0) proj0 v := hasFDerivAt_apply 0 v
    have h2 : HasFDerivAt (fun w : Fin 1 → ℝ => (w 0) ^ 2) ((2 * v 0) • proj0) v := by
      simpa [pow_two, two_mul, add_smul] using h1.fun_mul h1
    have h3 : HasFDerivAt (fun w : Fin 1 → ℝ => L s x w)
        ((1 / 2 : ℝ) • ((2 * v 0) • proj0)) v := by
      simpa [L] using (h2.const_mul (1 / 2 : ℝ)).sub_const (1 / 2 * (x 0) ^ 2)
    rw [h3.fderiv, smul_smul]
    congr 1
    ring
  have hfderiv_x : ∀ (s : ℝ) (x v : Fin 1 → ℝ),
      fderiv ℝ (fun y => L s y v) x = (-x 0) • proj0 := by
    intro s x v
    have h1 : HasFDerivAt (fun y : Fin 1 → ℝ => y 0) proj0 x := hasFDerivAt_apply 0 x
    have h2 : HasFDerivAt (fun y : Fin 1 → ℝ => (y 0) ^ 2) ((2 * x 0) • proj0) x := by
      simpa [pow_two, two_mul, add_smul] using h1.fun_mul h1
    have h3 : HasFDerivAt (fun y : Fin 1 → ℝ => L s y v)
        (-((1 / 2 : ℝ) • ((2 * x 0) • proj0))) x := by
      simpa [L] using (hasFDerivAt_const (1 / 2 * (v 0) ^ 2) x).fun_sub (h2.const_mul (1 / 2 : ℝ))
    rw [h3.fderiv]
    ext u
    simp only [neg_apply, smul_apply, smul_eq_mul]
    ring
  have hEL : ∀ t ∈ (univ : Set ℝ),
      deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
        fderiv ℝ (fun y => L t y (deriv q t)) (q t) := by
    intro t _
    have hfun : (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) =
        fun s => (-Real.sin s) • proj0 := by
      ext s u
      rw [hfderiv_v s (q s) (deriv q s), hq_deriv s]
    rw [hfun, hfderiv_x t (q t) (deriv q t)]
    have hd : HasDerivAt (fun s => (-Real.sin s) • proj0) ((-Real.cos t) • proj0) t :=
      (Real.hasDerivAt_sin t).neg.smul_const proj0
    simpa [q] using hd.deriv
  have hres := energy_function_derivative univ univ hI isOpen_univ L hL q hq
    (fun _ _ => mem_univ _) hEL
  have hdt_zero : ∀ t ∈ (univ : Set ℝ), ∀ x ∈ (univ : Set (Fin 1 → ℝ)), ∀ v,
      deriv (fun s => L s x v) t = 0 := fun _ _ _ _ _ => deriv_const _ _
  have hconst := hres.2.1 hdt_zero
  have h0 : h L 0 (q 0) (deriv q 0) = 1 / 2 := by
    dsimp only [h]
    rw [hq_deriv 0, hfderiv_v 0 (q 0) (fun _ => -Real.sin 0)]
    simp only [L, q, proj0, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Real.sin_zero, Real.cos_zero]
    norm_num
  refine ⟨fun t => (hconst t (mem_univ _) 0 (mem_univ _)).trans h0, by rw [h0]; norm_num, ?_⟩
  have hnat := hres.2.2 (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun x => 1 / 2 * (x 0) ^ 2)
    (fun _ => Matrix.isSymm_one) 0 (fun _ => 1) (fun _ => 2)
  refine Eq.trans hnat ?_
  simp [dotProduct, Matrix.mulVec]
  norm_num

/-- Negative boundary test: dropping only time-independence ($\partial_t L = 0$) breaks
conservation of the energy function along an Euler–Lagrange solution. -/
theorem test_boundary_time_dependent_lagrangian_not_conserved :
    let L : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun t _ v => 1 / 2 * (v 0) ^ 2 + t
    let q : ℝ → Fin 1 → ℝ := fun _ _ => 0
    let h : (ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun L t x v => fderiv ℝ (fun w => L t x w) v v - L t x v
    (∀ t : ℝ,
      deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
        fderiv ℝ (fun y => L t y (deriv q t)) (q t)) ∧
    h L 0 (q 0) (deriv q 0) ≠ h L 1 (q 1) (deriv q 1) := by
  intro L q h
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have hq_deriv : ∀ t : ℝ, deriv q t = 0 := fun t => deriv_const t (0 : Fin 1 → ℝ)
  have hfderiv_v : ∀ (s : ℝ) (x : Fin 1 → ℝ),
      fderiv ℝ (fun w => L s x w) 0 = 0 := by
    intro s x
    have h1 : HasFDerivAt (fun w : Fin 1 → ℝ => w 0) proj0 0 := hasFDerivAt_apply 0 0
    have h2 : HasFDerivAt (fun w : Fin 1 → ℝ => (w 0) ^ 2) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
      simpa [pow_two] using h1.fun_mul h1
    have h3 : HasFDerivAt (fun w : Fin 1 → ℝ => L s x w) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
      simpa [L] using (h2.const_mul (1 / 2 : ℝ)).add_const s
    exact h3.fderiv
  constructor
  · intro t
    have hfun : (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) =
        fun _ => (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) := by
      ext s u
      rw [hq_deriv s, hfderiv_v s (q s)]
    rw [hfun, deriv_const]
    symm
    exact fderiv_const_apply _
  · dsimp only [h]
    rw [hq_deriv 0, hq_deriv 1, hfderiv_v 0 (q 0), hfderiv_v 1 (q 1)]
    simp only [zero_apply, L, Pi.zero_apply]
    norm_num

end DomainsTest.Physics.EnergyFunctionConservation
