/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HamiltonianMonteCarlo.TransitionKernels
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Hamiltonian Monte Carlo transition kernels: examples

The momentum flip is an involution and the separable Hamiltonian at zero momentum is the
potential. With zero potential the leapfrog steps keep the momentum, so every Metropolis proposal
is accepted. The page's hypotheses on the mass matrix, the step size, the number of steps and the
duration do not change the kernels. Free flight is an exact Hamiltonian flow for the zero
potential. -/

namespace MathlibExtTest.Probability.HamiltonianMonteCarlo.TransitionKernels

open MeasureTheory ProbabilityTheory MathlibExt.Probability.HamiltonianMonteCarlo
  MathlibExt.Analysis.Numerical

example (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : momentumFlip (momentumFlip z) = z := by
  simp [momentumFlip]

example (U : (Fin 2 → ℝ) → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosDef) (q : Fin 2 → ℝ) :
    separableHamiltonian U M hM (q, 0) = U q := by
  simp [separableHamiltonian]

example (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosDef) (h : ℝ) (hh : 0 < h) (L : ℕ)
    (hL : 1 ≤ L) (q p : Fin 2 → ℝ) :
    acceptanceProbability (fun _ ↦ 0) M hM h hh L hL q p = 1 := by
  have hgrad : (fun q i ↦ fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) q (Pi.single i 1)) =
      fun _ ↦ (0 : Fin 2 → ℝ) := by
    funext q i
    simp
  have hmom : ∀ n z, ((stormerVerletMomentum M (fun _ ↦ (0 : Fin 2 → ℝ)) h)^[n] z).2 = z.2 := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply']
      simp [stormerVerletMomentum, ih]
  simp only [acceptanceProbability, hgrad, separableHamiltonian, hmom]
  simp

example (U : (Fin 2 → ℝ) → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM hM' : M.PosDef) (h : ℝ)
    (hh hh' : 0 < h) (L : ℕ) (hL hL' : 1 ≤ L) :
    unadjustedHMC U M hM h hh L hL = unadjustedHMC U M hM' h hh' L hL' ∧
      metropolisAdjustedHMC U M hM h hh L hL = metropolisAdjustedHMC U M hM' h hh' L hL' :=
  ⟨rfl, rfl⟩

example (U : (Fin 2 → ℝ) → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosDef)
    (φ : HamiltonianFlow U M hM) (T : ℝ) (hT hT' : 0 < T) :
    idealHMC U M hM φ T hT = idealHMC U M hM φ T hT' :=
  rfl

-- Free flight: with zero potential and identity mass, the exact flow is `(q, p) ↦ (q + t • p, p)`.
example : HamiltonianFlow (ι := Fin 2) (fun _ ↦ 0) 1 Matrix.PosDef.one where
  toFun t z := (z.1 + t • z.2, z.2)
  map_zero z := by simp
  hasDerivAt z t := by
    have h : HasDerivAt (fun s : ℝ ↦ (z.1 + s • z.2, z.2)) ((1 : ℝ) • z.2, 0) t :=
      (((hasDerivAt_id t).smul_const z.2).const_add z.1).prodMk (hasDerivAt_const t z.2)
    refine h.congr_deriv ?_
    ext i <;> simp
  measurable t := by fun_prop

end MathlibExtTest.Probability.HamiltonianMonteCarlo.TransitionKernels
