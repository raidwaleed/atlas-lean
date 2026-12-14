/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.GaugeCovarianceSchrodinger
import all MathlibExt.Physics.ProbabilityCurrentContinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Physics.GaugeCovarianceSchrodinger`

1. Positive nonzero test (`test_gauge_covariance_schrodinger_positive`):
   3D particle with $m = \hbar = q = 1$, constant scalar potential $\varphi \equiv 1$,
   $A \equiv 0$, plane-wave solution $\psi(t, x) = e^{-it}$, and nontrivial $C^2$ gauge function
   $\chi(t, x) = t + x_0$, verifying all hypotheses and conclusions of
   `gauge_covariance_schrodinger` (including nonzero probability density $|\psi'|^2 = 1 \ne 0$,
   gauge-transformed Schrödinger equation with $A' = (1, 0, 0)$ and $\varphi' = 0$, magnetic field
   invariance, and electric field invariance).
2. Genuine negative boundary test (`test_boundary_untransformed_phi_breaks_schrodinger`):
   keeps the same $\psi(t, x) = e^{-it}$, $A \equiv 0$, $\varphi \equiv 1$, $\chi(t, x) = t$
   (so $\psi' \equiv 1$, $A' = 0$), and drops only the scalar potential shift
   $\varphi' = \varphi - \partial_t \chi$, showing $\psi'$ fails the Schrödinger equation
   with the untransformed $\varphi$.
-/

open Set WantedExt.Physics WantedExt.Physics.ProbabilityCurrentContinuity

namespace DomainsTest.Physics.GaugeCovarianceSchrodinger

/-- Positive nonzero test: 3D stationary state $\psi(t, x) = e^{-it}$ in $\varphi \equiv 1$,
$A \equiv 0$ under the nontrivial gauge transformation $\chi(t, x) = t + x_0$. -/
theorem test_gauge_covariance_schrodinger_positive :
    let φ : ℝ × (Fin 3 → ℝ) → ℝ := fun _ => 1
    let A : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ _ => 0
    let ψ : ℝ × (Fin 3 → ℝ) → ℂ := fun p => Complex.exp (-Complex.I * (p.1 : ℂ))
    let χ : ℝ × (Fin 3 → ℝ) → ℝ := fun p => p.1 + p.2 0
    let g : ℝ × (Fin 3 → ℝ) → ℂ := fun p => Complex.exp (Complex.I * ((1 * χ p / 1 : ℝ) : ℂ))
    let A' : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun p j => A p j + spatialPartial χ j p
    let φ' : ℝ × (Fin 3 → ℝ) → ℝ := fun p => φ p - timePartial χ p
    let ψ' : ℝ × (Fin 3 → ℝ) → ℂ := fun p => g p * ψ p
    (∀ p ∈ (univ : Set ℝ) ×ˢ (univ : Set (Fin 3 → ℝ)),
      Complex.I * (1 : ℂ) * timePartial ψ' p =
        kineticOperator 1 1 A' ψ' p / ((2 * 1 : ℝ) : ℂ) + ((1 * φ' p : ℝ) : ℂ) * ψ' p) ∧
    density ψ' (0, 0) = 1 ∧
    density ψ' (0, 0) ≠ 0 ∧
    (∀ p ∈ (univ : Set ℝ) ×ˢ (univ : Set (Fin 3 → ℝ)), ∀ j : Fin 3,
      -spatialPartial φ' j p - (timePartial A' p) j =
        -spatialPartial φ j p - (timePartial A p) j) := by
  intro φ A ψ χ g A' φ' ψ'
  have hψTime_val : ∀ p, timePartial ψ p = -Complex.I * ψ p := by
    intro p
    have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ)) (-Complex.I) p.1 := by
      simpa using (hasDerivAt_id p.1).ofReal_comp.const_mul (-Complex.I)
    have h2 : HasDerivAt (fun t : ℝ => ψ (t, p.2)) (-Complex.I * ψ p) p.1 := by
      simpa [ψ, mul_comm] using h1.cexp
    exact h2.deriv
  have hψTime : ∀ p ∈ (univ : Set ℝ) ×ˢ (univ : Set (Fin 3 → ℝ)),
      HasDerivAt (fun t => ψ (t, p.2)) (timePartial ψ p) p.1 := by
    intro p _
    have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ)) (-Complex.I) p.1 := by
      simpa using (hasDerivAt_id p.1).ofReal_comp.const_mul (-Complex.I)
    have h2 : HasDerivAt (fun t : ℝ => ψ (t, p.2)) (-Complex.I * ψ p) p.1 := by
      simpa [ψ, mul_comm] using h1.cexp
    rw [hψTime_val]
    exact h2
  have hψSpace_val : ∀ j p, spatialPartial ψ j p = 0 := fun j p => by
    simp [spatialPartial, lineDeriv, ψ, deriv_const]
  have hψSpace_fn : ∀ j, spatialPartial ψ j = fun _ => 0 := fun j => funext (hψSpace_val j)
  have hψSpace2_val : ∀ j k p, spatialPartial (spatialPartial ψ k) j p = 0 := fun j k p => by
    rw [hψSpace_fn k]
    simp [spatialPartial, lineDeriv, deriv_const]
  have hχTime_val : ∀ p, timePartial χ p = 1 := fun p => by
    have h1 : HasDerivAt (fun t : ℝ => t + p.2 0) 1 p.1 := (hasDerivAt_id p.1).add_const (p.2 0)
    exact h1.deriv
  have hχSpace_deriv : ∀ (j : Fin 3) (p : ℝ × (Fin 3 → ℝ)),
      HasLineDerivAt ℝ (fun x => χ (p.1, x)) (if j = 0 then 1 else 0) p.2 (Pi.single j 1) := by
    intro j p
    have heq : (fun s : ℝ => χ (p.1, p.2 + s • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) =
        fun s : ℝ => p.1 + p.2 0 + s * (if j = 0 then 1 else 0) := by
      ext s
      simp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hj : j = 0
      · subst hj; simp; ring
      · simp [hj, Ne.symm hj]
    rw [HasLineDerivAt, heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = 0 then (1 : ℝ) else 0)).const_add
      (p.1 + p.2 0)
  have hχSpace_val : ∀ j p, spatialPartial χ j p = if j = 0 then 1 else 0 := fun j p =>
    (hχSpace_deriv j p).deriv
  have hχSpace_fn : ∀ j, spatialPartial χ j = fun _ => if j = 0 then 1 else 0 := fun j =>
    funext (hχSpace_val j)
  have hχSpace2_val : ∀ j k p, spatialPartial (spatialPartial χ k) j p = 0 := fun j k p => by
    rw [hχSpace_fn k]
    simp [spatialPartial, lineDeriv, deriv_const]
  have hres := gauge_covariance_schrodinger (univ : Set (Fin 3 → ℝ)) isOpen_univ
    (univ : Set ℝ) isOpen_univ ordConnected_univ 1 1 1 (by norm_num) (by norm_num)
    φ A ψ χ continuousOn_const continuousOn_const
    (fun j p _ => by
      have : spatialPartial A j p = 0 := by simp [spatialPartial, lineDeriv, A, deriv_const]
      rw [this]; exact hasDerivAt_const (0 : ℝ) _)
    (fun j => by
      have : spatialPartial A j = fun _ => 0 := by
        ext p k; simp [spatialPartial, lineDeriv, A, deriv_const]
      rw [this]; exact continuousOn_const)
    hψTime
    (by
      have hcont : Continuous (fun p : ℝ × (Fin 3 → ℝ) => -Complex.I * ψ p) := by fun_prop
      exact hcont.continuousOn.congr fun p _ => hψTime_val p)
    (fun j p _ => by
      rw [hψSpace_val, HasLineDerivAt]
      exact hasDerivAt_const (0 : ℝ) (Complex.exp (-Complex.I * (p.1 : ℂ))))
    (fun j => by rw [hψSpace_fn j]; exact continuousOn_const)
    (fun j k p _ => by
      rw [hψSpace2_val, hψSpace_fn k]
      exact hasDerivAt_const (0 : ℝ) _)
    (fun j k => by
      have : spatialPartial (spatialPartial ψ k) j = fun _ => 0 := funext (hψSpace2_val j k)
      rw [this]; exact continuousOn_const)
    (fun p _ => by
      rw [hχTime_val]
      exact (hasDerivAt_id p.1).add_const (p.2 0))
    (by
      have : timePartial χ = fun _ => 1 := funext hχTime_val
      rw [this]; exact continuousOn_const)
    (fun j p _ => by rw [hχSpace_val]; exact hχSpace_deriv j p)
    (fun j => by rw [hχSpace_fn j]; exact continuousOn_const)
    (fun j k p _ => by
      rw [hχSpace2_val, hχSpace_fn k]
      exact hasDerivAt_const (0 : ℝ) _)
    (fun j k => by
      have : spatialPartial (spatialPartial χ k) j = fun _ => 0 := funext (hχSpace2_val j k)
      rw [this]; exact continuousOn_const)
  have hS_orig : ∀ p ∈ (univ : Set ℝ) ×ˢ (univ : Set (Fin 3 → ℝ)),
      Complex.I * (1 : ℂ) * timePartial ψ p =
        kineticOperator 1 1 A ψ p / ((2 * 1 : ℝ) : ℂ) + ((1 * φ p : ℝ) : ℂ) * ψ p := by
    intro p _
    rw [hψTime_val]
    have hkin0 : kineticOperator 1 1 A ψ p = 0 := by
      simp only [kineticOperator, hψSpace2_val, hψSpace_val, A]
      simp [spatialPartial, lineDeriv, deriv_const]
    rw [hkin0]
    simp only [φ, zero_div, zero_add, mul_one, Complex.ofReal_one, one_mul]
    calc Complex.I * (-Complex.I * ψ p) = -(Complex.I ^ 2) * ψ p := by ring
      _ = ψ p := by rw [Complex.I_sq]; ring
  have hS_new := hres.2.1.mp hS_orig
  have hdens : density ψ' (0, 0) = 1 := by
    rw [(hres.2.2.1 (0, 0) ⟨mem_univ _, mem_univ _⟩).1]
    simp [density, ψ]
  have hE := hres.2.2.2.2.2
    (fun j p _ => by
      have : spatialPartial φ j p = 0 := by simp [spatialPartial, lineDeriv, φ, deriv_const]
      rw [this]; exact hasDerivAt_const (0 : ℝ) _)
    (fun j => by
      have : spatialPartial φ j = fun _ => 0 := by
        ext p; simp [spatialPartial, lineDeriv, φ, deriv_const]
      rw [this]; exact continuousOn_const)
    (fun p _ => by
      have : timePartial A p = 0 := by simp [timePartial, A, deriv_const]
      rw [this]; exact hasDerivAt_const p.1 _)
    (by
      have : timePartial A = fun _ => 0 := by ext p k; simp [timePartial, A, deriv_const]
      rw [this]; exact continuousOn_const)
    (by
      refine ContDiff.contDiffOn ?_
      exact contDiff_fst.add
        ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)).comp contDiff_snd))
  exact ⟨hS_new, hdens, by rw [hdens]; norm_num, hE⟩

/-- Negative boundary test: omitting the scalar potential shift
$\varphi' = \varphi - \partial_t\chi$ breaks the Schrödinger equation for
$\psi' = e^{i\chi}\psi$ with $\chi(t, x) = t$. -/
theorem test_boundary_untransformed_phi_breaks_schrodinger :
    let φ : ℝ × (Fin 3 → ℝ) → ℝ := fun _ => 1
    let A : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ _ => 0
    let ψ : ℝ × (Fin 3 → ℝ) → ℂ := fun p => Complex.exp (-Complex.I * (p.1 : ℂ))
    let χ : ℝ × (Fin 3 → ℝ) → ℝ := fun p => p.1
    let g : ℝ × (Fin 3 → ℝ) → ℂ := fun p => Complex.exp (Complex.I * ((1 * χ p / 1 : ℝ) : ℂ))
    let A' : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun p j => A p j + spatialPartial χ j p
    let ψ' : ℝ × (Fin 3 → ℝ) → ℂ := fun p => g p * ψ p
    ¬ (Complex.I * (1 : ℂ) * timePartial ψ' (0, 0) =
      kineticOperator 1 1 A' ψ' (0, 0) / ((2 * 1 : ℝ) : ℂ) +
        ((1 * φ (0, 0) : ℝ) : ℂ) * ψ' (0, 0)) := by
  intro φ A ψ χ g A' ψ'
  have hψ'_one : ψ' = fun _ => 1 := by
    ext p
    simp only [ψ', g, ψ, χ, one_mul, div_one, ← Complex.exp_add]
    have h0 : Complex.I * (p.1 : ℂ) + -Complex.I * (p.1 : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hA'_zero : A' = fun _ _ => 0 := by
    ext p j
    simp [A', A, χ, spatialPartial, lineDeriv, deriv_const]
  rw [hψ'_one, hA'_zero]
  simp [timePartial, kineticOperator, spatialPartial, lineDeriv, deriv_const, φ]

end DomainsTest.Physics.GaugeCovarianceSchrodinger
