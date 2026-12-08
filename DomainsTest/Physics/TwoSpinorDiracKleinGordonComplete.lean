/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.TwoSpinorDiracKleinGordonComplete

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for `Domains.Physics.TwoSpinorDiracKleinGordonComplete` -/

open WantedExt.Physics

namespace DomainsTest.Physics.TwoSpinorDiracKleinGordonComplete

/-- Positive nonzero test: for `μ = 1` (`m = √2`), the rest-frame plane wave
`α_A(x) = exp(i √2 x₀)`, `β^{A'}(x) = i exp(i √2 x₀)` is a smooth nonzero solution of both
two-spinor Dirac equations, and `two_spinor_dirac_klein_gordon` yields `(□ + 2) α_A = 0`,
`(□ + 2) β^{A'} = 0`, and `(□ + (√2)²) α_A = 0`. -/
theorem test_two_spinor_dirac_klein_gordon_positive :
    let α : Fin 2 → (Fin 4 → ℝ) → ℂ :=
      fun _ x => Complex.exp (Complex.I * (Real.sqrt 2 : ℂ) * (x 0 : ℂ))
    let β : Fin 2 → (Fin 4 → ℝ) → ℂ :=
      fun A' x => Complex.I * α A' x
    (∀ A, dalambertian (α A) + (2 * (1 : ℂ) ^ 2) • (α A) = 0) ∧
    (∀ A', dalambertian (β A') + (2 * (1 : ℂ) ^ 2) • (β A') = 0) ∧
    (∀ A, dalambertian (α A) + ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 • (α A) = 0) := by
  let φ : (Fin 4 → ℝ) → ℂ := fun x => Complex.exp (Complex.I * (Real.sqrt 2 : ℂ) * (x 0 : ℂ))
  let α : Fin 2 → (Fin 4 → ℝ) → ℂ := fun _ => φ
  let β : Fin 2 → (Fin 4 → ℝ) → ℂ := fun _ x => Complex.I * φ x
  have hφ_cd : ContDiff ℝ 2 φ := by
    have h0 : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => (x 0 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))
    exact (contDiff_const.mul h0).cexp
  have hα : ∀ A, ContDiff ℝ 2 (α A) := fun _ => hφ_cd
  have hβ : ∀ A', ContDiff ℝ 2 (β A') := fun _ => contDiff_const.mul hφ_cd
  have hd0 : ∀ x : Fin 4 → ℝ, firstPartial 0 φ x = Complex.I * (Real.sqrt 2 : ℂ) * φ x := by
    intro x
    simp only [firstPartial, φ, Function.update_self]
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (Real.sqrt 2 : ℂ) * (s : ℂ))
        (Complex.I * (Real.sqrt 2 : ℂ)) (x 0) := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x 0)).const_mul
        (Complex.I * (Real.sqrt 2 : ℂ))
    have h2 := h1.cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.deriv
  have hdk : ∀ a : Fin 4, a ≠ 0 → ∀ x : Fin 4 → ℝ, firstPartial a φ x = 0 := by
    intro a ha x
    simp only [firstPartial, φ, Function.update_of_ne ha.symm]
    exact deriv_const (x a) _
  have hd_β : ∀ a : Fin 4, ∀ x : Fin 4 → ℝ,
      firstPartial a (fun z => Complex.I * φ z) x = Complex.I * firstPartial a φ x := by
    intro a x
    simp only [firstPartial]
    exact deriv_const_mul_field Complex.I
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hDirac1 : diracUp α = ((1 : ℝ) : ℂ) • β := by
    funext A' x
    simp only [diracUp, nablaUp, nablaDown, sigmaSymbol, pauliMatrix4, Fermion.metricRaw,
      Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, α, β, Fin.sum_univ_four, Fin.sum_univ_two,
      hd0, hdk 1 (by decide), hdk 2 (by decide), hdk 3 (by decide)]
    fin_cases A' <;> simp <;> field_simp [hsqrt_ne]
  have hDirac2 : diracDown β = (-((1 : ℝ) : ℂ)) • α := by
    funext A x
    simp only [diracDown, nablaDown, sigmaSymbol, pauliMatrix4, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, α, β, Fin.sum_univ_four, Fin.sum_univ_two, hd_β, hd0,
      hdk 1 (by decide), hdk 2 (by decide), hdk 3 (by decide)]
    fin_cases A <;> simp <;> field_simp [hsqrt_ne] <;> rw [Complex.I_sq] <;> ring
  have hres := two_spinor_dirac_klein_gordon 1 zero_lt_one α β hα hβ hDirac1 hDirac2
  rcases hres with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, (h3 (Real.sqrt 2) (by ring)).1⟩

/-- Genuine negative boundary test: dropping ONLY the second Dirac equation `hDirac2` (while
keeping `μ = 1 > 0`, `C²` smoothness, and `hDirac1 : diracUp α = (1 : ℂ) • β` via constant
`α = 1`, `β = 0`) refutes the Klein–Gordon equation `(□ + 2) α_0 = 0`. -/
theorem test_two_spinor_dirac_klein_gordon_negative_no_dirac2 :
    let α : Fin 2 → (Fin 4 → ℝ) → ℂ := fun _ _ => 1
    let β : Fin 2 → (Fin 4 → ℝ) → ℂ := fun _ _ => 0
    (∀ A, ContDiff ℝ 2 (α A)) ∧
    (∀ A', ContDiff ℝ 2 (β A')) ∧
    diracUp α = ((1 : ℝ) : ℂ) • β ∧
    dalambertian (α 0) + (2 * (1 : ℂ) ^ 2) • (α 0) ≠ 0 := by
  refine ⟨fun _ => contDiff_const, fun _ => contDiff_const, ?_, ?_⟩
  · funext A' x
    simp [diracUp, nablaUp, nablaDown, firstPartial]
  · intro h
    have h0 := congrFun h 0
    simp [dalambertian, secondPartial] at h0

end DomainsTest.Physics.TwoSpinorDiracKleinGordonComplete
