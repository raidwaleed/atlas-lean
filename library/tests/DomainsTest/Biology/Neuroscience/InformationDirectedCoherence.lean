/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.InformationDirectedCoherence
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! **Two-channel directed measures.** For a real VAR(1) with lag coefficient $a_{21}=1/2$
  and innovation correlation $1/2$, the forward squared moduli are $3/(20+8\cos\omega)$ and
  reverse PDC is zero. A second example distinguishes orthogonal linear prediction of
  $X^2-1$ from its conditional expectation given a standard normal $X$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures*
(Theorems 1–2; not read; unverified)][takahashi2010frequency]. The examples are derived here. -/

open Domains.Biology.Neuroscience.InformationDirectedCoherence

open Complex Matrix

namespace DomainsTest.Biology.Neuroscience.InformationDirectedCoherence

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def cov : M := !![1, 1 / 2; 1 / 2, 1]
private noncomputable def ar (z : ℂ) : M := !![1, 0; -z / 2, 1]
private noncomputable def transfer (z : ℂ) : M := !![1, 0; z / 2, 1]

open scoped ComplexOrder in
example : cov.PosDef := by
  have hM : cov = (1 / 2 : ℝ) • (1 + Matrix.vecMulVec (fun _ : Fin 2 => (1 : ℂ))
      (star (fun _ : Fin 2 => (1 : ℂ))) : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cov, Matrix.vecMulVec_apply, Matrix.smul_apply,
      Matrix.one_apply, Complex.real_smul, Pi.star_apply]
  rw [hM]
  exact (Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℂ)))).smul
      (by norm_num : 0 < (1 / 2 : ℝ))

example (z : ℂ) : ar z = 1 - z • (!![0, 0; 1 / 2, 0] : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ar, div_eq_mul_inv]

private lemma cov_inv : cov⁻¹ = !![4 / 3, -2 / 3; -2 / 3, 4 / 3] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cov, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem unit_check (z : ℂ) (hz : normSq z = 1) :
    ar z * transfer z = 1 ∧
      informationPDC (ar z) cov 0 1 = 0 ∧
    normSq (informationPDC (ar z) cov 1 0) = 3 / (4 * (5 + 2 * z.re)) ∧
    normSq (informationDTF (transfer z) cov 1 0) = 3 / (4 * (5 + 2 * z.re)) := by
  have hsq : z.re * z.re + z.im * z.im = 1 := hz
  have hpos : 0 < 5 + 2 * z.re := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re + 1)]
  have hprec : (((ar z)ᴴ * cov⁻¹ * ar z) 0 0).re = (5 + 2 * z.re) / 3 := by
    rw [cov_inv]
    norm_num [ar, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      div_eq_mul_inv]
    linarith
  have hspec : ((transfer z * cov * (transfer z)ᴴ) 1 1).re = (5 + 2 * z.re) / 4 := by
    norm_num [transfer, cov, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      div_eq_mul_inv]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ar, transfer, Matrix.mul_apply, Fin.sum_univ_two, neg_div]
  · delta informationPDC
    simp [ar]
  · delta informationPDC
    rw [hprec, map_div₀, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by positivity)]
    norm_num [cov, ar, map_div₀, hz]
    field_simp
  · delta informationDTF
    rw [hspec, cov_inv, map_div₀, Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt (by positivity), map_mul, Complex.normSq_ofReal, ← sq]
    norm_num [transfer, map_div₀, hz]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]

/-- **Frequency response of the triangular two-channel model.** With lag coefficient
$a_{21}=1/2$ and innovation correlation $1/2$, reverse PDC vanishes and both forward squared
moduli are $3/(20+8\cos\omega)$ at every frequency.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Theorems 1–2; not read;
unverified)][takahashi2010frequency]. The calculation is derived here. -/
public theorem triangular_frequency_response (ω : ℝ) :
    informationPDC !![1, 0; -exp (-ω * I) / 2, 1] !![1, 1 / 2; 1 / 2, 1] 0 1 = 0 ∧
    normSq (informationPDC !![1, 0; -exp (-ω * I) / 2, 1] !![1, 1 / 2; 1 / 2, 1] 1 0) =
      3 / (4 * (5 + 2 * Real.cos ω)) ∧
    normSq (informationDTF !![1, 0; exp (-ω * I) / 2, 1] !![1, 1 / 2; 1 / 2, 1] 1 0) =
      3 / (4 * (5 + 2 * Real.cos ω)) := by
  have hu : normSq (exp (-(ω : ℂ) * I)) = 1 := by
    simp [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.mul_re]
  simpa [ar, transfer, cov, Complex.exp_re, Complex.mul_re, Complex.mul_im] using
    (unit_check _ hu).2

open ProbabilityTheory MeasureTheory

example : Var[(fun x : ℝ => x ^ 2 - 1); gaussianReal 0 1] = 2 ∧
    (gaussianReal 0 1).map (fun x : ℝ => x ^ 2 - 1) ≠ gaussianReal 0 2 ∧
    (fun x : ℝ => (x ^ 2 - 1) - (gaussianReal 0 1)[(fun y : ℝ => y ^ 2 - 1) |
      MeasurableSpace.comap (id : ℝ → ℝ) inferInstance] x) = 0 ∧
    informationPDC 1 (Matrix.diagonal ![1, 2]) 1 1 = 1 ∧
    informationDTF 1 (Matrix.diagonal ![1, 2]) 1 1 = 1 := by
  obtain ⟨-, -, -, hvar, hnot, -, hres, -, -, hπ, hγ⟩ :=
    quadraticInnovation_counterexample (gaussianReal 0 1) (fun x => x ^ 2 - 1) rfl rfl
  exact ⟨hvar, hnot, hres, hπ, hγ⟩

end DomainsTest.Biology.Neuroscience.InformationDirectedCoherence
