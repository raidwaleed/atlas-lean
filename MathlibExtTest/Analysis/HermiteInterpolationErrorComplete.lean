/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.HermiteInterpolationErrorComplete
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `MathlibExt.Analysis.HermiteInterpolationErrorComplete`

Positive nonzero test for `f(t) = t ^ 4` on `[0, 1]` with nodes `y = ![0, 1]` (`n = 1`),
verifying the cubic Hermite interpolant `p = 2 * X ^ 3 - X ^ 2`, nonzero evaluations
`p(3/4) = 9/32` and `f(3/4) - p(3/4) = 9/256`, `Lagrange.evalBasisDeriv`, uniqueness, and the
exact error formula; plus a genuine negative boundary test dropping only `Function.Injective y`
with repeated nodes `y = ![0, 0]`, where all other hypotheses hold yet uniqueness and the error
formula both fail.
-/

open scoped Polynomial ContDiff
open Set Polynomial

namespace MathlibExtTest.Analysis.HermiteInterpolationErrorComplete

private lemma derivWithin_pow4_Icc (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t : ℝ => t ^ 4) (Icc (0 : ℝ) 1) x = 4 * x ^ 3 := by
  have hd : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx)

private lemma iteratedDeriv_four_pow4 (ξ : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => t ^ 4) ξ = 24 := by
  have h1 : deriv (fun t : ℝ => t ^ 4) = fun t : ℝ => 4 * t ^ 3 := by
    funext t; simp
  have h2 : deriv (fun t : ℝ => 4 * t ^ 3) = fun t : ℝ => 12 * t ^ 2 := by
    funext t
    have := ((hasDerivAt_pow 3 t).const_mul (4 : ℝ)).deriv
    convert this using 1; ring
  have h3 : deriv (fun t : ℝ => 12 * t ^ 2) = fun t : ℝ => 24 * t := by
    funext t
    have := ((hasDerivAt_pow 2 t).const_mul (12 : ℝ)).deriv
    convert this using 1; ring
  have h4 : deriv (fun t : ℝ => 24 * t) = fun _ : ℝ => (24 : ℝ) := by
    funext t; simp
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, h1, h2, h3, h4]

/-- Positive nonzero test: `f(t) = t ^ 4` on `[0, 1]` with `y = ![0, 1]` (`n = 1`) has unique
cubic Hermite interpolant `p = 2 * X ^ 3 - X ^ 2`, nonzero value `p(3 / 4) = 9 / 32`, nonzero
error `f(3 / 4) - p(3 / 4) = 9 / 256`, and `Lagrange.evalBasisDeriv ![0, 1] 1 1 = 1`. -/
example :
    let y : Fin 2 → ℝ := ![0, 1]
    let f : ℝ → ℝ := fun t => t ^ 4
    let q : ℝ[X] := 2 * X ^ 3 - X ^ 2
    Lagrange.evalBasisDeriv y 1 1 = 1 ∧
    MathlibExt.Analysis.Numerical.evalHermiteInterpolant y f ![0, 4] (3 / 4) = 9 / 32 ∧
    ∃ ξ ∈ Ioo (0 : ℝ) 1,
      f (3 / 4) - q.eval (3 / 4) = 9 / 256 ∧
      f (3 / 4) - q.eval (3 / 4) =
        (iteratedDeriv 4 f ξ / ((4 : ℕ).factorial : ℝ)) * ∏ i : Fin 2, (3 / 4 - y i) ^ 2 := by
  intro y f q
  have hy : Function.Injective y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [y]
  have hyn : ∀ i : Fin 2, y i ∈ Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [y]
  have hf : ContDiffOn ℝ (2 * 1 + 2 : ℕ) f (Icc (0 : ℝ) 1) :=
    (contDiff_id.pow 4).contDiffOn
  have hres := MathlibExt.Analysis.Numerical.exists_hermite_interpolation_error_eq
    (n := 1) (a := 0) (b := 1) (by norm_num) hf y hy hyn
  rcases hres with ⟨p, _hp_deg, _hp_val, _hp_deriv, hp_eval, hp_uniq, hp_err⟩
  have hq_deg : q.natDegree ≤ 2 * 1 + 1 := by
    have h1 : (2 * X ^ 3 : ℝ[X]).natDegree ≤ 3 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp
    have h2 : (X ^ 2 : ℝ[X]).natDegree ≤ 3 := by simp
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  have hq_val : ∀ i : Fin 2, q.eval (y i) = f (y i) := by
    intro i
    fin_cases i
    · simp [q, y, f]
    · simp [q, y, f]; norm_num
  have hq_deriv : ∀ i : Fin 2, q.derivative.eval (y i) = derivWithin f (Icc 0 1) (y i) := by
    intro i
    rw [derivWithin_pow4_Icc (y i) (hyn i)]
    fin_cases i
    · simp [q, y]
    · simp [q, y]; norm_num
  have hqp : q = p := hp_uniq q hq_deg hq_val hq_deriv
  have hfp_eq : (fun i : Fin 2 => derivWithin f (Icc 0 1) (y i)) = ![0, 4] := by
    funext i
    rw [derivWithin_pow4_Icc (y i) (hyn i)]
    fin_cases i <;> simp [y]
  have hbd : Lagrange.evalBasisDeriv y 1 1 = 1 := by
    unfold Lagrange.evalBasisDeriv Lagrange.basis
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Finset.prod_singleton, Lagrange.basisDivisor]
    simp [y]
  have heval_34 : MathlibExt.Analysis.Numerical.evalHermiteInterpolant y f ![0, 4] (3 / 4) =
      9 / 32 := by
    rw [← hfp_eq, ← hp_eval (3 / 4), ← hqp]
    simp [q]
    norm_num
  obtain ⟨ξ, hξ, herr⟩ := hp_err q hq_deg hq_val hq_deriv (3 / 4) (by constructor <;> norm_num)
  refine ⟨hbd, heval_34, ξ, hξ, ?_, herr⟩
  simp [f, q]
  norm_num

/-- Genuine negative boundary test: dropping ONLY `Function.Injective y` by taking repeated nodes
`y = ![0, 0]` in `[0, 1]` with `f(t) = t ^ 4` (`C^4` on `[0, 1]`, `0 < 1`, all nodes in `[0, 1]`):
both `q₁ = 0` and `q₂ = X ^ 2` satisfy `natDegree ≤ 3` and match `f` and `derivWithin f` at every
node `y i`, so uniqueness fails (`q₁ ≠ q₂`), and at `x = 1 ∈ [0, 1]` the Hermite error formula
fails for `q₂ = X ^ 2` at every `ξ ∈ (0, 1)`. -/
example :
    let y : Fin 2 → ℝ := ![0, 0]
    let f : ℝ → ℝ := fun t => t ^ 4
    let q₁ : ℝ[X] := 0
    let q₂ : ℝ[X] := X ^ 2
    q₁.natDegree ≤ 3 ∧ q₂.natDegree ≤ 3 ∧
    (∀ i : Fin 2, q₁.eval (y i) = f (y i) ∧ q₂.eval (y i) = f (y i)) ∧
    (∀ i : Fin 2, q₁.derivative.eval (y i) = derivWithin f (Icc 0 1) (y i) ∧
      q₂.derivative.eval (y i) = derivWithin f (Icc 0 1) (y i)) ∧
    q₁ ≠ q₂ ∧
    ¬ ∃ ξ ∈ Ioo (0 : ℝ) 1,
      f 1 - q₂.eval 1 =
        (iteratedDeriv 4 f ξ / ((4 : ℕ).factorial : ℝ)) * ∏ i : Fin 2, (1 - y i) ^ 2 := by
  intro y f q₁ q₂
  have hyn : ∀ i : Fin 2, y i ∈ Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [y]
  refine ⟨by simp [q₁], by simp [q₂], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [q₁, q₂, y, f]
  · intro i
    rw [derivWithin_pow4_Icc (y i) (hyn i)]
    fin_cases i <;> simp [q₁, q₂, y]
  · intro h
    have h1 := congrArg (Polynomial.eval (1 : ℝ)) h
    simp [q₁, q₂] at h1
  · rintro ⟨ξ, _hξ, herr⟩
    rw [iteratedDeriv_four_pow4 ξ] at herr
    simp [f, q₂, y, Fin.prod_univ_two, Nat.factorial] at herr

end MathlibExtTest.Analysis.HermiteInterpolationErrorComplete
