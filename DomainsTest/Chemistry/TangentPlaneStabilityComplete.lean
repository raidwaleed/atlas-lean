/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.TangentPlaneStabilityComplete
import Mathlib.Analysis.Calculus.FDeriv.Pow

namespace DomainsTest.Chemistry.TangentPlaneStabilityComplete

open Chemistry.Amounts MathlibExt.SupportingGradient WantedExt.Chemistry

/-- Positive nonzero test for `tangent_plane_stability`:
binary mixture (`Fin 2`) with convex quadratic molar Gibbs energy `g w = (w 0) ^ 2 + (w 1) ^ 2`
at strictly interior feed `n = ![1, 3]` (`z = ![1/4, 3/4]`, `g z = 5/8`). The supporting gradient
certifies stability against every finite phase split, including the concrete nonzero split into
`![0, 1]` and `![1/2, 1/2]` with equal phase fractions (`5/8 ≤ 3/4`). -/
theorem tangent_plane_stability_quadratic_positive :
    let g : (Fin 2 → ℝ) → ℝ := fun w => (w 0) ^ 2 + (w 1) ^ 2
    let n : Fin 2 → ℝ := ![1, 3]
    let z := moleFraction n
    let S : Set (Fin 2 → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
    g z = 5 / 8 ∧
      ∀ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → Fin 2 → ℝ),
        (∀ j, 0 ≤ lam j) → (∀ j, w j ∈ S) →
        (∑ j, lam j = 1) → (∑ j, lam j • w j = z) →
        g z ≤ ∑ j, lam j * g (w j) := by
  intro g n z S
  have hn : ∀ i : Fin 2, 0 < n i := by
    intro i; fin_cases i <;> norm_num [n]
  have hz0 : z 0 = 1 / 4 := by
    simp only [z, moleFraction, Fin.sum_univ_two, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hz1 : z 1 = 3 / 4 := by
    simp only [z, moleFraction, Fin.sum_univ_two, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := (1 / 2 : ℝ) • p0 + (3 / 2 : ℝ) • p1
  have hdiff : HasFDerivWithinAt g L {w : Fin 2 → ℝ | ∑ i, w i = 1} z := by
    have h0 : HasFDerivAt (fun w : Fin 2 → ℝ => (w 0) ^ 2) ((1 / 2 : ℝ) • p0) z := by
      have hsq := (p0.hasFDerivAt (x := z)).pow 2
      have hL0 : ((2 : ℕ) • p0 z ^ (2 - 1)) • p0 = (1 / 2 : ℝ) • p0 := by
        ext v
        simp only [smul_apply, ContinuousLinearMap.proj_apply, p0, hz0, nsmul_eq_mul,
          smul_eq_mul, Nat.cast_ofNat]
        ring
      rw [hL0] at hsq
      exact hsq
    have h1 : HasFDerivAt (fun w : Fin 2 → ℝ => (w 1) ^ 2) ((3 / 2 : ℝ) • p1) z := by
      have hsq := (p1.hasFDerivAt (x := z)).pow 2
      have hL1 : ((2 : ℕ) • p1 z ^ (2 - 1)) • p1 = (3 / 2 : ℝ) • p1 := by
        ext v
        simp only [smul_apply, ContinuousLinearMap.proj_apply, p1, hz1, nsmul_eq_mul,
          smul_eq_mul, Nat.cast_ofNat]
        ring
      rw [hL1] at hsq
      exact hsq
    exact (h0.add h1).hasFDerivWithinAt
  have hsupp : IsSupportingGradient g S z L := by
    intro w _hw
    simp only [g, L, p0, p1, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul, hz0, hz1]
    nlinarith [sq_nonneg (w 0 - 1 / 4), sq_nonneg (w 1 - 3 / 4)]
  refine ⟨by simp only [g, hz0, hz1]; norm_num, ?_⟩
  exact (tangent_plane_stability g n hn L hdiff).mp hsupp

/-- Genuine negative boundary test: dropping `hn : ∀ i, 0 < n i` (boundary feed `n = ![0, 1]`,
`z = ![0, 1]`) with concave `g w = -(w 0) ^ 2` and `L = 0` satisfies `hdiff` and every finite
material-balanced split has energy `g z = 0`, yet `IsSupportingGradient g S z 0` fails at
`![1, 0] ∈ S`. -/
theorem tangent_plane_stability_fails_on_boundary_feed :
    let g : (Fin 2 → ℝ) → ℝ := fun w => -(w 0) ^ 2
    let n : Fin 2 → ℝ := ![0, 1]
    let z := moleFraction n
    let S : Set (Fin 2 → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
    HasFDerivWithinAt g (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) {w : Fin 2 → ℝ | ∑ i, w i = 1} z ∧
      (∀ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → Fin 2 → ℝ),
        (∀ j, 0 ≤ lam j) → (∀ j, w j ∈ S) →
        (∑ j, lam j = 1) → (∑ j, lam j • w j = z) →
        g z ≤ ∑ j, lam j * g (w j)) ∧
      ¬ IsSupportingGradient g S z 0 := by
  intro g n z S
  have hz0 : z 0 = 0 := by
    simp only [z, moleFraction, Fin.sum_univ_two, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hdiff : HasFDerivWithinAt g (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) {w : Fin 2 → ℝ | ∑ i, w i = 1} z := by
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
    have hsq := ((p0.hasFDerivAt (x := z)).pow 2).neg
    have hzero : -(((2 : ℕ) • p0 z ^ (2 - 1)) • p0) = 0 := by
      ext v
      simp [p0, hz0]
    rw [hzero] at hsq
    exact hsq.hasFDerivWithinAt
  refine ⟨hdiff, ?_, ?_⟩
  · intro m lam w hlam hw _hsum hbal
    have hsum0 : ∑ j : Fin m, lam j * w j 0 = 0 := by
      have h := congrFun hbal 0
      simpa [Finset.sum_apply, hz0] using h
    have hzero : ∀ j : Fin m, lam j * w j 0 = 0 := by
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (hlam k) ((hw k).1 0))).mp hsum0 j (Finset.mem_univ j)
    have hterm : ∀ j : Fin m, lam j * g (w j) = 0 := by
      intro j
      calc lam j * g (w j) = -(lam j * w j 0) * w j 0 := by simp only [g]; ring
        _ = 0 := by rw [hzero j, neg_zero, zero_mul]
    rw [Finset.sum_eq_zero (fun j _ => hterm j)]
    simp only [g, hz0, sq, mul_zero, neg_zero, le_rfl]
  · intro hsupp
    have hw_mem : (![1, 0] : Fin 2 → ℝ) ∈ S := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> norm_num
      · simp [Fin.sum_univ_two]
    have h := hsupp ![1, 0] hw_mem
    simp only [g, hz0, zero_apply, Matrix.cons_val_zero] at h
    norm_num at h

end DomainsTest.Chemistry.TangentPlaneStabilityComplete
