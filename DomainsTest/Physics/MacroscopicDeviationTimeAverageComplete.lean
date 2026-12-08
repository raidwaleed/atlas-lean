/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.MacroscopicDeviationTimeAverageComplete
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Physics.MacroscopicDeviationTimeAverageComplete` -/

open Filter Topology Matrix
open WantedExt.Physics

namespace DomainsTest.Physics.MacroscopicDeviationTimeAverageComplete

private lemma projPlus_idem :
    (!![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]) * (!![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]) =
      !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma projPlus_herm :
    (!![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private lemma projPlus_rank :
    (!![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]).rank = 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
  change P.rank = 1
  have hle : P.rank ≤ 1 := by
    have hrange : LinearMap.range P.mulVecLin ≤ Submodule.span ℂ {(![1, 1] : Fin 2 → ℂ)} := by
      rintro y ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨(1 / 2 : ℂ) * (x 0 + x 1), ?_⟩
      ext i
      fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    have h1 := Submodule.finrank_mono hrange
    have h2 : Module.finrank ℂ (Submodule.span ℂ {(![1, 1] : Fin 2 → ℂ)}) ≤ 1 :=
      finrank_span_le_card _
    exact le_trans h1 h2
  have hpos : 0 < P.rank := by
    rw [Matrix.rank, Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨P *ᵥ ![1, 1], ⟨![1, 1], rfl⟩⟩, ?_⟩
    intro h0
    have hval := congrArg (fun v : Fin 2 → ℂ => v 0) (congrArg Subtype.val h0)
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hval
  omega

/-- Positive nonzero test: for `D = 2`, `H = diag(0, 1)` (no resonances), the rank-1 orthogonal
projection `P = |+⟩⟨+| = [[1/2, 1/2], [1/2, 1/2]]`, and initial state `ψ₀ = |+⟩`, the time average
of `w(t) = ‖P ψ(t)‖²` tends to `1 / 2`, the time-averaged squared deviation `(w(t) - 1/2)²` tends
to `1 / 8`, and `1 / 8 ≤ F`. -/
example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), 1]
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
    let ψ₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]
    let ψ : ℝ → EuclideanSpace ℂ (Fin 2) := fun t =>
      WithLp.toLp 2 (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ ψ₀.ofLp)
    let w : ℝ → ℝ := fun t => ‖WithLp.toLp 2 (P *ᵥ (ψ t).ofLp)‖ ^ 2
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t) atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (w t - (1 : ℕ) / (2 : ℕ)) ^ 2)
        atTop (𝓝 (1 / 8 : ℝ)) := by
  intro H P ψ₀ ψ w
  let φ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let E : Fin 2 → ℝ := ![0, 1]
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  have hφ : ∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp := by
    intro α
    ext i
    fin_cases α <;> fin_cases i <;>
      simp [H, φ, E, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
  have hRes : ∀ α β α' β' : Fin 2, E α - E β = E α' - E β' →
      (α = α' ∧ β = β') ∨ (α = β ∧ α' = β') := by
    intro α β α' β' h
    fin_cases α <;> fin_cases β <;> fin_cases α' <;> fin_cases β' <;>
      simp [E] at h ⊢ <;> norm_num at h
  have hψ₀ : Quantum.FiniteState.IsNormalized ψ₀ := by
    change ‖ψ₀‖ = 1
    rw [EuclideanSpace.norm_eq]
    simp only [ψ₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hmain := timeAverage_macroscopicDeviation_of_noResonances (by norm_num : 0 < 2)
    H hH φ E hφ hRes P projPlus_idem projPlus_herm projPlus_rank ψ₀ hψ₀
  have hc_sq : ∀ α : Fin 2, ‖inner ℂ (φ α) ψ₀‖ ^ 2 = 1 / 2 := by
    intro α
    fin_cases α <;>
      simp [φ, ψ₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        EuclideanSpace.basisFun_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hPm : ∀ α β : Fin 2,
      inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp)) = (1 / 2 : ℂ) := by
    intro α β
    fin_cases α <;> fin_cases β <;>
      simp [φ, P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
  have hL1 : (∑ α : Fin 2, ‖inner ℂ (φ α) ψ₀‖ ^ 2 *
      (inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ α).ofLp))).re) = 1 / 2 := by
    simp [hc_sq, hPm]
  have hL2 : (∑ α : Fin 2, ‖inner ℂ (φ α) ψ₀‖ ^ 2 *
      ((inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ α).ofLp))).re - (1 : ℕ) / (2 : ℕ))) ^ 2 +
      ∑ α : Fin 2, ∑ β ∈ Finset.univ.filter (fun β => β ≠ α),
        ‖inner ℂ (φ α) ψ₀‖ ^ 2 * ‖inner ℂ (φ β) ψ₀‖ ^ 2 *
          ‖inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))‖ ^ 2 = 1 / 8 := by
    have hfilt0 : Finset.univ.filter (fun β : Fin 2 => β ≠ 0) = {1} := by decide
    have hfilt1 : Finset.univ.filter (fun β : Fin 2 => β ≠ 1) = {0} := by decide
    simp only [Fin.sum_univ_two, hfilt0, hfilt1, Finset.sum_singleton, hc_sq, hPm]
    norm_num
  refine ⟨?_, ?_⟩
  · simpa only [hL1] using hmain.1
  · simpa only [hL2] using hmain.2.1

/-- Negative boundary test: dropping ONLY `hRes` by taking the degenerate Hamiltonian `H = 0`
(`E = ![0, 0]`) with `P = |+⟩⟨+|` and `ψ₀ = |+⟩` leaves `w(t) = 1` constant for all `t`, so its
time average tends to `1`, whereas the no-resonance formula gives `1 / 2 ≠ 1`. -/
example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := 0
    let φ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℂ
    let E : Fin 2 → ℝ := ![0, 0]
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
    let ψ₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]
    let ψ : ℝ → EuclideanSpace ℂ (Fin 2) := fun t =>
      WithLp.toLp 2 (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ ψ₀.ofLp)
    let c : Fin 2 → ℂ := fun α => inner ℂ (φ α) ψ₀
    let Pm : Fin 2 → Fin 2 → ℂ := fun α β => inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))
    let w : ℝ → ℝ := fun t => ‖WithLp.toLp 2 (P *ᵥ (ψ t).ofLp)‖ ^ 2
    H.IsHermitian ∧ (∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp) ∧
      P * P = P ∧ P.IsHermitian ∧ P.rank = 1 ∧ Quantum.FiniteState.IsNormalized ψ₀ ∧
      ¬ Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t) atTop
          (𝓝 (∑ α, ‖c α‖ ^ 2 * (Pm α α).re)) := by
  intro H φ E P ψ₀ ψ c Pm w
  have hH : H.IsHermitian := by simp [H, Matrix.IsHermitian]
  have hφ : ∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp := fun α => by
    fin_cases α <;> simp [H, E]
  have hψ₀ : Quantum.FiniteState.IsNormalized ψ₀ := by
    change ‖ψ₀‖ = 1
    rw [EuclideanSpace.norm_eq]
    simp only [ψ₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hw1 : ∀ t : ℝ, w t = 1 := by
    intro t
    have hψt : ψ t = ψ₀ := by
      simp [ψ, H, NormedSpace.exp_zero]
    have hPψ : WithLp.toLp 2 (P *ᵥ ψ₀.ofLp) = ψ₀ := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [P, ψ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    change ‖WithLp.toLp 2 (P *ᵥ (ψ t).ofLp)‖ ^ 2 = 1
    rw [hψt, hPψ]
    have hnorm : ‖ψ₀‖ = 1 := hψ₀
    rw [hnorm, one_pow]
  have htend1 : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t) atTop (𝓝 1) := by
    have hev : (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simp only [hw1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (ne_of_gt hT)
    exact tendsto_const_nhds.congr' hev.symm
  have hL : (∑ α : Fin 2, ‖c α‖ ^ 2 * (Pm α α).re) = 1 / 2 := by
    have hc_sq : ∀ α : Fin 2, ‖c α‖ ^ 2 = 1 / 2 := fun α => by
      fin_cases α <;>
        simp [c, φ, ψ₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          EuclideanSpace.basisFun_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hPm : ∀ α : Fin 2, Pm α α = (1 / 2 : ℂ) := fun α => by
      fin_cases α <;>
        simp [Pm, φ, P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
    simp [hc_sq, hPm]
  refine ⟨hH, hφ, projPlus_idem, projPlus_herm, projPlus_rank, hψ₀, ?_⟩
  intro htendL
  rw [hL] at htendL
  have hEq : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique htend1 htendL
  norm_num at hEq

end DomainsTest.Physics.MacroscopicDeviationTimeAverageComplete
