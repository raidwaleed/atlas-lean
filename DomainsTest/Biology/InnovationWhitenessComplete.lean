/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.InnovationWhitenessComplete
import MathlibExt.Probability.Distributions.GaussianConditioning
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open Cslib.MachineLearning.Sequence.KalmanFilter
open WantedExt.Biology.InnovationWhitenessWanted
open scoped MatrixOrder

namespace DomainsTest.Biology.InnovationWhitenessComplete

private noncomputable abbrev stdNoise1D : Measure (ℕ → EuclideanSpace ℝ (Fin 1)) :=
  Measure.infinitePi (fun _ : ℕ => multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Nonzero positive test: 1D constant-parameter Kalman filter with `θ 0 = 2`, `H = 1`, `R = 1`,
`P₀ = 1`, and two-step window `[0, 1]` (`N = 2`). Applying `innovationWhiteness` gives independent
`N(0, 1)` normalized innovations, `Q ~ χ²(2)`, and upper-tail rejection probability `α = 1 / 20`
at the 5% critical value. -/
theorem innovationWhiteness_oneDim_twoStep_test :
    let θ₀ : EuclideanSpace ℝ (Fin 1) := toLp 2 ![2]
    let μ : Measure (EuclideanSpace ℝ (Fin 1) × (ℕ → EuclideanSpace ℝ (Fin 1))) :=
      (multivariateGaussian θ₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)).prod stdNoise1D
    let H : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let θ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ => θ₀
    let σ : ℕ → Fin 1 := fun _ => 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let v : ℕ → (EuclideanSpace ℝ (Fin 1) × (ℕ → EuclideanSpace ℝ (Fin 1))) →
        EuclideanSpace ℝ (Fin 1) := fun t ω => ω.2 t
    let estimate : (EuclideanSpace ℝ (Fin 1) × (ℕ → EuclideanSpace ℝ (Fin 1))) →
        EuclideanSpace ℝ (Fin 1) := Prod.fst
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y := fun t ω => toEuclideanLin (H t) (θ (σ t)) + v t ω
    let b := fun k ω => predictedBelief
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 0)
      (fun j => (H (0 + j))ᵀ) (fun _ => R) ⟨estimate ω, P₀⟩ k
      (fun i => y (0 + i) ω)
    let e := fun k ω => y (0 + k) ω - toEuclideanLin (H (0 + k)) (b k ω).mean
    let S := fun k ω => H (0 + k) * (b k ω).cov * (H (0 + k))ᵀ + R
    let ε := fun (i : Fin 2) ω => toEuclideanLin ((CFC.sqrt (S i ω))⁻¹) (e i ω)
    let Q := fun ω => ∑ i : Fin 2, ‖ε i ω‖ ^ 2
    iIndepFun ε μ ∧
      (∀ i, HasLaw (ε i) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) μ) ∧
      HasLaw Q (chiSquareMeasure 2) μ ∧
      μ {ω | chiSquareCriticalValue 2 (1 / 20) < Q ω} = ENNReal.ofReal (1 / 20) := by
  intro θ₀ μ H θ σ R v estimate P₀ y b e S ε Q
  have hfst : HasLaw estimate (multivariateGaussian θ₀ 1) μ := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    simp [μ, estimate]
  have hsnd_map : μ.map Prod.snd = stdNoise1D := by
    simp [μ]
  have hv_meas : ∀ t, Measurable (v t) := fun t => (measurable_pi_apply t).comp measurable_snd
  have hnoise : ∀ t, HasLaw (v t) (multivariateGaussian 0 1) μ := by
    intro t
    refine ⟨(hv_meas t).aemeasurable, ?_⟩
    change μ.map (Function.eval t ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, hsnd_map]
    exact (measurePreserving_eval_infinitePi _ t).map_eq
  have hindNoise : iIndepFun v μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hv_meas]
    have hfun : (fun ω t => v t ω) = Prod.snd := rfl
    rw [hfun, hsnd_map]
    dsimp only [stdNoise1D]
    congr 1
    funext t
    exact (hnoise t).map_eq.symm
  have hindRestart : IndepFun estimate (fun ω (k : ℕ) => v (0 + k) ω) μ := by
    have hEq : (fun ω (k : ℕ) => v (0 + k) ω) = Prod.snd := by
      funext ω k
      simp [v]
    rw [hEq]
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hpair : (fun ω : EuclideanSpace ℝ (Fin 1) × (ℕ → EuclideanSpace ℝ (Fin 1)) =>
        (estimate ω, ω.2)) = id := rfl
    rw [hpair, Measure.map_id, hfst.map_eq, hsnd_map]
  have hmain := innovationWhiteness μ (m := 1) (n := 1) (K := 1) Nat.one_pos 0 1 (Nat.zero_le 1)
    H θ σ (fun _ _ => rfl) R Matrix.PosDef.one v hv_meas hnoise hindNoise estimate
    measurable_fst P₀ Matrix.PosDef.one.posSemidef hfst hindRestart
  refine ⟨hmain.1, hmain.2.1, ?_, ?_⟩
  · exact hmain.2.2.1
  · have hα : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    exact hmain.2.2.2 (1 / 20) hα

/-- Genuine negative boundary test: dropping ONLY `hstatic` (so the sub-network switches from
`θ 0 = 0` at `t = 0` to `θ 1 = 10` at `t = 1`), while keeping every other hypothesis of
`innovationWhiteness` valid (`P₀ = 0`, `R = 1`, `H = 1`, deterministic restart `estimate ≡ 0`
with law `N(θ (σ 0), 0) = δ₀`, and i.i.d. `N(0, 1)` noise `v`), causes the second normalized
innovation `ε 1` to have mean `10 ≠ 0`, so `ε 1` does NOT have law `N(0, 1)`. -/
theorem innovationWhiteness_fails_without_static :
    let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 1)) := stdNoise1D
    let H : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let θ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![toLp 2 ![0], toLp 2 ![10]]
    let σ : ℕ → Fin 2 := fun t => if t = 0 then 0 else 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let v : ℕ → (ℕ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) := fun t ω => ω t
    let estimate : (ℕ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) := fun _ => 0
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let y := fun t ω => toEuclideanLin (H t) (θ (σ t)) + v t ω
    let b := fun k ω => predictedBelief
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 0)
      (fun j => (H (0 + j))ᵀ) (fun _ => R) ⟨estimate ω, P₀⟩ k
      (fun i => y (0 + i) ω)
    let e := fun k ω => y (0 + k) ω - toEuclideanLin (H (0 + k)) (b k ω).mean
    let S := fun k ω => H (0 + k) * (b k ω).cov * (H (0 + k))ᵀ + R
    let ε := fun (i : Fin 2) ω => toEuclideanLin ((CFC.sqrt (S i ω))⁻¹) (e i ω)
    (∀ t, HasLaw (v t) (multivariateGaussian 0 R) μ) ∧
      iIndepFun v μ ∧
      HasLaw estimate (multivariateGaussian (θ (σ 0)) P₀) μ ∧
      IndepFun estimate (fun ω (k : ℕ) => v (0 + k) ω) μ ∧
      ¬ HasLaw (ε 1) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) μ := by
  intro μ H θ σ R v estimate P₀ y b e S ε
  have hv_meas : ∀ t, Measurable (v t) := fun t => measurable_pi_apply t
  have hnoise : ∀ t, HasLaw (v t) (multivariateGaussian 0 R) μ := by
    intro t
    refine ⟨(hv_meas t).aemeasurable, ?_⟩
    exact (measurePreserving_eval_infinitePi _ t).map_eq
  have hindNoise : iIndepFun v μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hv_meas]
    have hfun : (fun ω t => v t ω) = id := rfl
    rw [hfun, Measure.map_id]
    dsimp only [μ, stdNoise1D]
    congr 1
    funext t
    exact (hnoise t).map_eq.symm
  have hθ0 : θ (σ 0) = 0 := by
    ext i
    fin_cases i
    simp [θ, σ]
  have hrestart : HasLaw estimate (multivariateGaussian (θ (σ 0)) P₀) μ := by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [hθ0, Measure.map_const, measure_univ, one_smul]
    symm
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_multivariateGaussian Matrix.PosSemidef.zero, charFun_dirac]
    simp
  have hindRestart : IndepFun estimate (fun ω (k : ℕ) => v (0 + k) ω) μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ s <;> simp [estimate, h0]
  have hε1 : ε 1 = fun ω => toLp 2 ![10] + v 1 ω := by
    funext ω
    have hb1 : b 1 ω = ⟨0, 0⟩ := by
      simp [b, predictedBelief, predict, update, gain, estimate, P₀]
    have hS1 : S 1 ω = 1 := by
      simp [S, hb1, R]
    have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := CFC.sqrt_one
    have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by simp
    have he1 : e 1 ω = toLp 2 ![10] + v 1 ω := by
      simp only [e, y, hb1, H, σ, θ, map_zero, sub_zero]
      ext i
      fin_cases i
      simp [Matrix.toEuclideanLin]
    simp only [ε, Fin.val_one, hS1, hsqrt1, hinv1, he1]
    ext i
    fin_cases i
    simp [Matrix.toEuclideanLin]
  have hε1_law : HasLaw (ε 1) (multivariateGaussian (toLp 2 ![10]) 1) μ := by
    rw [hε1]
    have hadd_m : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => toLp 2 ![10] + x) :=
      measurable_const.add measurable_id
    refine ⟨(hadd_m.comp (hv_meas 1)).aemeasurable, ?_⟩
    change μ.map ((fun x => toLp 2 ![10] + x) ∘ v 1) = _
    rw [← Measure.map_map hadd_m (hv_meas 1), (hnoise 1).map_eq, map_add_multivariateGaussian,
      add_zero]
  refine ⟨hnoise, hindNoise, hrestart, hindRestart, ?_⟩
  intro hbad
  have heq : multivariateGaussian (toLp 2 ![10]) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    hε1_law.map_eq.symm.trans hbad.map_eq
  have hmean : (toLp 2 ![10] : EuclideanSpace ℝ (Fin 1)) = 0 := by
    calc (toLp 2 ![10] : EuclideanSpace ℝ (Fin 1))
        = ∫ x, x ∂(multivariateGaussian (toLp 2 ![10]) (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
          integral_id_multivariateGaussian.symm
      _ = ∫ x, x ∂(multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rw [heq]
      _ = 0 := integral_id_multivariateGaussian
  have h10 : (10 : ℝ) = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hmean
  norm_num at h10

end DomainsTest.Biology.InnovationWhitenessComplete
