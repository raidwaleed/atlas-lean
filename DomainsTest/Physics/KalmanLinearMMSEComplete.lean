/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.KalmanLinearMMSEComplete
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Physics.KalmanLinearMMSEComplete`

1. Positive nonzero test on a non-Gaussian 1D Rademacher state-space system (`F = 1, G = 0,
   H = 1, Q = 0, R = 1, m₀ = 0, P₀ = 1`) over `Ω = ℕ → Bool` with i.i.d. uniform bits,
   verifying `kalman_linearMMSE_optimality` yields `S 0 = !![2]` and `Pplus 0 = !![1 / 2]`,
   and verifying `affineHistorySpace` membership.
2. Genuine negative boundary test: on `Ω = Bool` with uniform probability measure, dropping
   ONLY `hxv` (`v 0 = x 0`, so `cov(x 0, v 0) = 1 ≠ 0`) makes the innovation second moment
   `!![4] ≠ !![2] = S 0`, refuting the theorem's conclusion.
-/

namespace DomainsTest.Physics.KalmanLinearMMSEComplete

open MeasureTheory ProbabilityTheory Matrix
open Cslib.MachineLearning.Sequence.KalmanFilter
open WantedExt.Physics
open scoped BigOperators Matrix.Norms.Elementwise

private def rad (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def μBool : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

private instance : IsProbabilityMeasure μBool := by
  refine ⟨?_⟩
  simp only [μBool, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_rad_bool : ∫ b, rad b ∂μBool = 0 := by
  have hint : ∀ b : Bool, Integrable rad ((2⁻¹ : ENNReal) • Measure.dirac b) := fun b =>
    (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  rw [μBool, integral_add_measure (hint true) (hint false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [rad]

private noncomputable def μInf : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => μBool)

private instance : IsProbabilityMeasure μInf := by
  unfold μInf; infer_instance

private lemma memLp_coordRad (i : ℕ) : MemLp (fun ω : ℕ → Bool => rad (ω i)) 2 μInf := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) 1 ?_
  · exact (measurable_of_finite rad).comp (measurable_pi_apply i)
  · exact Filter.Eventually.of_forall fun ω => by cases ω i <;> norm_num [rad]

private lemma integral_coordRad (i : ℕ) : ∫ ω, rad (ω i) ∂μInf = 0 := by
  have hmap : Measure.map (fun ω : ℕ → Bool => ω i) μInf = μBool :=
    Measure.infinitePi_map_eval (fun _ : ℕ => μBool) i
  have h := integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_finite rad).aestronglyMeasurable (μ := μInf)
  rw [hmap] at h
  rw [← h, integral_rad_bool]

private lemma cov_coordRad_self (i : ℕ) :
    covariance (fun ω : ℕ → Bool => rad (ω i)) (fun ω : ℕ → Bool => rad (ω i)) μInf = 1 := by
  rw [covariance_eq_sub (memLp_coordRad i) (memLp_coordRad i), integral_coordRad i]
  have hsq : ∀ ω : ℕ → Bool, rad (ω i) * rad (ω i) = 1 := fun ω => by
    cases ω i <;> norm_num [rad]
  simp [Pi.mul_apply, hsq]

private lemma cov_coordRad_ne {i j : ℕ} (hij : i ≠ j) :
    covariance (fun ω : ℕ → Bool => rad (ω i)) (fun ω : ℕ → Bool => rad (ω j)) μInf = 0 := by
  have hindep : IndepFun (fun ω : ℕ → Bool => rad (ω i))
      (fun ω : ℕ → Bool => rad (ω j)) μInf := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => μBool)
      (X := fun _ b => rad b) (fun _ => measurable_of_finite rad)
    exact h.indepFun hij
  exact hindep.covariance_eq_zero (memLp_coordRad i) (memLp_coordRad j)

/-- Positive nonzero test: non-Gaussian 1D Rademacher system (`P₀ = 1, R = 1, H = 1, Q = 0`)
satisfies `kalman_linearMMSE_optimality`, giving innovation second moment `S 0 = !![2]` and
filtered error covariance `Pplus 0 = !![1 / 2]`. -/
example :
    let F : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let G : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
    let H : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let Q : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
    let R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let m₀ : EuclideanSpace ℝ (Fin 1) := 0
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ω => WithLp.toLp 2 ![rad (ω 0)]
    let v : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun k ω => WithLp.toLp 2 ![rad (ω (k + 1))]
    let z : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun k ω => x k ω + v k ω
    let b₀ : Belief (Fin 1) := ⟨m₀, P₀⟩
    let Pminus0 := (predictedBelief F G Q (fun j => (H j)ᵀ) R b₀ 0 0).cov
    let Pplus0 := (filteredBelief F G Q (fun j => (H j)ᵀ) R b₀ 0 0).cov
    let xhat0 := fun ω => (filteredBelief F G Q (fun j => (H j)ᵀ) R b₀ 0 (fun j => z j ω)).mean
    (H 0 * Pminus0 * (H 0)ᵀ + R 0) 0 0 = 2 ∧
      Pplus0 0 0 = 1 / 2 ∧
      xhat0 ∈ affineHistorySpace (fun j : Fin 1 => z j) := by
  intro F G H Q R m₀ P₀ x v z b₀ Pminus0 Pplus0 xhat0
  let w : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun _ _ => 0
  have hmem : ∀ i, MemLp (fun ω : ℕ → Bool => (WithLp.toLp 2 ![rad (ω i)] :
      EuclideanSpace ℝ (Fin 1))) 2 μInf := by
    intro i
    refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) 1 ?_
    · exact (WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.mpr fun j => by
          fin_cases j
          exact (measurable_of_finite rad).comp (measurable_pi_apply i))
    · exact Filter.Eventually.of_forall fun ω => by
        rw [EuclideanSpace.norm_eq]
        cases ω i <;> simp [rad]
  have hmean : ∀ i, ∫ ω, (WithLp.toLp 2 ![rad (ω i)] : EuclideanSpace ℝ (Fin 1)) ∂μInf = 0 := by
    intro i
    ext c
    fin_cases c
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm
      ((hmem i).integrable one_le_two)
    simpa using hproj.symm.trans (integral_coordRad i)
  have hres := kalman_linearMMSE_optimality μInf F G H Q R m₀ P₀ x w v z
    (hmem 0) (fun _ => memLp_const 0) (fun k => hmem (k + 1))
    (fun k => Filter.Eventually.of_forall fun ω => by
      ext c; fin_cases c; simp [x, w, F, G, Matrix.toEuclideanLin])
    (fun k => Filter.Eventually.of_forall fun ω => by
      ext c; fin_cases c; simp [z, H, Matrix.toEuclideanLin])
    (hmean 0)
    (fun i j => by fin_cases i; fin_cases j; simpa [x, P₀] using cov_coordRad_self 0)
    Matrix.PosSemidef.one
    (fun _ => by simp [w])
    (fun k => hmean (k + 1))
    (fun _ i j => by fin_cases i; fin_cases j; simp [w, Q])
    (fun k i j => by fin_cases i; fin_cases j; simpa [v, R] using cov_coordRad_self (k + 1))
    (fun _ => Matrix.PosSemidef.zero)
    (fun _ => Matrix.PosDef.one)
    (fun _ i j => by fin_cases i; fin_cases j; simp [w])
    (fun k i j => by
      fin_cases i; fin_cases j
      simpa [x, v] using cov_coordRad_ne (Nat.zero_ne_add_one k))
    (fun _ _ _ i j => by fin_cases i; fin_cases j; simp [w])
    (fun k l hne i j => by
      fin_cases i; fin_cases j
      simpa [v] using cov_coordRad_ne (Nat.succ_ne_succ_iff.mpr hne))
    (fun _ _ i j => by fin_cases i; fin_cases j; simp [w]) 0
  have hS0 : (H 0 * Pminus0 * (H 0)ᵀ + R 0) 0 0 = 2 := by
    dsimp [Pminus0, predictedBelief, b₀, H, R, P₀]
    norm_num
  have hP0 : Pplus0 0 0 = 1 / 2 := by
    dsimp [Pplus0, filteredBelief, update, gain, predictedBelief, b₀, H, R, P₀]
    have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)⁻¹ =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have h2 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 =
          (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j; norm_num
      rw [h2]
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; norm_num
    simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, hinv]
    norm_num
  exact ⟨hS0, hP0, hres.2.2.2.2.2.1⟩

/-- Genuine negative boundary test: dropping `hxv` (`v 0 = x 0` on uniform `Bool`, so
`cov(x 0, v 0) = 1 ≠ 0`) makes the innovation second moment `4 ≠ 2 = S 0`, directly
refuting the conclusion `S 0 = ∫ ω, vecMulVec (innovation 0 ω).ofLp (innovation 0 ω).ofLp ∂μ`. -/
example :
    let H0 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P0 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R0 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S0 : Matrix (Fin 1) (Fin 1) ℝ := H0 * P0 * H0ᵀ + R0
    let z0 : Bool → EuclideanSpace ℝ (Fin 1) := fun b => WithLp.toLp 2 ![rad b + rad b]
    S0 ≠ ∫ b, vecMulVec (z0 b).ofLp (z0 b).ofLp ∂μBool := by
  intro H0 P0 R0 S0 z0 heq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) heq
  have hS : S0 0 0 = 2 := by dsimp [S0, H0, P0, R0]; norm_num
  have hconst : (fun b : Bool => vecMulVec (z0 b).ofLp (z0 b).ofLp) =
      fun _ => (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    funext b; ext i j; fin_cases i; fin_cases j
    cases b <;> simp [z0, rad, vecMulVec_apply] <;> norm_num
  rw [hS, hconst, integral_const] at h00
  have huniv : μBool.real Set.univ = 1 := by rw [measureReal_def, measure_univ]; norm_num
  rw [huniv, one_smul] at h00
  norm_num at h00

end DomainsTest.Physics.KalmanLinearMMSEComplete
