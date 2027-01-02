/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.GaussianChannelLogDet
public import MathlibExt.Probability.Geometry.IsotropicConstant

/-! # Mutual information of a linear Gaussian sensory channel -/

@[expose] public section

namespace WantedExt.Biology.LinearGaussianSensoryChannelWanted

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

open MathlibExt.Probability.IsotropicConstant (differentialEntropy)
open MathlibExt.InformationTheory
open MetaMathlibExt (multivariateGaussianPDFReal)

private theorem gaussian_logDensity {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    (fun x => Real.log (((multivariateGaussian a C).rnDeriv volume x).toReal))
      =ᵐ[multivariateGaussian a C] fun x =>
        -((n : ℝ) * Real.log (2 * Real.pi) + Real.log C.det) / 2 -
          (WithLp.ofLp (x - a) ⬝ᵥ C⁻¹ *ᵥ WithLp.ofLp (x - a)) / 2 := by
  have hmeas : Measurable (multivariateGaussianPDFReal a C) := by
    unfold multivariateGaussianPDFReal
    fun_prop
  have hd := MetaMathlibExt.multivariateGaussian_eq_withDensity a hC
  have hac : multivariateGaussian a C ≪ volume := hd ▸ withDensity_absolutelyContinuous _ _
  have hrn := Measure.rnDeriv_withDensity volume hmeas.ennreal_ofReal
  rw [← hd] at hrn
  filter_upwards [hac.ae_le hrn] with x hx
  have hdet := hC.det_pos
  have hpdf : 0 ≤ multivariateGaussianPDFReal a C x := by
    unfold multivariateGaussianPDFReal
    positivity
  rw [hx, ENNReal.toReal_ofReal hpdf]
  unfold multivariateGaussianPDFReal
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity)
    (by positivity), Real.log_inv, Real.log_inv, Real.log_pow, Real.log_sqrt (by positivity),
    Real.log_sqrt hdet.le, Real.log_exp, Fintype.card_fin]
  ring

private theorem gaussian_entropy {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    let G := multivariateGaussian a C
    let p := fun x => (G.rnDeriv volume x).toReal
    G ≪ volume ∧ Integrable (fun x => p x * Real.log (p x)) volume ∧
      differentialEntropy p =
        ((n : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + Real.log C.det) / 2 := by
  intro G p
  have hG : IsProbabilityMeasure G :=
    inferInstanceAs (IsProbabilityMeasure (multivariateGaussian a C))
  have hac : G ≪ volume := by
    rw [show G = _ from MetaMathlibExt.multivariateGaussian_eq_withDensity a hC]
    exact withDensity_absolutelyContinuous _ _
  have hlog := gaussian_logDensity a hC
  have hquad := VectorGaussianKL.integrable_quadratic_multivariateGaussian a a C C⁻¹
  have hconst : Integrable (fun _ : EuclideanSpace ℝ (Fin n) =>
      -((n : ℝ) * Real.log (2 * Real.pi) + Real.log C.det) / 2) G := integrable_const _
  refine ⟨hac, (integrable_toReal_rnDeriv_mul_iff hac).2
    ((hconst.sub (hquad.div_const 2)).congr hlog.symm), ?_⟩
  change -(∫ x, p x * Real.log (p x)) = _
  rw [show (∫ x, p x * Real.log (p x)) = ∫ x, Real.log (p x) ∂G from
    integral_toReal_rnDeriv_mul hac, integral_congr_ae hlog,
    integral_sub hconst (hquad.div_const 2), integral_const, integral_div,
    VectorGaussianKL.integral_quadratic_multivariateGaussian a a C C⁻¹
      hC.posSemidef, Matrix.nonsing_inv_mul _ hC.det_pos.ne'.isUnit,
    Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
  simp only [probReal_univ, one_smul, sub_self, WithLp.ofLp_zero, zero_dotProduct, add_zero,
    Matrix.trace_one, Fintype.card_fin]
  ring

private theorem channel_information {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m : ℕ} (K : Matrix (Fin m) (Fin d) ℝ)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef) {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) {S : Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω → EuclideanSpace ℝ (Fin m)}
    (hS : Measurable S) (hZ : Measurable Z) (hind : IndepFun S Z μ)
    (hSlaw : μ.map S = multivariateGaussian 0 C) (hZlaw : μ.map Z = multivariateGaussian 0 R) :
    InformationTheory.measureMutualInformation
        (⟨μ.map (fun ω => (S ω, toEuclideanLin K (S ω) + Z ω)), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) =
      ENNReal.ofReal (Real.log ((R + K * C * Kᵀ).det / R.det) / (2 * Real.log 2)) := by
  cases m with
  | succ m =>
    exact GaussianChannelLogDet.measureMutualInformation_linearGaussianChannel_gaussianInput
      K hC hR hS hZ hind hSlaw hZlaw
  | zero =>
    have hy : (fun ω => toEuclideanLin K (S ω) + Z ω) = fun _ => 0 :=
      funext fun _ => Subsingleton.elim _ _
    simp only [congrFun hy, det_isEmpty, div_one, Real.log_one, zero_div, ENNReal.ofReal_zero]
    have hj := (indepFun_const_right (μ := μ) S (0 : EuclideanSpace ℝ (Fin 0)))
      |>.map_prod_eq_prod_map_map hS.aemeasurable measurable_const.aemeasurable
    exact (congrArg InformationTheory.measureMutualInformation (Subtype.ext hj)).trans
      (ReferenceOutputKL.measureMutualInformation_prod_eq_zero _ _)

/-- A linear sensory filter `Y = K (S + ηin) + ηout` with mutually independent centered
Gaussian stimulus, input noise and output noise has total covariance
`SigmaY = K (SigmaS + SigmaIn) Kᵀ + SigmaOut` and conditional covariance
`R = K SigmaIn Kᵀ + SigmaOut`. Both are symmetric positive definite, and
`I(S; Y) = h(Y) - h(Y | S) = log (det SigmaY / det R) / 2` in nats.

The dimensions `d` and `m` are arbitrary natural numbers; vectors use `Fin d` and `Fin m`.
The stimulus and input-noise covariances may be singular; only `SigmaOut` is positive definite.
All random vectors are measurable on one probability space. Mutual independence is encoded
by independence of the two noises and independence of `S` from their joint pair.
Conditional laws and their covariances are asserted almost everywhere under the law of `S`.
Differential entropy uses the existing Lebesgue-density integral in nats; conditional entropy
is its integral over the stimulus law. Absolute continuity and integrability of density times
log density are conclusions. The repository's
`measureMutualInformation` is in bits; multiplication by `log 2` converts it to nats, and its
finiteness is asserted before using `toReal`.

This is the Gaussian-input linear Gaussian channel formula from
`MathlibExt.InformationTheory.GaussianChannelLogDet`, applied to the effective noise
`Z = K ηin + ηout`.

Sources: T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley,
2006, Chapter 9, https://doi.org/10.1002/047174882X;
J. J. Atick and A. N. Redlich, "Towards a theory of early visual processing",
*Neural Computation* 2(3) (1990), 308–320, https://doi.org/10.1162/neco.1990.2.3.308. -/
public theorem mutualInformation_linearGaussianSensoryChannel
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d m : ℕ) (K : Matrix (Fin m) (Fin d) ℝ)
    (SigmaS SigmaIn : Matrix (Fin d) (Fin d) ℝ) (SigmaOut : Matrix (Fin m) (Fin m) ℝ)
    (hSigmaS : SigmaS.PosSemidef) (hSigmaIn : SigmaIn.PosSemidef) (hSigmaOut : SigmaOut.PosDef)
    (S ηin : Ω → EuclideanSpace ℝ (Fin d)) (ηout : Ω → EuclideanSpace ℝ (Fin m))
    (hS : Measurable S) (hηin : Measurable ηin) (hηout : Measurable ηout)
    (hSlaw : μ.map S = multivariateGaussian 0 SigmaS)
    (hηinlaw : μ.map ηin = multivariateGaussian 0 SigmaIn)
    (hηoutlaw : μ.map ηout = multivariateGaussian 0 SigmaOut)
    (hnoise : IndepFun ηin ηout μ)
    (hind : IndepFun S (fun ω => (ηin ω, ηout ω)) μ) :
    let Z := fun ω => toEuclideanLin K (ηin ω) + ηout ω
    let Y := fun ω => toEuclideanLin K (S ω + ηin ω) + ηout ω
    let SigmaY := K * (SigmaS + SigmaIn) * Kᵀ + SigmaOut
    let R := K * SigmaIn * Kᵀ + SigmaOut
    let Q := condDistrib Y S μ
    let J : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
      ⟨μ.map (fun ω => (S ω, Y ω)), inferInstance⟩
    let I := InformationTheory.measureMutualInformation J
    let pY := fun y => ((μ.map Y).rnDeriv volume y).toReal
    let pYS := fun s y => ((Q s).rnDeriv volume y).toReal
    let hY := differentialEntropy pY
    let hYS := ∫ s, differentialEntropy (pYS s) ∂μ.map S
    (∀ ω, Y ω = toEuclideanLin K (S ω) + Z ω) ∧
    IndepFun S Z μ ∧
    μ.map Z = multivariateGaussian 0 R ∧
    μ.map Y = multivariateGaussian 0 SigmaY ∧
    (∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; μ] = SigmaY i j) ∧
    (Q =ᵐ[μ.map S] fun s => multivariateGaussian (toEuclideanLin K s) R) ∧
    (∀ᵐ s ∂μ.map S, ∀ i j,
      cov[fun y => y i, fun y => y j; Q s] = R i j) ∧
    SigmaY.PosDef ∧ R.PosDef ∧
    0 < SigmaY.det ∧ 0 < R.det ∧
    μ.map Y ≪ (volume : Measure (EuclideanSpace ℝ (Fin m))) ∧
    Integrable (fun y => pY y * Real.log (pY y)) volume ∧
    (∀ᵐ s ∂μ.map S, Q s ≪ (volume : Measure (EuclideanSpace ℝ (Fin m))) ∧
      Integrable (fun y => pYS s y * Real.log (pYS s y)) volume) ∧
    Integrable (fun s => differentialEntropy (pYS s)) (μ.map S) ∧
    hY = ((m : ℝ) * Real.log (2 * Real.pi * Real.exp 1) +
      Real.log SigmaY.det) / 2 ∧
    hYS = ((m : ℝ) * Real.log (2 * Real.pi * Real.exp 1) +
      Real.log R.det) / 2 ∧
    I ≠ ∞ ∧
    ENNReal.ofReal (Real.log 2) * I = ENNReal.ofReal (Real.log (SigmaY.det / R.det) / 2) ∧
    Real.log 2 * I.toReal = hY - hYS ∧
    hY - hYS = Real.log (SigmaY.det / R.det) / 2 := by
  intro Z Y SigmaY R Q J I pY pYS hY hYS
  have hK := (MetaMathlibExt.continuous_toEuclideanLin K).measurable
  have hZ : Measurable Z := (hK.comp hηin).add hηout
  have hYZ : Y = fun ω => toEuclideanLin K (S ω) + Z ω := by
    funext ω
    exact (congrArg (· + ηout ω) (map_add _ _ _)).trans (add_assoc _ _ _)
  have hYmeas : Measurable Y := hYZ ▸ (hK.comp hS).add hZ
  have hSZ : IndepFun S Z μ := hind.comp measurable_id ((hK.comp measurable_fst).add measurable_snd)
  have hR : R.PosDef := LinearGaussianJointLaw.posDef_output_covariance K hSigmaIn hSigmaOut
  have hCov : SigmaY = K * SigmaS * Kᵀ + R := by
    simp only [SigmaY, R, Matrix.mul_add, Matrix.add_mul, add_assoc]
  have hT : SigmaY.PosDef := hCov ▸ LinearGaussianJointLaw.posDef_output_covariance K hSigmaS hR
  have hZlaw : μ.map Z = multivariateGaussian 0 R := by
    simpa only [map_zero, add_zero] using MetaMathlibExt.map_linear_add_of_indepFun
      hηin hηout hnoise hSigmaIn hSigmaOut.posSemidef hηinlaw hηoutlaw K
  have hYlaw : μ.map Y = multivariateGaussian 0 SigmaY := by
    rw [hYZ, hCov]
    simpa only [map_zero, add_zero] using MetaMathlibExt.map_linear_add_of_indepFun
      hS hZ hSZ hSigmaS hR.posSemidef hSlaw hZlaw K
  have hQ : Q =ᵐ[μ.map S] fun s => multivariateGaussian (toEuclideanLin K s) R := by
    dsimp only [Q]
    rw [hYZ]
    filter_upwards [LinearGaussianJointLaw.condDistrib_eq_noiseKernel K hS hZ hSZ hZlaw] with s hs
    rw [hs, MetaMathlibExt.noiseKernel_apply, MetaMathlibExt.map_add_multivariateGaussian, add_zero]
  have hOutput := gaussian_entropy (0 : EuclideanSpace ℝ (Fin m)) hT
  rw [← hYlaw] at hOutput
  have hCond : (fun s => differentialEntropy (pYS s)) =ᵐ[μ.map S] fun _ =>
      ((m : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + Real.log R.det) / 2 := by
    filter_upwards [hQ] with s hs
    simpa only [pYS, hs] using (gaussian_entropy (toEuclideanLin K s) hR).2.2
  have hInt : hYS = ((m : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + Real.log R.det) / 2 := by
    rw [show hYS = _ from integral_congr_ae hCond, integral_const]
    simp
  have hDiff : hY - hYS = Real.log (SigmaY.det / R.det) / 2 := by
    rw [hInt, show hY = _ from hOutput.2.2, Real.log_div hT.det_pos.ne' hR.det_pos.ne']
    ring
  have hI : I = ENNReal.ofReal (Real.log (SigmaY.det / R.det) / (2 * Real.log 2)) := by
    dsimp only [I, J]
    rw [hYZ, channel_information K hSigmaS hR hS hZ hSZ hSlaw hZlaw, hCov, add_comm R]
  have hgain : 0 ≤ Real.log (SigmaY.det / R.det) := by
    rw [hCov, add_comm _ R]
    exact GaussianChannelLogDet.log_det_ratio_nonneg K hSigmaS hR
  have hbase : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNats : Real.log 2 * I.toReal = Real.log (SigmaY.det / R.det) / 2 := by
    rw [hI, ENNReal.toReal_ofReal (by positivity), ← div_div, mul_comm,
      div_mul_cancel₀ _ hbase.ne']
  refine ⟨congrFun hYZ, hSZ, hZlaw, hYlaw, ?_, hQ, ?_, hT, hR, hT.det_pos, hR.det_pos,
    hOutput.1, hOutput.2.1, ?_, (integrable_const _).congr hCond.symm, hOutput.2.2, hInt,
    hI ▸ ENNReal.ofReal_ne_top, ?_, hNats.trans hDiff.symm, hDiff⟩
  · intro i j
    have hc := covariance_eval_multivariateGaussian (μ := 0) hT.posSemidef i j
    rw [← hYlaw, covariance_map_fun (by fun_prop) (by fun_prop) hYmeas.aemeasurable] at hc
    exact hc
  · filter_upwards [hQ] with s hs
    exact fun i j => hs ▸ covariance_eval_multivariateGaussian hR.posSemidef i j
  · filter_upwards [hQ] with s hs
    simpa only [pYS, hs] using ((gaussian_entropy (toEuclideanLin K s) hR).imp_right And.left)
  · rw [← hNats, ENNReal.ofReal_mul hbase.le, ENNReal.ofReal_toReal (hI ▸ ENNReal.ofReal_ne_top)]

end WantedExt.Biology.LinearGaussianSensoryChannelWanted
