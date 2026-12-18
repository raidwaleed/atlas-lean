/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.ScoreDiffusion
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Exponential Wasserstein-2 contraction of the Ornstein–Uhlenbeck semigroup

Proves `ouMarginal_wasserstein_two_contraction` in `Cslib.MachineLearning.ScoreDiffusion` via:
1. Synchronous coupling for the $e^{-t}$ $W_2$-contraction;
2. Characteristic-function limit as $t \to \infty$ for uniqueness of the invariant law $\gamma^d$;
3. Independent Gaussian coupling for the explicit second-moment bound
   $W_2(p, \gamma^d) \le \sqrt{\int \|x\|^2 \, dp(x) + d}$.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.ScoreDiffusion

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
open scoped ENNReal Topology

private lemma integrable_sqNorm_stdGaussian (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  have hnorm : (fun x : E => ‖x‖ ^ 2) = fun x : E => ∑ i : Fin d, (x i) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  refine integrable_finsetSum _ fun i _ => ?_
  change Integrable (fun x : E => ((EuclideanSpace.proj i) x) ^ 2) γ
  exact (IsGaussian.memLp_dual γ (EuclideanSpace.proj i) 2 (by simp)).integrable_sq

private lemma integral_sqNorm_stdGaussian (d : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) = d := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  have hnorm : ∀ x : E, ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  have hint_coord (i : Fin d) : Integrable (fun x : E => (x i) ^ 2) γ := by
    change Integrable (fun x : E => ((EuclideanSpace.proj i) x) ^ 2) γ
    exact (IsGaussian.memLp_dual γ (EuclideanSpace.proj i) 2 (by simp)).integrable_sq
  rw [integral_finsetSum _ fun i _ => hint_coord i]
  have hcoord (i : Fin d) : (∫ x : E, (x i) ^ 2 ∂γ) = 1 := by
    let L : StrongDual ℝ E := EuclideanSpace.proj i
    have hvar := variance_dual_stdGaussian (E := E) L
    have hmean : γ[L] = 0 := integral_strongDual_stdGaussian L
    have hL1 : ‖L‖ = 1 := by
      have hle : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x => by
        rw [one_mul]
        exact PiLp.norm_apply_le x i
      have hge : 1 ≤ ‖L‖ := by
        let e : E := EuclideanSpace.single i 1
        have he2 : ‖e‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [e]
        have he1 : ‖e‖ = 1 := by nlinarith [norm_nonneg e]
        have h1 : ‖L e‖ ≤ ‖L‖ * ‖e‖ := L.le_opNorm e
        have hLe : L e = 1 := by
          change (EuclideanSpace.single i (1 : ℝ)) i = 1
          simp
        rw [hLe, he1, mul_one, norm_one] at h1
        exact h1
      exact le_antisymm hle hge
    have hvar_eq : Var[L; γ] = ∫ x : E, (L x) ^ 2 ∂γ := by
      rw [variance_eq_sub (hX := IsGaussian.memLp_dual γ L 2 (by simp))]
      simp [hmean]
    change (∫ x : E, (L x) ^ 2 ∂γ) = 1
    rw [← hvar_eq, hvar, hL1, one_pow]
  simp [hcoord]

private lemma ouMarginal_contraction_of_coupling {d : ℕ}
    (p q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {t : ℝ}
    (π : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hπ : IsCoupling p q π) :
    wasserstein 2 ⟨ouMarginal (p : Measure (EuclideanSpace ℝ (Fin d))) t, inferInstance⟩
        ⟨ouMarginal (q : Measure (EuclideanSpace ℝ (Fin d))) t, inferInstance⟩ ≤
      ENNReal.ofReal (Real.exp (-t)) *
        (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          edist z.1 z.2 ^ (2 : ℝ)
          ∂(π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := Real.exp (-t)
  let b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  let γ : ProbabilityMeasure E := ⟨stdGaussian E, inferInstance⟩
  let Φ : (E × E) × E → E × E := fun w =>
    (a • w.1.1 + b • w.2, a • w.1.2 + b • w.2)
  have hΦ : Measurable Φ := by fun_prop
  let πt : ProbabilityMeasure (E × E) :=
    ⟨((π.prod γ : ProbabilityMeasure _) : Measure _).map Φ, inferInstance⟩
  have hπt : IsCoupling ⟨ouMarginal (p : Measure E) t, inferInstance⟩
      ⟨ouMarginal (q : Measure E) t, inferInstance⟩ πt := by
    obtain ⟨h1, h2⟩ := hπ
    refine ⟨?_, ?_⟩
    · have hf : (fun w : (E × E) × E => a • w.1.1 + b • w.2) =
          (fun z : E × E => a • z.1 + b • z.2) ∘ Prod.map Prod.fst id := rfl
      symm
      change (((π.prod γ : ProbabilityMeasure _) : Measure _).map Φ).map Prod.fst = _
      rw [ProbabilityMeasure.toMeasure_prod, Measure.map_map measurable_fst hΦ]
      change ((π : Measure (E × E)).prod (stdGaussian E)).map
          (fun w : (E × E) × E => a • w.1.1 + b • w.2) =
        ((p : Measure E).prod (stdGaussian E)).map (fun z : E × E => a • z.1 + b • z.2)
      rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ measurable_fst measurable_id, h1, Measure.map_id]
    · have hf : (fun w : (E × E) × E => a • w.1.2 + b • w.2) =
          (fun z : E × E => a • z.1 + b • z.2) ∘ Prod.map Prod.snd id := rfl
      symm
      change (((π.prod γ : ProbabilityMeasure _) : Measure _).map Φ).map Prod.snd = _
      rw [ProbabilityMeasure.toMeasure_prod, Measure.map_map measurable_snd hΦ]
      change ((π : Measure (E × E)).prod (stdGaussian E)).map
          (fun w : (E × E) × E => a • w.1.2 + b • w.2) =
        ((q : Measure E).prod (stdGaussian E)).map (fun z : E × E => a • z.1 + b • z.2)
      rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ measurable_snd measurable_id, h2, Measure.map_id]
  have hW := wasserstein_le_of_isCoupling (p := 2) (by norm_num) hπt
  have ha_pos : 0 ≤ a := Real.exp_nonneg _
  have hint_eq : (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(πt : Measure (E × E))) =
      ENNReal.ofReal a ^ (2 : ℝ) * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (E × E)) := by
    change ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
        ∂(((π.prod γ : ProbabilityMeasure _) : Measure _).map Φ) = _
    rw [ProbabilityMeasure.toMeasure_prod,
      lintegral_map (f := fun z : E × E => edist z.1 z.2 ^ (2 : ℝ)) (by fun_prop) hΦ]
    have hpt : ∀ w : (E × E) × E,
        edist (Φ w).1 (Φ w).2 ^ (2 : ℝ) =
          ENNReal.ofReal a ^ (2 : ℝ) * edist w.1.1 w.1.2 ^ (2 : ℝ) := by
      intro w
      have hed : edist (Φ w).1 (Φ w).2 = ENNReal.ofReal a * edist w.1.1 w.1.2 := by
        simp only [Φ, eDist_eq_eNorm_sub]
        have hsub : (a • w.1.1 + b • w.2) - (a • w.1.2 + b • w.2) = a • (w.1.1 - w.1.2) := by
          module
        rw [hsub, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ha_pos]
      rw [hed, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    simp_rw [hpt]
    rw [lintegral_const_mul _ (by fun_prop)]
    have hfst : ((π : Measure (E × E)).prod (γ : Measure E)).map Prod.fst =
        (π : Measure (E × E)) := by simp
    have hmap : ∫⁻ w : (E × E) × E, edist w.1.1 w.1.2 ^ (2 : ℝ)
          ∂((π : Measure (E × E)).prod (γ : Measure E)) =
        ∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (E × E)) := by
      nth_rw 2 [← hfst]
      rw [lintegral_map (f := fun z : E × E => edist z.1 z.2 ^ (2 : ℝ))
        (by fun_prop) measurable_fst]
    rw [hmap]
  rw [hint_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul] at hW
  simpa [a] using hW

private lemma ouMarginal_contraction {d : ℕ}
    (p q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {t : ℝ} :
    wasserstein 2 ⟨ouMarginal (p : Measure (EuclideanSpace ℝ (Fin d))) t, inferInstance⟩
        ⟨ouMarginal (q : Measure (EuclideanSpace ℝ (Fin d))) t, inferInstance⟩ ≤
      ENNReal.ofReal (Real.exp (-t)) * wasserstein 2 p q := by
  rw [wasserstein_eq_iInf (by norm_num)]
  simp_rw [iInf_subtype']
  have : Nonempty {π // IsCoupling p q π} := ⟨⟨p.prod q, isCoupling_prod p q⟩⟩
  rw [ENNReal.mul_iInf (by simp)]
  refine le_iInf fun π => ?_
  exact ouMarginal_contraction_of_coupling p q π.1 π.2

private lemma unique_invariant_ouMarginal {d : ℕ}
    (p : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    (∀ t : ℝ, 0 ≤ t →
      (⟨ouMarginal (p : Measure (EuclideanSpace ℝ (Fin d))) t, inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) = p) ↔
      p = ⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩ := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : ProbabilityMeasure E := ⟨stdGaussian E, inferInstance⟩
  constructor
  · intro hfix
    apply Subtype.ext
    refine Measure.ext_of_charFun (μ := (p : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := stdGaussian (EuclideanSpace ℝ (Fin d))) (funext fun u => ?_)
    have hcf (t : ℝ) (ht : 0 ≤ t) :
        charFun (p : Measure E) u =
          charFun (p : Measure E) (Real.exp (-t) • u) *
            charFun (stdGaussian E) (Real.sqrt (1 - Real.exp (-2 * t)) • u) := by
      have hp : ouMarginal (p : Measure E) t = (p : Measure E) :=
        congrArg (fun μ : ProbabilityMeasure E => (μ : Measure E)) (hfix t ht)
      have hconv : ouMarginal (p : Measure E) t =
          (p : Measure E).map (Real.exp (-t) • ·) ∗
            (stdGaussian E).map (Real.sqrt (1 - Real.exp (-2 * t)) • ·) := by
        rw [ouMarginal, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      nth_rw 1 [← hp]
      rw [hconv, charFun_conv, charFun_map_smul, charFun_map_smul]
    have hlim1 : Tendsto (fun t : ℝ => charFun (p : Measure E) (Real.exp (-t) • u))
        atTop (𝓝 1) := by
      have h0 : charFun (p : Measure E) 0 = 1 := by
        have hu : (p : Measure E) Set.univ = 1 := p.prop.measure_univ
        rw [charFun_apply]
        simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          integral_const, measureReal_def, hu, ENNReal.toReal_one, one_smul]
      rw [← h0]
      refine (continuous_charFun (μ := (p : Measure E))).continuousAt.tendsto.comp ?_
      have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using hexp.smul_const u
    have hlim2 : Tendsto
        (fun t : ℝ => charFun (stdGaussian E) (Real.sqrt (1 - Real.exp (-2 * t)) • u))
        atTop (𝓝 (charFun (stdGaussian E) u)) := by
      refine (continuous_charFun (μ := stdGaussian E)).continuousAt.tendsto.comp ?_
      have h2t : Tendsto (fun t : ℝ => 1 - Real.exp (-2 * t)) atTop (𝓝 1) := by
        have hneg : Tendsto (fun t : ℝ => (-2 : ℝ) * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by norm_num)
        simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg)
      have hsq : Tendsto (fun t : ℝ => Real.sqrt (1 - Real.exp (-2 * t))) atTop (𝓝 1) := by
        simpa using h2t.sqrt
      simpa using hsq.smul_const u
    have hlim : Tendsto (fun t : ℝ => charFun (p : Measure E) (Real.exp (-t) • u) *
        charFun (stdGaussian E) (Real.sqrt (1 - Real.exp (-2 * t)) • u))
        atTop (𝓝 (1 * charFun (stdGaussian E) u)) := hlim1.mul hlim2
    rw [one_mul] at hlim
    have hconst : Tendsto (fun _ : ℝ => charFun (p : Measure E) u)
        atTop (𝓝 (charFun (stdGaussian E) u)) := by
      refine Tendsto.congr' ?_ hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hcf t ht).symm
    exact tendsto_const_nhds_iff.mp hconst
  · rintro rfl t ht
    exact Subtype.ext (ouMarginal_stdGaussian ht)

private lemma wasserstein_stdGaussian_le_sqrt (d : ℕ)
    (p : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hp : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2)
      (p : Measure (EuclideanSpace ℝ (Fin d)))) :
    wasserstein 2 p ⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩ ≤
      ENNReal.ofReal (Real.sqrt ((∫ x : EuclideanSpace ℝ (Fin d),
        ‖x‖ ^ 2 ∂(p : Measure (EuclideanSpace ℝ (Fin d)))) + d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : ProbabilityMeasure E := ⟨stdGaussian E, inferInstance⟩
  have hW := wasserstein_le_of_isCoupling (p := 2) (by norm_num) (isCoupling_prod p γ)
  have hint_γ : Integrable (fun y : E => ‖y‖ ^ 2) (γ : Measure E) :=
    integrable_sqNorm_stdGaussian d
  have hint_id_p : Integrable (id : E → E) (p : Measure E) := by
    have hnorm : Integrable (fun x : E => ‖x‖) (p : Measure E) := by
      refine (hp.add (integrable_const (1 : ℝ))).mono' (by fun_prop) ?_
      filter_upwards with x
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
    exact (integrable_norm_iff (by fun_prop)).1 hnorm
  have hint_id_γ : Integrable (id : E → E) (γ : Measure E) := by
    have hnorm : Integrable (fun y : E => ‖y‖) (γ : Measure E) := by
      refine (hint_γ.add (integrable_const (1 : ℝ))).mono' (by fun_prop) ?_
      filter_upwards with y
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
      nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
    exact (integrable_norm_iff (by fun_prop)).1 hnorm
  have hint_prod : Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2)
      ((p.prod γ : ProbabilityMeasure (E × E)) : Measure (E × E)) := by
    have hp1 : Integrable (fun z : E × E => ‖z.1‖ ^ 2) ((p : Measure E).prod (γ : Measure E)) := by
      have hfst : ((p : Measure E).prod (γ : Measure E)).map Prod.fst = (p : Measure E) := by
        simp
      rw [← hfst] at hp
      exact hp.comp_measurable measurable_fst
    have hγ2 : Integrable (fun z : E × E => ‖z.2‖ ^ 2) ((p : Measure E).prod (γ : Measure E)) := by
      have hsnd : ((p : Measure E).prod (γ : Measure E)).map Prod.snd = (γ : Measure E) := by
        simp
      rw [← hsnd] at hint_γ
      exact hint_γ.comp_measurable measurable_snd
    rw [ProbabilityMeasure.toMeasure_prod]
    refine ((hp1.add hγ2).const_mul 2).mono' (by fun_prop) ?_
    filter_upwards with z
    have h1 : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
    have h2 : ‖z.1 - z.2‖ ^ 2 ≤ (‖z.1‖ + ‖z.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    dsimp only [Pi.mul_apply, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
  have hint_inner : Integrable (fun z : E × E => @inner ℝ E _ z.1 z.2)
      ((p : Measure E).prod (γ : Measure E)) := by
    have hp1 : Integrable (fun z : E × E => ‖z.1‖ * ‖z.2‖) ((p : Measure E).prod (γ : Measure E)) :=
      hint_id_p.norm.mul_prod hint_id_γ.norm
    refine hp1.mono' (by fun_prop) ?_
    filter_upwards with z
    exact abs_real_inner_le_norm z.1 z.2
  have hval : (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂((p : Measure E).prod (γ : Measure E))) =
      (∫ x : E, ‖x‖ ^ 2 ∂(p : Measure E)) + d := by
    have hexp : ∀ z : E × E, ‖z.1 - z.2‖ ^ 2 =
        ‖z.1‖ ^ 2 - 2 * @inner ℝ E _ z.1 z.2 + ‖z.2‖ ^ 2 := fun z =>
      norm_sub_sq_real z.1 z.2
    simp_rw [hexp]
    have h1 : Integrable (fun z : E × E => ‖z.1‖ ^ 2) ((p : Measure E).prod (γ : Measure E)) := by
      have hfst : ((p : Measure E).prod (γ : Measure E)).map Prod.fst = (p : Measure E) := by
        simp
      rw [← hfst] at hp
      exact hp.comp_measurable measurable_fst
    have h2 : Integrable (fun z : E × E => 2 * @inner ℝ E _ z.1 z.2)
        ((p : Measure E).prod (γ : Measure E)) := hint_inner.const_mul 2
    have h3 : Integrable (fun z : E × E => ‖z.2‖ ^ 2) ((p : Measure E).prod (γ : Measure E)) := by
      have hsnd : ((p : Measure E).prod (γ : Measure E)).map Prod.snd = (γ : Measure E) := by
        simp
      rw [← hsnd] at hint_γ
      exact hint_γ.comp_measurable measurable_snd
    rw [integral_add (f := fun z : E × E => ‖z.1‖ ^ 2 - 2 * @inner ℝ E _ z.1 z.2)
        (g := fun z : E × E => ‖z.2‖ ^ 2) (h1.sub h2) h3,
      integral_sub (f := fun z : E × E => ‖z.1‖ ^ 2)
        (g := fun z : E × E => 2 * @inner ℝ E _ z.1 z.2) h1 h2]
    have hi1 : (∫ z : E × E, ‖z.1‖ ^ 2 ∂((p : Measure E).prod (γ : Measure E))) =
        ∫ x : E, ‖x‖ ^ 2 ∂(p : Measure E) := by
      rw [integral_prod _ h1]
      simp [measureReal_def]
    have hi3 : (∫ z : E × E, ‖z.2‖ ^ 2 ∂((p : Measure E).prod (γ : Measure E))) = d := by
      rw [integral_prod_symm _ h3]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact integral_sqNorm_stdGaussian d
    have hi2 : (∫ z : E × E, 2 * @inner ℝ E _ z.1 z.2
        ∂((p : Measure E).prod (γ : Measure E))) = 0 := by
      rw [integral_const_mul, integral_prod _ hint_inner]
      have hinner0 : ∀ x : E, (∫ y : E, @inner ℝ E _ x y ∂(γ : Measure E)) = 0 := by
        intro x
        let L : StrongDual ℝ E := innerSL ℝ x
        have hL : (γ : Measure E)[L] = 0 := integral_strongDual_stdGaussian L
        simpa [L, innerSL_apply_apply] using hL
      simp [hinner0]
    rw [hi1, hi2, hi3, sub_zero]
  have hlin : (∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ)
        ∂((p.prod γ : ProbabilityMeasure (E × E)) : Measure (E × E))) =
      ENNReal.ofReal ((∫ x : E, ‖x‖ ^ 2 ∂(p : Measure E)) + d) := by
    have hed : ∀ z : E × E, edist z.1 z.2 ^ (2 : ℝ) = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by
      intro z
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _) 2]
      norm_cast
    simp_rw [hed]
    rw [ProbabilityMeasure.toMeasure_prod,
      ← ofReal_integral_eq_lintegral_ofReal
        (by simpa [ProbabilityMeasure.toMeasure_prod] using hint_prod)
        (ae_of_all _ fun z => sq_nonneg _), hval]
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow] at hW
  exact hW

/-- **Exponential Wasserstein-2 contraction of the Ornstein–Uhlenbeck semigroup.** On Euclidean
$\mathbb R^d$ with $d\ge 1$, the forward Ornstein–Uhlenbeck marginal `ouMarginal` contracts
$W_2$ between two probability laws with finite second moments to at most $e^{-t}$ times its
initial value for each $t\ge 0$. A probability law is fixed by all these marginals exactly when
it is the standard Gaussian $\gamma^d$. For a law $p$ with finite second moment, the distance to
equilibrium is bounded by $e^{-t}W_2(p,\gamma^d)$, which in turn is at most
$e^{-t}\sqrt{\int \|x\|_2^2\,dp(x)+d}$.

`Integrable` expresses the finite second moments of the two input laws. Scalar factors in the
inequalities are embedded into the extended nonnegative reals via `ENNReal.ofReal`. The
hypothesis `_hd` records the positive dimension in the statement; the formulas are also
well-typed in dimension zero. Gaussian stationarity is already `ouMarginal_stdGaussian`.

Source: A. Eberle, *Reflection couplings and contraction rates for diffusions*,
[Probability Theory and Related Fields 166 (2016)](https://doi.org/10.1007/s00440-015-0673-1),
§1, for synchronous Wasserstein contraction with strictly convex potential. S. Chen et al.,
[*Sampling is as easy as learning the score*](https://par.nsf.gov/servlets/purl/10502932),
ICLR 2023, §2.1, Eq. (1), record the OU normalization, Gaussian stationarity and exponential
$W_2$ mixing, citing Bakry, Gentil and Ledoux (2014). These passages do not prove the explicit
second-moment bound, which is the independent Gaussian coupling estimate, or the uniqueness
clause as stated here for all probability laws. -/
public theorem ouMarginal_wasserstein_two_contraction (d : ℕ) (_hd : 1 ≤ d) :
    let E := EuclideanSpace ℝ (Fin d)
    let γ : ProbabilityMeasure E := ⟨stdGaussian E, inferInstance⟩
    let marginal (p : ProbabilityMeasure E) (t : ℝ) : ProbabilityMeasure E :=
      ⟨ouMarginal (p : Measure E) t, inferInstance⟩
    let sqNorm := fun x : E => ‖x‖ ^ 2
    (∀ (p q : ProbabilityMeasure E) (t : ℝ), 0 ≤ t →
      Integrable sqNorm (p : Measure E) → Integrable sqNorm (q : Measure E) →
      wasserstein 2 (marginal p t) (marginal q t) ≤
        ENNReal.ofReal (Real.exp (-t)) * wasserstein 2 p q) ∧
    (∀ p : ProbabilityMeasure E, (∀ t : ℝ, 0 ≤ t → marginal p t = p) ↔ p = γ) ∧
    (∀ (p : ProbabilityMeasure E) (t : ℝ), 0 ≤ t → Integrable sqNorm (p : Measure E) →
      wasserstein 2 (marginal p t) γ ≤
        ENNReal.ofReal (Real.exp (-t)) * wasserstein 2 p γ ∧
      ENNReal.ofReal (Real.exp (-t)) * wasserstein 2 p γ ≤
        ENNReal.ofReal (Real.exp (-t) * Real.sqrt ((∫ x, sqNorm x ∂(p : Measure E)) + d))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q t _ _ _
    exact ouMarginal_contraction p q
  · exact unique_invariant_ouMarginal
  · intro p t ht hp
    have h1 : wasserstein 2
        ⟨ouMarginal (p : Measure (EuclideanSpace ℝ (Fin d))) t, inferInstance⟩
        ⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩ ≤
        ENNReal.ofReal (Real.exp (-t)) *
          wasserstein 2 p ⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩ := by
      have hstat : (⟨ouMarginal ((⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure _) t, inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
          ⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩ :=
        Subtype.ext (ouMarginal_stdGaussian ht)
      have hcon := ouMarginal_contraction (t := t) p
        ⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩
      have heq : wasserstein 2
          ⟨ouMarginal (p : Measure (EuclideanSpace ℝ (Fin d))) t, inferInstance⟩
          ⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩ =
          wasserstein 2 ⟨ouMarginal (p : Measure (EuclideanSpace ℝ (Fin d))) t, inferInstance⟩
          ⟨ouMarginal (↑(⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩ :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) t, inferInstance⟩ :=
        congrArg _ hstat.symm
      rw [heq]
      exact hcon
    have h2 : ENNReal.ofReal (Real.exp (-t)) *
          wasserstein 2 p ⟨stdGaussian (EuclideanSpace ℝ (Fin d)), inferInstance⟩ ≤
        ENNReal.ofReal (Real.exp (-t) *
          Real.sqrt ((∫ x : EuclideanSpace ℝ (Fin d),
            ‖x‖ ^ 2 ∂(p : Measure (EuclideanSpace ℝ (Fin d)))) + d)) := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (wasserstein_stdGaussian_le_sqrt d p hp) (by simp)
    exact ⟨h1, h2⟩

end Cslib.MachineLearning.ScoreDiffusion
