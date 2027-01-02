/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Integrating the drift under an invariant law

The generator integrates to zero on admissible tests. Concave truncation and Fatou's
lemma then control the negative part of an unbounded drift. For the logarithm the
quadratic variation is integrable as well, so dominated convergence gives equality.
-/

noncomputable section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ} {μ : Measure (State n m)} [IsProbabilityMeasure μ]

/- Integrate Dynkin's identity over one unit of time. Continuity in time and kernel
measurability in the starting state give joint measurability for Fubini. -/
private theorem admissible_mean (hd : Regular d) (hK : Solves d K)
    (hμ : ∀ t, (K t).Invariant μ) {φ : Fin m → (Fin n → ℝ) → ℝ} (hφ : Admissible φ) :
    Integrable (d.generator φ) μ ∧ (∫ z, d.generator φ z ∂μ) = 0 := by
  let f := fun z : State n m => φ z.2 (coords z.1)
  let g := d.generator φ
  let P := fun (s : ℝ) (z : State n m) => ∫ y, g y ∂K s.toNNReal z
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  obtain ⟨B, hb⟩ := hφ.bounded
  obtain ⟨C, hc⟩ := generator_bounded hd hφ
  have hg : Continuous g := generator_continuous hd hφ
  have hfi : Integrable f μ := .of_bound hφ.continuous.aestronglyMeasurable B (ae_of_all _ hb)
  have hgi : Integrable g μ := .of_bound hg.aestronglyMeasurable C (ae_of_all _ hc)
  have hPc (z) : Continuous fun s => P s z :=
    (continuous_integral_time hd hK hg (generator_compact hd hφ) z).comp continuous_real_toNNReal
  have hPm (s) : StronglyMeasurable (P s) := hg.stronglyMeasurable.integral_kernel
  have hP : Integrable (Function.uncurry P) (ν.prod μ) := by
    have hmeas := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hPc hPm
    refine .of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun p => ?_)
    have := hK.markov p.1.toNNReal
    simpa [Function.uncurry, P, g] using norm_integral_le_of_norm_le_const
      (μ := K p.1.toNNReal p.2) (ae_of_all _ hc)
  have htime : (∫ z, ∫ s, P s z ∂ν ∂μ) = ∫ z, g z ∂μ := by
    rw [← integral_integral_swap hP]
    have h (s) : (∫ z, P s z ∂μ) = ∫ z, g z ∂μ := integral_invariant (hμ _) hgi
    simp [h, ν, Measure.real_def]
  have hstep (z) : (∫ y, f y ∂K 1 z) = f z + ∫ s, P s z ∂ν := by
    simpa only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), NNReal.coe_one,
      ν, P, g, f] using dynkin_admissible hd hK hφ 1 z
  have e := integral_invariant (hμ 1) hfi
  simp_rw [hstep] at e
  have hi : Integrable (fun z => ∫ s, P s z ∂ν) μ := hP.integral_prod_right
  rw [integral_add hfi hi, htime] at e
  exact ⟨hgi, add_left_cancel (e.trans (add_zero _).symm)⟩

private def cut (V : (Fin n → ℝ) → ℝ) (j : ℕ) (_ : Fin m) (x : Fin n → ℝ) :=
  trunc (j + 1) (V x)

private theorem cut_admissible (hs : ∀ x, ContDiffAt ℝ 2 U (coords x))
    (hp : ∀ R : ℝ, ∃ r : ℝ, ∀ x, r ≤ ‖coords x‖ → R < U (coords x)) (j : ℕ) :
    Admissible (cut (m := m) U j) :=
  trunc_admissible (by positivity) hs hp

private theorem cut_limit (hs : ∀ x, ContDiffAt ℝ 2 U (coords x)) (z : State n m) :
    Tendsto (fun j => d.generator (cut U j) z) atTop (𝓝 (d.generator (fun _ => U) z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (U (coords z.1)))]
    with j hj
  have hv : U (coords z.1) < j + 1 := lt_trans hj (lt_add_one _)
  symm
  refine generator_congr fun k => ?_
  filter_upwards [(hs z.1).continuousAt.eventually (gt_mem_nhds hv)] with y hy
  exact trunc_of_le (by positivity) hy.le

/- A drift bounded above by C gives an integrable deficit with mean at most C.
In particular integrability is a conclusion, not assumed in the stationarity argument. -/
private theorem deficit_estimate (hd : Regular d) (hK : Solves d K)
    (hμ : ∀ t, (K t).Invariant μ) (hs : ∀ x, ContDiffAt ℝ 2 U (coords x))
    (hp : ∀ R : ℝ, ∃ r : ℝ, ∀ x, r ≤ ‖coords x‖ → R < U (coords x))
    {C : ℝ} (hC : 0 ≤ C) (hL : ∀ z, d.generator (fun _ => U) z ≤ C) :
    Integrable (fun z => C - d.generator (fun _ => U) z) μ ∧
      (∫ z, C - d.generator (fun _ => U) z ∂μ) ≤ C := by
  let F := fun j z => C - d.generator (cut U j) z
  let f := fun z => C - d.generator (fun _ => U) z
  have hF (j) := admissible_mean hd hK hμ (cut_admissible hs hp j)
  have hi (j) : Integrable (F j) μ := (integrable_const C).sub (hF j).1
  have hn (j) : 0 ≤ᵐ[μ] F j := by
    refine ae_of_all _ fun z => sub_nonneg.mpr ?_
    unfold cut
    have hR : 0 < (j : ℝ) + 1 := by positivity
    rw [generator_comp hd (hs _) (trunc_smooth _).contDiffAt]
    refine (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (deriv_deriv_trunc_nonpos hR _) (by norm_num))
      (carre_nonneg _ _ _))).trans ?_
    rw [deriv_trunc]
    exact (mul_le_mul_of_nonneg_left (hL z) (truncSlope_nonneg _)).trans
      (mul_le_of_le_one_left hC (truncSlope_le_one _))
  have hl (z) : Tendsto (fun j => F j z) atTop (𝓝 (f z)) :=
    tendsto_const_nhds.sub (cut_limit hs z)
  have hm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hi j).aestronglyMeasurable) (ae_of_all _ hl)
  have hfn : 0 ≤ᵐ[μ] f := ae_of_all _ fun z => sub_nonneg.mpr (hL z)
  have hb (j) : (∫⁻ z, ENNReal.ofReal (F j z) ∂μ) = ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (hn j)]
    unfold F
    rw [integral_sub (integrable_const _) (hF j).1, (hF j).2]
    simp
  have hfat : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ z, liminf (fun j => ENNReal.ofReal (F j z)) atTop ∂μ :=
        lintegral_congr fun z => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hl z)
          |>.liminf_eq).symm
      _ ≤ _ := (lintegral_liminf_le' (u := atTop) (fun j =>
        (hi j).aemeasurable.ennreal_ofReal)).trans (liminf_le_of_frequently_le
          (Eventually.of_forall fun j => (hb j).le).frequently)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hfn).mpr (hfat.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hfn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfat).trans_eq (ENNReal.toReal_ofReal hC)

private theorem cost_estimate (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    (hμ : ∀ t, (K t).Invariant μ) {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (hL : ∀ z, d.generator (fun _ => U) z ≤ C - γ * U (coords z.1) * control d z) :
    Integrable (fun z => U (coords z.1) * control d z) μ ∧
      (∫ z, U (coords z.1) * control d z ∂μ) ≤ C / γ := by
  let cost := fun z => U (coords z.1) * control d z
  have hc (z) : 0 ≤ cost z :=
    mul_nonneg (zero_le_one.trans (hU.one_le _)) (by unfold control; positivity)
  have h (z) : cost z ≤ (C - d.generator (fun _ => U) z) / γ := by
    rw [le_div_iff₀ hγ]
    unfold cost
    linarith only [hL z]
  have hgen (z) : d.generator (fun _ => U) z ≤ C := by
    have := mul_nonneg hγ.le (hc z)
    unfold cost at this
    linarith only [this, hL z]
  obtain ⟨hi, hb⟩ := deficit_estimate hd hK hμ hU.smooth hU.proper hC.le hgen
  have hcont : Continuous cost :=
    ((continuous_comp_coords hU.smooth).comp continuous_fst).mul (continuous_control hd)
  have hcost : Integrable cost μ := (hi.div_const γ).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hc z)]; exact h z)
  refine ⟨hcost, (integral_mono hcost (hi.div_const γ) h).trans ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right hb hγ.le

/- A single bound for the entire family of invariant laws. -/
public theorem invariant_control_bound (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ μ : Measure (State n m), IsProbabilityMeasure μ →
      (∀ t, (K t).Invariant μ) → (∫ z, U (coords z.1) * control d z ∂μ) ≤ B := by
  obtain ⟨C, γ, hC, hγ, hL⟩ := hU.drift
  exact ⟨C / γ, (div_pos hC hγ).le, fun μ _ hμ => (cost_estimate hd hK hU hμ hC hγ hL).2⟩

/- The second derivative term in the truncated generator is dominated by an integrable
multiple of the quadratic variation. Once the drift is integrable this restores equality. -/
private theorem mean_zero (hd : Regular d) (hK : Solves d K) (hμ : ∀ t, (K t).Invariant μ)
    (hs : ∀ x, ContDiffAt ℝ 2 U (coords x))
    (hp : ∀ R : ℝ, ∃ r : ℝ, ∀ x, r ≤ ‖coords x‖ → R < U (coords x))
    (hi : Integrable (d.generator (fun _ => U)) μ) {G : State n m → ℝ}
    (hG : Integrable G μ) (hg : ∀ z, carre d U z ≤ G z) :
    (∫ z, d.generator (fun _ => U) z ∂μ) = 0 := by
  obtain ⟨A, hA, hbound⟩ := exists_deriv_deriv_trunc_bound
  let L := d.generator (fun _ => U)
  let F := fun j => d.generator (cut U j)
  have hF (j) : Integrable (F j) μ ∧ (∫ z, F j z ∂μ) = 0 :=
    admissible_mean hd hK hμ (cut_admissible hs hp j)
  let b := fun z => ‖L z‖ + A * G z
  have hb : Integrable b μ := hi.norm.add (hG.const_mul _)
  have hdom (j) (z) : ‖F j z‖ ≤ b z := by
    let R := (j : ℝ) + 1
    let u := U (coords z.1)
    have hR : 0 < R := by unfold R; positivity
    have h₁ : |deriv (trunc R) u| ≤ 1 := by
      rw [deriv_trunc, abs_of_nonneg (truncSlope_nonneg _)]
      exact truncSlope_le_one _
    have h₂ : |deriv (deriv (trunc R)) u / 2| ≤ A := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (half_le_self (abs_nonneg _)).trans ((hbound R hR u).trans
        (div_le_self hA (le_add_of_nonneg_left (Nat.cast_nonneg _))))
    unfold F cut b L
    rw [generator_comp hd (hs _) (trunc_smooth _).contDiffAt, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) h₁
    · rw [abs_mul, abs_of_nonneg (carre_nonneg _ _ _)]
      exact mul_le_mul h₂ (hg z) (carre_nonneg _ _ _) hA
  have hlim := tendsto_integral_of_dominated_convergence (F := F) (f := L) b
    (fun j => (hF j).1.aestronglyMeasurable) hb (fun j => ae_of_all _ (hdom j))
    (ae_of_all _ (cut_limit hs))
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun j => (hF j).2.symm)

private theorem logarithmic_bounds (hd : Regular d) (hU : IsLyapunov d U)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hL : ∀ z, d.generator (fun _ => U) z ≤ C)
    (hN : ∀ z, carre d U z ≤ B * U (coords z.1) ^ 2 * control d z) (z : State n m) :
    d.generator (fun _ x => Real.log (U x)) z ≤ C ∧
      carre d (fun x => Real.log (U x)) z ≤ B * (U (coords z.1) * control d z) := by
  let u := U (coords z.1)
  have hu : 1 ≤ u := hU.one_le _
  have hp := one_pos.trans_le hu
  have hc : 0 ≤ control d z := by unfold control; positivity
  constructor
  · rw [generator_comp hd (hU.smooth z.1) (Real.contDiffAt_log.mpr hp.ne'),
      show deriv Real.log = fun x : ℝ => x⁻¹ from funext Real.deriv_log, deriv_inv]
    refine (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _)))
        (by norm_num)) (carre_nonneg _ _ _))).trans ?_
    exact (mul_le_mul_of_nonneg_left (hL z) (inv_nonneg.mpr hp.le)).trans
      (mul_le_of_le_one_left hC (inv_le_one_of_one_le₀ hu))
  · have hpartial (v : Fin n → ℝ) :
        fderiv ℝ (fun x => Real.log (U x)) (coords z.1) v =
          u⁻¹ * fderiv ℝ U (coords z.1) v := by
      have h := (Real.hasDerivAt_log hp.ne').comp_hasFDerivAt (coords z.1)
        ((hU.smooth z.1).differentiableAt two_ne_zero).hasFDerivAt
      change fderiv ℝ (Real.log ∘ U) _ _ = _
      rw [h.fderiv, smul_apply, smul_eq_mul]
    have he : carre d (fun x => Real.log (U x)) z = (u⁻¹) ^ 2 * carre d U z := by
      simp only [carre, hpartial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    calc
      _ ≤ (u⁻¹) ^ 2 * (B * u ^ 2 * control d z) :=
        mul_le_mul_of_nonneg_left (hN z) (sq_nonneg _)
      _ = B * control d z := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hc hu) hB

public theorem invariant_control (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    {μ : Measure (State n m)} [IsProbabilityMeasure μ] (hμ : ∀ t, (K t).Invariant μ) :
    Integrable (fun z => U (coords z.1) * control d z) μ ∧
      Integrable (d.generator fun _ x => Real.log (U x)) μ ∧
      (∫ z, d.generator (fun _ x => Real.log (U x)) z ∂μ) = 0 := by
  obtain ⟨C, γ, hC, hγ, hL⟩ := hU.drift
  obtain ⟨B, hB, hN⟩ := hU.noise
  have hcost := (cost_estimate hd hK hU hμ hC hγ hL).1
  let V := fun x => Real.log (U x)
  have hu (x) : 0 < U (coords x) := one_pos.trans_le (hU.one_le x)
  have hs (x) : ContDiffAt ℝ 2 V (coords x) := (hU.smooth x).log (hu x).ne'
  have hp (R : ℝ) : ∃ r : ℝ, ∀ x, r ≤ ‖coords x‖ → R < V (coords x) := by
    obtain ⟨r, hr⟩ := hU.proper (Real.exp R)
    exact ⟨r, fun x hx => (Real.lt_log_iff_exp_lt (hu x)).mpr (hr x hx)⟩
  have hgen (z) : d.generator (fun _ => U) z ≤ C := by
    have hc : 0 ≤ control d z := by unfold control; positivity
    exact (hL z).trans (sub_le_self _ (mul_nonneg (mul_pos hγ (hu z.1)).le hc))
  have h := logarithmic_bounds hd hU hC.le hB hgen hN
  have hdef := (deficit_estimate hd hK hμ hs hp hC.le (fun z => (h z).1)).1
  have hi : Integrable (d.generator (fun _ => V)) μ :=
    ((integrable_const C).sub hdef).congr (ae_of_all _ fun z => sub_sub_cancel C _)
  exact ⟨hcost, hi, mean_zero hd hK hμ hs hp hi (hcost.const_mul B) (fun z => (h z).2)⟩

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
