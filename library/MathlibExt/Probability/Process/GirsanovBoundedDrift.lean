/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ItoIntegral
import MathlibExt.Probability.ItoDensity
import MathlibExt.Probability.ItoIntegralProperties
import MathlibExt.Probability.MartingaleLpConvergence
import MathlibExt.Probability.SDE.TimeIntegrals

/-!
# Girsanov's theorem for bounded progressive drift

Let `B` be a Brownian motion for a filtration `F`, let `θ` be a progressively measurable process
with `|θ| ≤ C`, and let `Q` be the measure with density `exp (∫₀ᵀ θ dB - ½ ∫₀ᵀ θ² ds)`. Under `Q`
the process `W t = B t - ∫₀ᵗ θ ds` is a Brownian motion for `F` on `[0, T]`
(`IsBrownianReal.girsanov_of_abs_le`). The theorem also contains two computations for Wright–Fisher
diffusions, about the quotient of the drift by the diffusion coefficient `√(x (1 - x))`. For genic
selection the quotient is bounded on `[0, 1]`. Along a progressively measurable process with values
in `[0, 1]` it is progressively measurable as well, so that the theorem applies. With mutation the
quotient is unbounded on `(0, 1)` as soon as one of the two rates is positive.

## The proof

The proof uses neither Itô's formula nor Lévy's characterisation of Brownian motion. For a real
number `u` consider the process `M t = exp (∫₀ᵗ θ dB - ½ ∫₀ᵗ θ² ds + u² t / 2 + iu W t)`.

* Between two consecutive partition times an elementary integrand has a constant value `ξ`, known
  at the start. Over such an interval `M` is multiplied by `exp ((ξ + iu) D - (ξ + iu)² v / 2)`,
  where the increment `D` of `B` is a centred Gaussian variable of variance `v`, independent of the
  past. This factor has conditional expectation `1`, so `M` has the martingale property
  (`integral_mul_expProc_elementary`). If the integrand is bounded by `K`, the second moment of
  `|M t|` is at most `exp ((K² + u²) t)` (`lintegral_eNorm_expProc_sq_le`).
* A bounded progressive `θ` is a limit of elementary integrands with a common bound. Along a
  sequence that converges fast enough, the corresponding `M t` converge almost surely for each `t`.
  The bound on the second moments lets the expectations pass to the limit, so `M` has the
  martingale property for `θ` as well (`integral_mul_expProc`). For `u = 0` the process `M` is the
  density process (`martingale_density`), and its expectation is `1`.
* In terms of `Q` this says that `E_Q[exp (iu (W t - W s)); A] = exp (-u² (t - s) / 2) Q(A)` for
  `s ≤ t ≤ T` and every event `A` known at time `s` (`setIntegral_cexp_increment`). A finite measure
  is determined by its characteristic function, so `W t - W s` has law `N(0, t - s)` under `Q` and
  is independent of the past.

## Implementation notes

`itoIntegral P F B θ t` is a version of the Itô integral, chosen for each time `t` separately.
Another version changes the density on a null set only, so `Q` does not depend on the choice. The
filtration need not be complete or right-continuous.
-/

public section

open Complex Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B θ : ℝ≥0 → Ω → ℝ}

/-! ### One Gaussian step -/

section Gaussian

private theorem norm_cexp_step (x u d v : ℝ) :
    ‖cexp ((x + u * I) * d - (x + u * I) ^ 2 * v / 2)‖ =
      Real.exp (x * d - (x ^ 2 - u ^ 2) * v / 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.sub_re, Complex.mul_re, Complex.mul_im]

private theorem integrable_cexp_step (x u : ℝ) (v : ℝ≥0) :
    Integrable (fun d : ℝ ↦ cexp ((x + u * I) * d - (x + u * I) ^ 2 * v / 2))
      (gaussianReal 0 v) := by
  refine ((integrable_exp_mul_gaussianReal x).mul_const
    (Real.exp (-((x ^ 2 - u ^ 2) * v / 2)))).mono' (by fun_prop) (.of_forall fun d ↦ ?_)
  rw [norm_cexp_step, ← Real.exp_add, sub_eq_add_neg]

private theorem integral_cexp_step (x u : ℝ) (v : ℝ≥0) :
    ∫ d : ℝ, cexp ((x + u * I) * d - (x + u * I) ^ 2 * v / 2) ∂gaussianReal 0 v = 1 := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := v) (x + u * I)
  simp only [complexMGF, id_eq] at h
  simp_rw [Complex.exp_sub, div_eq_mul_inv]
  rw [integral_mul_const, h, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

private theorem integral_norm_cexp_step (x u : ℝ) (v : ℝ≥0) :
    ∫ d : ℝ, ‖cexp ((x + u * I) * d - (x + u * I) ^ 2 * v / 2)‖ ∂gaussianReal 0 v =
      Real.exp (u ^ 2 * v / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) x
  simp only [mgf] at h
  simp_rw [norm_cexp_step, sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, h, ← Real.exp_add]
  congr 1
  ring

-- If `D` is a centred Gaussian variable of variance `v`, independent of `(Y, ξ)`, the factor
-- `exp ((ξ + iu) D - (ξ + iu)² v / 2)` does not change the expectation of `Y`.
private theorem integral_mul_cexp_step [IsProbabilityMeasure P] {D ξ : Ω → ℝ} {Y : Ω → ℂ}
    {v : ℝ≥0} (hD : HasLaw D (gaussianReal 0 v) P) (hξ : Measurable ξ) (hYm : Measurable Y)
    (hY : Integrable Y P) (hind : IndepFun (fun ω ↦ (Y ω, ξ ω)) D P) (u : ℝ) :
    Integrable (fun ω ↦ Y ω * cexp ((ξ ω + u * I) * D ω - (ξ ω + u * I) ^ 2 * v / 2)) P ∧
      ∫ ω, Y ω * cexp ((ξ ω + u * I) * D ω - (ξ ω + u * I) ^ 2 * v / 2) ∂P = ∫ ω, Y ω ∂P := by
  have hp : Measurable fun ω ↦ (Y ω, ξ ω) := hYm.prodMk hξ
  have hpD : AEMeasurable (fun ω ↦ ((Y ω, ξ ω), D ω)) P := hp.aemeasurable.prodMk hD.aemeasurable
  set ν := P.map fun ω ↦ (Y ω, ξ ω)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have hmap : P.map (fun ω ↦ ((Y ω, ξ ω), D ω)) = ν.prod (gaussianReal 0 v) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hD.aemeasurable).1 hind, hD.map_eq]
  let g : (ℂ × ℝ) × ℝ → ℂ := fun q ↦
    q.1.1 * cexp ((q.1.2 + u * I) * q.2 - (q.1.2 + u * I) ^ 2 * v / 2)
  have hg : Measurable g := by fun_prop
  have hint : Integrable g (ν.prod (gaussianReal 0 v)) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).2
      ⟨.of_forall fun q ↦ (integrable_cexp_step q.2 u v).const_mul q.1, ?_⟩
    simp only [g, norm_mul, integral_const_mul, integral_norm_cexp_step]
    exact (((integrable_map_measure (g := Prod.fst) (by fun_prop) hp.aemeasurable).2
      hY).norm).mul_const _
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hpD).1 (by rwa [hmap]), ?_⟩
  calc ∫ ω, g ((Y ω, ξ ω), D ω) ∂P = ∫ q, g q ∂ν.prod (gaussianReal 0 v) := by
        rw [← hmap, integral_map hpD hg.aestronglyMeasurable]
    _ = ∫ q, q.1 ∂ν := by
        rw [integral_prod _ hint]
        simp only [g, integral_const_mul, integral_cexp_step, mul_one]
    _ = ∫ ω, Y ω ∂P := integral_map hp.aemeasurable (by fun_prop)

end Gaussian

/-! ### Elementary integrands -/

section Elementary

variable (H : ElementaryIntegrand F)

private theorem abs_toProcess_le_abs_bound (r : ℝ≥0) (ω : Ω) :
    |H.toProcess r ω| ≤ |H.bound| := by
  by_cases h : ∃ i : Fin H.n, r ∈ Set.Ioc (H.time i.castSucc) (H.time i.succ)
  · obtain ⟨i, hi⟩ := h
    rw [H.toProcess_eq_of_mem hi]
    exact (H.abs_coeff_le i ω).trans (le_abs_self _)
  · push Not at h
    simp [ElementaryIntegrand.toProcess, Set.indicator_of_notMem (h _)]

private theorem isProgressive_toProcess : IsProgressive F H.toProcess := by
  intro T
  let := F T
  unfold ElementaryIntegrand.toProcess
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  rcases le_or_gt (H.time i.castSucc) T with h | h
  · have hc : Measurable (H.coeff i) := (H.measurable_coeff i).mono (F.mono h) le_rfl
    exact (hc.comp measurable_snd).indicator (s := (fun p : Set.Iic T × Ω ↦ (p.1 : ℝ≥0)) ⁻¹'
      Set.Ioc (H.time i.castSucc) (H.time i.succ))
      (measurableSet_Ioc.preimage (measurable_subtypeVal.comp measurable_fst))
  · have h0 (p : Set.Iic T × Ω) : (Set.Ioc (H.time i.castSucc) (H.time i.succ)).indicator
        (fun _ ↦ H.coeff i p.2) (p.1 : ℝ≥0) = 0 :=
      Set.indicator_of_notMem (fun hp ↦ (hp.1.trans_le p.1.2).not_gt h) _
    simp only [h0]
    exact measurable_const

-- If no partition time lies strictly between `s` and `t`, the integrand has a constant value `ξ`
-- on `(s, t]`, known at time `s`.
private theorem exists_toProcess_eq {s t : ℝ≥0} (hst : s < t)
    (h : ∀ i, H.time i ≤ s ∨ t ≤ H.time i) :
    ∃ ξ : Ω → ℝ, Measurable[F s] ξ ∧ (∀ r ∈ Set.Ioc s t, ∀ ω, H.toProcess r ω = ξ ω) ∧
      ∀ (B : ℝ≥0 → Ω → ℝ) ω,
        H.itoIntegral B t ω = H.itoIntegral B s ω + ξ ω * (B t ω - B s ω) := by
  classical
  refine ⟨fun ω ↦ ∑ i, if H.time i.castSucc ≤ s ∧ t ≤ H.time i.succ then H.coeff i ω else 0,
    ?_, fun r hr ω ↦ ?_, fun B ω ↦ ?_⟩
  · refine Finset.measurable_sum _ fun i _ ↦ ?_
    split_ifs with hi
    · exact (H.measurable_coeff i).mono (F.mono hi.1) le_rfl
    · exact measurable_const
  · have hiff (i : Fin H.n) : r ∈ Set.Ioc (H.time i.castSucc) (H.time i.succ) ↔
        H.time i.castSucc ≤ s ∧ t ≤ H.time i.succ :=
      ⟨fun hi ↦ ⟨(h _).resolve_right (hi.1.trans_le hr.2).not_ge,
        (h _).resolve_left (hr.1.trans_le hi.2).not_ge⟩,
        fun hi ↦ ⟨hi.1.trans_lt hr.1, hr.2.trans hi.2⟩⟩
    simp only [ElementaryIntegrand.toProcess, Set.indicator_apply, hiff]
  · rw [ElementaryIntegrand.itoIntegral, ElementaryIntegrand.itoIntegral, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hab := H.monotone_time (Fin.castSucc_le_succ i)
    split_ifs with hi
    · rw [min_eq_right hi.2, min_eq_right (hst.le.trans hi.2), min_eq_left hi.1,
        min_eq_left (hi.1.trans hst.le)]
      ring
    · rw [zero_mul, add_zero]
      rcases h i.castSucc with ha | ha
      · have hb := (h i.succ).resolve_right fun hb ↦ hi ⟨ha, hb⟩
        rw [min_eq_left hb, min_eq_left ha, min_eq_left (hb.trans hst.le),
          min_eq_left (ha.trans hst.le)]
      · rw [min_eq_right ha, min_eq_right (ha.trans hab), min_eq_right (hst.le.trans ha),
          min_eq_right (hst.le.trans (ha.trans hab)), sub_self, sub_self]

-- Twice an elementary integrand.
private noncomputable def double : ElementaryIntegrand F where
  n := H.n
  time := H.time
  monotone_time := H.monotone_time
  coeff := fun i ω ↦ 2 * H.coeff i ω
  measurable_coeff := fun i ↦ (H.measurable_coeff i).const_mul 2
  bound := 2 * H.bound
  abs_coeff_le := fun i ω ↦ by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (H.abs_coeff_le i ω) zero_le_two

private theorem toProcess_double (r : ℝ≥0) (ω : Ω) :
    (double H).toProcess r ω = 2 * H.toProcess r ω := by
  simp only [ElementaryIntegrand.toProcess, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [double, Set.indicator_apply, mul_ite, mul_zero]

private theorem itoIntegral_double (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (double H).itoIntegral B t ω = 2 * H.itoIntegral B t ω := by
  simp only [ElementaryIntegrand.itoIntegral, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

end Elementary

/-! ### The exponential process -/

section ExpProc

-- The process `exp (J t - ½ ∫₀ᵗ θ² dr + u² t / 2 + iu (B t - ∫₀ᵗ θ dr))`, where `J` is a version of
-- the Itô integral of `θ` against `B`.
private noncomputable def expProc (u : ℝ) (B J θ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  cexp ((J t ω - (∫ r in (0 : ℝ)..t, θ r.toNNReal ω ^ 2) / 2 + u ^ 2 * t / 2 : ℝ) +
    (u * (B t ω - ∫ r in (0 : ℝ)..t, θ r.toNNReal ω) : ℝ) * I)

private theorem norm_expProc (u : ℝ) (B J θ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖expProc u B J θ t ω‖ =
      Real.exp (J t ω - (∫ r in (0 : ℝ)..t, θ r.toNNReal ω ^ 2) / 2 + u ^ 2 * t / 2) := by
  rw [expProc, Complex.norm_exp, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero, Complex.ofReal_re]

private theorem expProc_zero (B J θ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    expProc 0 B J θ t ω =
      (Real.exp (J t ω - (∫ r in (0 : ℝ)..t, θ r.toNNReal ω ^ 2) / 2) : ℂ) := by
  simp [expProc]

private theorem expProc_eq_expProc_zero_mul (u : ℝ) (B J θ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    expProc u B J θ t ω = expProc 0 B J θ t ω *
      cexp ((u ^ 2 * t / 2 : ℝ) + (u * (B t ω - ∫ r in (0 : ℝ)..t, θ r.toNNReal ω) : ℝ) * I) := by
  rw [expProc, expProc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem lintegral_eNorm_expProc_zero {J : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hi : Integrable (expProc 0 B J θ t) P) (h : ∫ ω, expProc 0 B J θ t ω ∂P = 1) :
    ∫⁻ ω, ‖expProc 0 B J θ t ω‖ₑ ∂P = 1 := by
  have he (ω : Ω) : expProc 0 B J θ t ω = (‖expProc 0 B J θ t ω‖ : ℂ) := by
    simp only [expProc_zero, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
  rw [integral_congr_ae (.of_forall he), integral_complex_ofReal] at h
  simpa using congrArg (fun z : ℂ ↦ ENNReal.ofReal z.re) h

private theorem adapted_timeIntegral_sq (hθ : IsProgressive F θ) :
    Adapted F fun t ω ↦ ∫ r in (0 : ℝ)..t, θ r.toNNReal ω ^ 2 :=
  IsProgressive.adapted_timeIntegral (H := fun s ω ↦ θ s ω ^ 2) fun T ↦ (hθ T).pow_const 2

private theorem measurable_expProc (hBF : Adapted F B) (hθ : IsProgressive F θ)
    {J : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hJ : Measurable[F t] (J t)) (u : ℝ) :
    Measurable[F t] (expProc u B J θ t) :=
  Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
    ((hJ.sub ((adapted_timeIntegral_sq hθ t).div_const 2)).add measurable_const)).add
      ((Complex.measurable_ofReal.comp (((hBF t).sub
        (IsProgressive.adapted_timeIntegral hθ t)).const_mul u)).mul measurable_const))

private theorem intervalIntegrable_of_abs_le {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ r, |f r| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable (.of_forall hC)

private theorem abs_sq_le_sq {x K : ℝ} (h : |x| ≤ K) : |x ^ 2| ≤ K ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem measurable_toProcess_path (H : ElementaryIntegrand F) (ω : Ω) :
    Measurable fun r : ℝ ↦ H.toProcess r.toNNReal ω :=
  H.measurable_toProcess.comp (measurable_id.prodMk measurable_const)

-- If the integrand has the value `ξ` on `(s, t]`, then the exponential process at time `t` is its
-- value at time `s` times the factor of `integral_mul_cexp_step`.
private theorem expProc_eq_mul (H : ElementaryIntegrand F) {s t : ℝ≥0} (hst : s < t)
    {ξ : Ω → ℝ} (hξ : ∀ r ∈ Set.Ioc s t, ∀ ω, H.toProcess r ω = ξ ω)
    (hB : ∀ ω, H.itoIntegral B t ω = H.itoIntegral B s ω + ξ ω * (B t ω - B s ω))
    (u : ℝ) (ω : Ω) :
    expProc u B (H.itoIntegral B) H.toProcess t ω =
      expProc u B (H.itoIntegral B) H.toProcess s ω *
        cexp ((ξ ω + u * I) * (B t ω - B s ω : ℝ) - (ξ ω + u * I) ^ 2 * (t - s : ℝ≥0) / 2) := by
  have hm := measurable_toProcess_path H ω
  have hi := intervalIntegrable_of_abs_le hm fun r ↦ abs_toProcess_le_abs_bound H _ ω
  have hi2 := intervalIntegrable_of_abs_le (hm.pow_const 2)
    fun r ↦ abs_sq_le_sq (abs_toProcess_le_abs_bound H _ ω)
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst.le
  have hval : ∀ r ∈ Set.Ioc (s : ℝ) t, H.toProcess r.toNNReal ω = ξ ω := fun r hr ↦
    hξ _ ⟨Real.lt_toNNReal_iff_coe_lt.2 hr.1, Real.toNNReal_le_iff_le_coe.2 hr.2⟩ ω
  have h1 : ∫ r in (0 : ℝ)..t, H.toProcess r.toNNReal ω =
      (∫ r in (0 : ℝ)..s, H.toProcess r.toNNReal ω) + ξ ω * (t - s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t),
      intervalIntegral.integral_of_le hst', setIntegral_congr_fun measurableSet_Ioc hval]
    simp [Measure.real, hst', mul_comm]
  have h2 : ∫ r in (0 : ℝ)..t, H.toProcess r.toNNReal ω ^ 2 =
      (∫ r in (0 : ℝ)..s, H.toProcess r.toNNReal ω ^ 2) + ξ ω ^ 2 * (t - s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi2 0 s) (hi2 s t),
      intervalIntegral.integral_of_le hst', setIntegral_congr_fun (g := fun _ ↦ ξ ω ^ 2)
        measurableSet_Ioc (fun r hr ↦ by simp only [hval r hr])]
    simp [Measure.real, hst', mul_comm]
  rw [expProc, expProc, ← Complex.exp_add, hB, h1, h2, NNReal.coe_sub hst.le]
  congr 1
  push_cast
  linear_combination ((u : ℂ) ^ 2 * (t - s) / 2) * Complex.I_sq

end ExpProc

/-! ### The martingale property for elementary integrands -/

section ElementaryMartingale

private theorem hasLaw_increment (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  have h := hB.hasLaw_sub t s
  have hd : nnDist t.1 s.1 = t - s := by
    ext
    rw [coe_nnDist, Real.dist_eq, NNReal.coe_sub hst]
    exact abs_of_nonneg (sub_nonneg.2 hst)
  rwa [hd] at h

variable (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
  (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
    (F s) P)

include hB hBF hInd

-- One step: no partition time lies strictly between `s` and `t`.
private theorem integral_mul_expProc_of_forall_le (H : ElementaryIntegrand F) (u : ℝ)
    {s t : ℝ≥0} (hst : s < t) (h : ∀ i, H.time i ≤ s ∨ t ≤ H.time i)
    (hs : Integrable (expProc u B (H.itoIntegral B) H.toProcess s) P) {Y : Ω → ℂ} {K : ℝ}
    (hY : Measurable[F s] Y) (hK : ∀ ω, ‖Y ω‖ ≤ K) :
    Integrable (fun ω ↦ Y ω * expProc u B (H.itoIntegral B) H.toProcess t ω) P ∧
      ∫ ω, Y ω * expProc u B (H.itoIntegral B) H.toProcess t ω ∂P =
        ∫ ω, Y ω * expProc u B (H.itoIntegral B) H.toProcess s ω ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨ξ, hξ, hξH, hξB⟩ := exists_toProcess_eq H hst h
  have hM : Measurable[F s] fun ω ↦ Y ω * expProc u B (H.itoIntegral B) H.toProcess s ω :=
    hY.mul (measurable_expProc hBF (isProgressive_toProcess H)
      ((H.martingale_itoIntegral hB hBF hInd).1 s).measurable u)
  have hind : IndepFun
      (fun ω ↦ (Y ω * expProc u B (H.itoIntegral B) H.toProcess s ω, ξ ω))
      (fun ω ↦ B t ω - B s ω) P := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le_right (hInd s t hst.le) (hM.prodMk hξ).comap_le).symm
  have key := integral_mul_cexp_step (hasLaw_increment hB hst.le) (hξ.mono (F.le s) le_rfl)
    (hM.mono (F.le s) le_rfl)
    (hs.bdd_mul (hY.mono (F.le s) le_rfl).aestronglyMeasurable (.of_forall hK)) hind u
  simpa only [expProc_eq_mul H hst hξH (hξB B), ← mul_assoc] using key

-- The martingale property for an elementary integrand, tested against a bounded variable `Y` known
-- at time `s`.
private theorem integral_mul_expProc_elementary (H : ElementaryIntegrand F) (u : ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) (hs : Integrable (expProc u B (H.itoIntegral B) H.toProcess s) P) :
    Integrable (expProc u B (H.itoIntegral B) H.toProcess t) P ∧
      ∀ {Y : Ω → ℂ} {K : ℝ}, Measurable[F s] Y → (∀ ω, ‖Y ω‖ ≤ K) →
        ∫ ω, Y ω * expProc u B (H.itoIntegral B) H.toProcess t ω ∂P =
          ∫ ω, Y ω * expProc u B (H.itoIntegral B) H.toProcess s ω ∂P := by
  classical
  -- Induction on the number of partition times strictly between `s` and `t`.
  induction hk : (Finset.univ.filter fun i ↦ s < H.time i ∧ H.time i < t).card
    using Nat.strong_induction_on generalizing s t with
  | _ k ih =>
    rcases hst.eq_or_lt with rfl | hlt
    · exact ⟨hs, fun _ _ ↦ rfl⟩
    by_cases h : ∃ i, s < H.time i ∧ H.time i < t
    · obtain ⟨i, hi⟩ := h
      have hcard {a b : ℝ≥0} (ha : s ≤ a) (hb : b ≤ t) (hab : ¬(a < H.time i ∧ H.time i < b)) :
          (Finset.univ.filter fun j ↦ a < H.time j ∧ H.time j < b).card < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun j hj ↦ ?_) |>.2 ⟨i, ?_, ?_⟩)
        · simp only [Finset.mem_filter_univ] at hj ⊢
          exact ⟨ha.trans_lt hj.1, hj.2.trans_le hb⟩
        · simpa using hi
        · simpa using hab
      obtain ⟨hi1, he1⟩ := ih _ (hcard le_rfl hi.2.le fun h ↦ h.2.false) hi.1.le hs rfl
      obtain ⟨hi2, he2⟩ := ih _ (hcard hi.1.le le_rfl fun h ↦ h.1.false) hi.2.le hi1 rfl
      exact ⟨hi2, fun hY hK ↦ (he2 (hY.mono (F.mono hi.1.le) le_rfl) hK).trans (he1 hY hK)⟩
    · have h' i : H.time i ≤ s ∨ t ≤ H.time i := by
        by_contra! hi
        exact h ⟨i, hi⟩
      refine ⟨?_, fun hY hK ↦
        (integral_mul_expProc_of_forall_le hB hBF hInd H u hlt h' hs hY hK).2⟩
      simpa using (integral_mul_expProc_of_forall_le hB hBF hInd H u hlt h' hs (Y := fun _ ↦ 1)
        measurable_const (K := 1) (fun _ ↦ by simp)).1

private theorem integrable_expProc_elementary (H : ElementaryIntegrand F) (u : ℝ) (t : ℝ≥0) :
    Integrable (expProc u B (H.itoIntegral B) H.toProcess t) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine (integral_mul_expProc_elementary hB hBF hInd H u zero_le ?_).1
  refine .of_bound (C := 1) ((measurable_expProc hBF (isProgressive_toProcess H)
    ((H.martingale_itoIntegral hB hBF hInd).1 0).measurable u).mono (F.le 0)
      le_rfl).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  simp [norm_expProc]

private theorem integral_expProc_elementary_zero (H : ElementaryIntegrand F) (t : ℝ≥0) :
    ∫ ω, expProc 0 B (H.itoIntegral B) H.toProcess t ω ∂P = 1 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h := (integral_mul_expProc_elementary hB hBF hInd H 0 (t := t) zero_le
    (integrable_expProc_elementary hB hBF hInd H 0 0)).2 (Y := fun _ ↦ 1) (K := 1)
    measurable_const (fun _ ↦ by simp)
  simpa [expProc_zero] using h

-- The squared modulus of the exponential process of `H` is `exp (∫₀ᵗ H² dr + u² t)` times the
-- exponential process of `2 H` for `u = 0`, which has expectation `1`.
private theorem lintegral_eNorm_expProc_sq_le (H : ElementaryIntegrand F) {K : ℝ}
    (hK : ∀ r ω, |H.toProcess r ω| ≤ K) (u : ℝ) (t : ℝ≥0) :
    ∫⁻ ω, ‖expProc u B (H.itoIntegral B) H.toProcess t ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (Real.exp ((K ^ 2 + u ^ 2) * t)) := by
  set N : Ω → ℂ := expProc 0 B ((double H).itoIntegral B) (double H).toProcess t
  have hN : ∫⁻ ω, ‖N ω‖ₑ ∂P = 1 :=
    lintegral_eNorm_expProc_zero (integrable_expProc_elementary hB hBF hInd (double H) 0 t)
      (integral_expProc_elementary_zero hB hBF hInd (double H) t)
  have hle (ω : Ω) : ‖expProc u B (H.itoIntegral B) H.toProcess t ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp ((K ^ 2 + u ^ 2) * t)) * ‖N ω‖ₑ := by
    have hq : ∫ r in (0 : ℝ)..t, (double H).toProcess r.toNNReal ω ^ 2 =
        4 * ∫ r in (0 : ℝ)..t, H.toProcess r.toNNReal ω ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [toProcess_double]
      ring
    have hq' : ∫ r in (0 : ℝ)..t, H.toProcess r.toNNReal ω ^ 2 ≤ K ^ 2 * t := by
      have h := intervalIntegral.integral_mono_on t.coe_nonneg
        (intervalIntegrable_of_abs_le ((measurable_toProcess_path H ω).pow_const 2)
          (fun r ↦ abs_sq_le_sq (hK _ ω)) 0 t) (intervalIntegrable_const (c := K ^ 2))
        (fun r _ ↦ (le_abs_self _).trans (abs_sq_le_sq (hK r.toNNReal ω)))
      simpa [mul_comm] using h
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [N, norm_expProc, itoIntegral_double, hq]
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  calc ∫⁻ ω, ‖expProc u B (H.itoIntegral B) H.toProcess t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((K ^ 2 + u ^ 2) * t)) * ‖N ω‖ₑ ∂P := lintegral_mono hle
    _ = ENNReal.ofReal (Real.exp ((K ^ 2 + u ^ 2) * t)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hN, mul_one]

end ElementaryMartingale

/-! ### Approximation of a bounded progressive integrand -/

section Approximation

-- Elementary integrands with a common bound, the `n`-th one within squared `L²` distance `2⁻ⁿ` of
-- `θ` on `(0, T] × Ω`.
private theorem exists_elementary_approx [IsFiniteMeasure P] (hθ : IsProgressive F θ) {C : ℝ}
    (hC : ∀ s ω, |θ s ω| ≤ C) (T : ℝ≥0) :
    ∃ H : ℕ → ElementaryIntegrand F, (∀ n r ω, |(H n).toProcess r ω| ≤ |C + 1|) ∧
      ∀ n, integrandDist P (H n).toProcess θ T ≤ 2⁻¹ ^ n := by
  have htr : (fun r ↦ truncation (θ r) (C + 1)) = θ := by
    funext r ω
    exact truncation_eq_self ((hC r ω).trans_lt (lt_add_one C))
  have h := tendsto_integrandDist_delayedAverage (P := P) hθ (C + 1) T
  rw [htr] at h
  have hex (n : ℕ) : ∃ m, integrandDist P (delayedAverage hθ (C + 1) T m).toProcess θ T ≤
      2⁻¹ ^ n :=
    (h.eventually_le_const (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n)).exists
  choose m hm using hex
  exact ⟨fun n ↦ delayedAverage hθ (C + 1) T (m n), fun n r ω ↦
    (abs_toProcess_le_abs_bound _ r ω).trans (abs_abs (C + 1)).le, hm⟩

private theorem ae_tsum_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (h : ∑' n, ∫⁻ x, f n x ∂μ ≠ ∞) : ∀ᵐ x ∂μ, ∑' n, f n x ≠ ∞ := by
  rw [← lintegral_tsum hf] at h
  exact (ae_lt_top' (AEMeasurable.tsum hf) h).mono fun _ hx ↦ hx.ne

private theorem tsum_ne_top_of_le_inv_two_pow {a : ℕ → ℝ≥0∞} (h : ∀ n, a n ≤ 2⁻¹ ^ n) :
    ∑' n, a n ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h)
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.ofNat_ne_top

private theorem tendsto_of_tsum_ne_top {x : ℕ → ℝ} {y : ℝ} (h : ∑' n, ‖x n - y‖ₑ ^ 2 ≠ ∞) :
    Tendsto x atTop (𝓝 y) := by
  have h0 := (Real.continuous_sqrt.tendsto _).comp ((ENNReal.tendsto_toReal
    ENNReal.zero_ne_top).comp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h0

private theorem lintegral_sq_ne_top [IsFiniteMeasure P] {G : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hK : ∀ r ω, |G r ω| ≤ K) (t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ r in Set.Ioc (0 : ℝ) t, ‖G r.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦ lintegral_mono fun r ↦
    pow_le_pow_left₀ zero_le ((Real.eNorm_eq_ofReal_abs _).trans_le
      (ENNReal.ofReal_le_ofReal (hK r.toNNReal ω))) 2)
  rw [lintegral_const, lintegral_const]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (measure_ne_top _ _)) (measure_ne_top _ _)

private theorem ae_tendsto_itoIntegral (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hθ : IsProgressive F θ) {t : ℝ≥0}
    (hθ2 : ∫⁻ ω, (∫⁻ r in Set.Ioc (0 : ℝ) t, ‖θ r.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    {H : ℕ → ElementaryIntegrand F}
    (hH2 : ∀ n, ∫⁻ ω, (∫⁻ r in Set.Ioc (0 : ℝ) t, ‖(H n).toProcess r.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hH : ∀ n, integrandDist P (H n).toProcess θ t ≤ 2⁻¹ ^ n) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (H n).itoIntegral B t ω) atTop (𝓝 (itoIntegral P F B θ t ω)) := by
  have hiso (n : ℕ) := itoIntegral_isometry_sub_of_isPreBrownianReal hB hBF hInd
    (isProgressive_toProcess (H n)) hθ t (hH2 n) hθ2
  have h := ae_tsum_ne_top (fun n ↦ (hiso n).1.aestronglyMeasurable.eNorm.pow_const 2)
    (tsum_ne_top_of_le_inv_two_pow fun n ↦ (hiso n).2.trans_le (hH n))
  filter_upwards [h, ae_all_iff.2 fun n ↦ itoIntegral_toProcess_ae_eq hB hBF hInd (H n) t]
    with ω hω he
  exact (tendsto_of_tsum_ne_top hω).congr he

private theorem ae_tendsto_timeIntegral (hθ : IsProgressive F θ) {K : ℝ} {t : ℝ≥0}
    {H : ℕ → ElementaryIntegrand F} (hK : ∀ n r ω, |(H n).toProcess r ω| ≤ K)
    (hH : ∀ n, integrandDist P (H n).toProcess θ t ≤ 2⁻¹ ^ n) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ r in (0 : ℝ)..t, (H n).toProcess r.toNNReal ω) atTop
        (𝓝 (∫ r in (0 : ℝ)..t, θ r.toNNReal ω)) ∧
      Tendsto (fun n ↦ ∫ r in (0 : ℝ)..t, (H n).toProcess r.toNNReal ω ^ 2) atTop
        (𝓝 (∫ r in (0 : ℝ)..t, θ r.toNNReal ω ^ 2)) := by
  have hm (n : ℕ) : Measurable fun p : Ω × ℝ ↦
      ‖(H n).toProcess p.2.toNNReal p.1 - θ p.2.toNNReal p.1‖ₑ ^ 2 :=
    (((H n).measurable_toProcess.sub (IsProgressive.measurable_toNNReal hθ)).comp
      measurable_swap).eNorm.pow_const 2
  filter_upwards [ae_tsum_ne_top (μ := P) (fun n ↦ (Measurable.lintegral_prod_right'
    (ν := volume.restrict (Set.Ioc (0 : ℝ) t)) (hm n)).aemeasurable)
    (tsum_ne_top_of_le_inv_two_pow hH)] with ω hω
  have hlim : ∀ᵐ r ∂volume.restrict (Set.Ioc (0 : ℝ) t),
      Tendsto (fun n ↦ (H n).toProcess r.toNNReal ω) atTop (𝓝 (θ r.toNNReal ω)) :=
    (ae_tsum_ne_top (fun n ↦ ((hm n).comp measurable_prodMk_left).aemeasurable) hω).mono
      fun r hr ↦ tendsto_of_tsum_ne_top hr
  have hHm (n : ℕ) := measurable_toProcess_path (H n) ω
  simp only [intervalIntegral.integral_of_le t.coe_nonneg]
  exact ⟨tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun n ↦ (hHm n).aestronglyMeasurable) (integrable_const K)
      (fun n ↦ .of_forall fun r ↦ hK n _ ω) hlim,
    tendsto_integral_of_dominated_convergence (fun _ ↦ K ^ 2)
      (fun n ↦ ((hHm n).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun r ↦ abs_sq_le_sq (hK n _ ω)) (hlim.mono fun r hr ↦ hr.pow 2)⟩

-- Almost sure convergence and a common bound on the second moments give convergence of the
-- expectations.
private theorem integrable_and_tendsto_integral [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ}
    {g : Ω → ℂ} {K : ℝ≥0} (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hK : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P ≤ K)
    (hfg : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Integrable g P ∧ Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  have hnorm : UniformIntegrable (fun n ω ↦ ‖f n ω‖) 1 P := by
    refine uniformIntegrable_one_of_eLpNorm_bdd ENNReal.one_lt_two ENNReal.ofNat_ne_top
      (fun n ↦ (hf n).norm) (R := K ^ (1 / 2 : ℝ)) fun n ↦ ?_
    rw [eLpNorm_norm _ (hf n), eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
      ENNReal.ofNat_ne_top (hf n), ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow (hK n) (by norm_num)
  have hui : UniformIntegrable f 1 P := by
    refine ⟨unifIntegrable_iff.2 fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.1 hnorm.unifIntegrable ε hε
      exact ⟨δ, hδ, fun n s hs ↦ by simpa only [eLpNorm_norm _ (hf n).restrict] using h n s hs⟩
    · simpa only [eLpNorm_norm _ (hf _)] using hnorm.iSup_eLpNorm_lt
  have hg := hui.memLp_of_ae_tendsto hfg
  exact ⟨memLp_one_iff_integrable.1 (hg (by first | assumption | norm_num | simp | positivity | exact (zero_lt_one.trans_le (by assumption)).ne' | exact (zero_lt_one.trans_le Fact.out).ne' | exact (zero_lt_one.trans (by assumption)).ne')), tendsto_integral_of_L1' g
    (.of_forall fun n ↦ memLp_one_iff_integrable.1 (hui.memLp (by first | assumption | norm_num | simp | positivity | omega) n))
    (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf (hg (by first | assumption | norm_num | simp | positivity | exact (zero_lt_one.trans_le (by assumption)).ne' | exact (zero_lt_one.trans_le Fact.out).ne' | exact (zero_lt_one.trans (by assumption)).ne')) hui.unifIntegrable hfg)⟩

end Approximation

/-! ### The martingale property for a bounded progressive integrand -/

section Girsanov

variable (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
  (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
    (F s) P) (hθ : IsProgressive F θ) {C : ℝ} (hC : ∀ s ω, |θ s ω| ≤ C)

include hB hBF hInd hθ hC

-- The expectations for suitable elementary integrands converge to those for `θ`.
private theorem exists_tendsto_integral_mul_expProc (T : ℝ≥0) (u : ℝ) :
    ∃ H : ℕ → ElementaryIntegrand F, ∀ t ≤ T, ∀ {Y : Ω → ℂ} {K : ℝ}, Measurable Y →
      (∀ ω, ‖Y ω‖ ≤ K) →
        Integrable (fun ω ↦ Y ω * expProc u B (itoIntegral P F B θ) θ t ω) P ∧
          Tendsto (fun n ↦ ∫ ω, Y ω * expProc u B ((H n).itoIntegral B) (H n).toProcess t ω ∂P)
            atTop (𝓝 (∫ ω, Y ω * expProc u B (itoIntegral P F B θ) θ t ω ∂P)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨H, hK, hH⟩ := exists_elementary_approx (P := P) hθ hC T
  refine ⟨H, fun t ht Y K hY hYK ↦ ?_⟩
  have hHt (n : ℕ) : integrandDist P (H n).toProcess θ t ≤ 2⁻¹ ^ n :=
    (lintegral_mono fun ω ↦ lintegral_mono_set
      (Set.Ioc_subset_Ioc_right (by exact_mod_cast ht))).trans (hH n)
  refine integrable_and_tendsto_integral
    (K := (K ^ 2 * Real.exp ((|C + 1| ^ 2 + u ^ 2) * t)).toNNReal) (fun n ↦ ?_) (fun n ↦ ?_) ?_
  · exact (hY.mul ((measurable_expProc hBF (isProgressive_toProcess (H n))
      (((H n).martingale_itoIntegral hB hBF hInd).1 t).measurable u).mono (F.le t)
        le_rfl)).aestronglyMeasurable
  · calc ∫⁻ ω, ‖Y ω * expProc u B ((H n).itoIntegral B) (H n).toProcess t ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (K ^ 2) *
            ‖expProc u B ((H n).itoIntegral B) (H n).toProcess t ω‖ₑ ^ 2 ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [eNorm_mul, mul_pow]
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hYK ω) 2)
      _ ≤ ENNReal.ofReal (K ^ 2) *
            ENNReal.ofReal (Real.exp ((|C + 1| ^ 2 + u ^ 2) * t)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact lintegral_eNorm_expProc_sq_le hB hBF hInd (H n) (hK n) u t
      _ = _ := (ENNReal.ofReal_mul (sq_nonneg K)).symm
  · filter_upwards [ae_tendsto_itoIntegral hB hBF hInd hθ (lintegral_sq_ne_top hC t)
      (fun n ↦ lintegral_sq_ne_top (hK n) t) hHt, ae_tendsto_timeIntegral hθ hK hHt] with ω h1 h2
    refine tendsto_const_nhds.mul ((Complex.continuous_exp.tendsto _).comp ?_)
    exact ((Complex.continuous_ofReal.tendsto _).comp
      ((h1.sub (h2.2.div_const 2)).add_const _)).add (((Complex.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds.sub h2.1).const_mul u)).mul_const I)

-- The martingale property for `θ`, tested against a bounded variable `Y` known at time `s`.
private theorem integral_mul_expProc (u : ℝ) {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℂ} {K : ℝ}
    (hY : Measurable[F s] Y) (hK : ∀ ω, ‖Y ω‖ ≤ K) :
    ∫ ω, Y ω * expProc u B (itoIntegral P F B θ) θ t ω ∂P =
      ∫ ω, Y ω * expProc u B (itoIntegral P F B θ) θ s ω ∂P := by
  obtain ⟨H, hH⟩ := exists_tendsto_integral_mul_expProc hB hBF hInd hθ hC t u
  have hY' := hY.mono (F.le s) le_rfl
  refine tendsto_nhds_unique (hH t le_rfl hY' hK).2 ((hH s hst hY' hK).2.congr fun n ↦ ?_)
  exact ((integral_mul_expProc_elementary hB hBF hInd (H n) u hst
    (integrable_expProc_elementary hB hBF hInd (H n) u s)).2 hY hK).symm

private theorem integrable_density (t : ℝ≥0) :
    Integrable (expProc 0 B (itoIntegral P F B θ) θ t) P ∧
      ∫⁻ ω, ‖expProc 0 B (itoIntegral P F B θ) θ t ω‖ₑ ∂P = 1 := by
  obtain ⟨H, hH⟩ := exists_tendsto_integral_mul_expProc hB hBF hInd hθ hC t 0
  have h := hH t le_rfl (Y := fun _ ↦ 1) (K := 1) measurable_const (fun _ ↦ by simp)
  simp only [one_mul] at h
  exact ⟨h.1, lintegral_eNorm_expProc_zero h.1 (tendsto_nhds_unique h.2 (tendsto_const_nhds.congr
    fun n ↦ (integral_expProc_elementary_zero hB hBF hInd (H n) t).symm))⟩

private theorem measurable_density (t : ℝ≥0) : Measurable[F t] fun ω ↦
    Real.exp (itoIntegral P F B θ t ω - (∫ r in (0 : ℝ)..t, θ r.toNNReal ω ^ 2) / 2) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hI : Measurable[F t] (itoIntegral P F B θ t) :=
    ((martingale_itoIntegral_of_isProgressive hB hBF hInd hθ
      fun t ↦ lintegral_sq_ne_top hC t).1 t).measurable
  exact Real.measurable_exp.comp (hI.sub ((adapted_timeIntegral_sq hθ t).div_const 2))

private theorem martingale_density : Martingale (fun t ω ↦
    Real.exp (itoIntegral P F B θ t ω - (∫ r in (0 : ℝ)..t, θ r.toNNReal ω ^ 2) / 2)) F P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hi (t : ℝ≥0) : Integrable (fun ω ↦ Real.exp (itoIntegral P F B θ t ω -
      (∫ r in (0 : ℝ)..t, θ r.toNNReal ω ^ 2) / 2)) P := by
    have h := (integrable_density hB hBF hInd hθ hC t).1.re
    simpa only [expProc_zero, RCLike.re_eq_complex_re, Complex.ofReal_re] using h
  refine ⟨fun t ↦ (measurable_density hB hBF hInd hθ hC t).stronglyMeasurable, fun {s t} hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t) (fun _ _ _ ↦ (hi s).integrableOn)
    (fun A hA _ ↦ Complex.ofReal_injective ?_)
    (measurable_density hB hBF hInd hθ hC s).stronglyMeasurable.aestronglyMeasurable).symm
  have h := integral_mul_expProc hB hBF hInd hθ hC 0 hst (Y := A.indicator fun _ ↦ 1) (K := 1)
    (measurable_const.indicator hA) (fun ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp))
  have he (a : ℝ≥0) (ω : Ω) : A.indicator (fun _ ↦ (1 : ℂ)) ω *
      expProc 0 B (itoIntegral P F B θ) θ a ω = A.indicator (fun ω ↦ (Real.exp
        (itoIntegral P F B θ a ω - (∫ r in (0 : ℝ)..a, θ r.toNNReal ω ^ 2) / 2) : ℂ)) ω := by
    by_cases hω : ω ∈ A <;> simp [hω, expProc_zero]
  simp only [he, integral_indicator (F.le s _ hA), integral_complex_ofReal] at h
  exact h.symm

/-! ### The new measure -/

omit hB hBF hInd hθ hC in
-- The measure with density `exp (∫₀ᵀ θ dB - ½ ∫₀ᵀ θ² dr)`.
private noncomputable def girsanovMeasure (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (B θ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal
    (Real.exp (itoIntegral P F B θ T ω - (∫ r in (0 : ℝ)..T, θ r.toNNReal ω ^ 2) / 2))

omit hB hBF hInd hθ hC in
-- The process `t ↦ B t - ∫₀ᵗ θ dr`.
private noncomputable def subDrift (B θ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω - ∫ r in (0 : ℝ)..t, θ r.toNNReal ω

omit hB hInd hC in
private theorem adapted_subDrift : Adapted F (subDrift B θ) :=
  fun t ↦ (hBF t).sub (IsProgressive.adapted_timeIntegral hθ t)

omit hB hInd hC in
private theorem measurable_subDrift_sub (s t : ℝ≥0) :
    Measurable fun ω ↦ subDrift B θ t ω - subDrift B θ s ω :=
  ((adapted_subDrift hBF hθ t).mono (F.le t) le_rfl).sub
    ((adapted_subDrift hBF hθ s).mono (F.le s) le_rfl)

private theorem isProbabilityMeasure_girsanovMeasure (T : ℝ≥0) :
    IsProbabilityMeasure (girsanovMeasure P F B θ T) := by
  refine ⟨?_⟩
  rw [girsanovMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    ← (integrable_density hB hBF hInd hθ hC T).2]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, expProc_zero, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]

private theorem integral_girsanovMeasure (T : ℝ≥0) (Y : Ω → ℂ) :
    ∫ ω, Y ω ∂girsanovMeasure P F B θ T =
      ∫ ω, Y ω * expProc 0 B (itoIntegral P F B θ) θ T ω ∂P := by
  rw [girsanovMeasure, integral_withDensity_eq_integral_toReal_smul
    ((measurable_density hB hBF hInd hθ hC T).mono (F.le T) le_rfl).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, expProc_zero, Complex.real_smul]
  exact mul_comm _ _

-- The characteristic function of an increment under the new measure, against a bounded variable
-- known at the start of the increment.
private theorem integral_mul_cexp_increment (u : ℝ) {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {Y : Ω → ℂ} {K : ℝ} (hY : Measurable[F s] Y) (hK : ∀ ω, ‖Y ω‖ ≤ K) :
    ∫ ω, Y ω * cexp ((u * (subDrift B θ t ω - subDrift B θ s ω) : ℝ) * I)
        ∂girsanovMeasure P F B θ T =
      cexp (-(u ^ 2 * (t - s) / 2 : ℝ)) * ∫ ω, Y ω ∂girsanovMeasure P F B θ T := by
  have hWs := adapted_subDrift hBF hθ s
  have hm1 : Measurable[F t] fun ω ↦
      Y ω * cexp ((u * (subDrift B θ t ω - subDrift B θ s ω) : ℝ) * I) :=
    (hY.mono (F.mono hst) le_rfl).mul (Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp (((adapted_subDrift hBF hθ t).sub
        (hWs.mono (F.mono hst) le_rfl)).const_mul u)).mul_const I))
  have hm2 : Measurable[F s] fun ω ↦
      Y ω * cexp (-(u ^ 2 * t / 2 : ℝ) + (-(u * subDrift B θ s ω) : ℝ) * I) :=
    hY.mul (Complex.measurable_exp.comp (measurable_const.add
      ((Complex.measurable_ofReal.comp (hWs.const_mul u).neg).mul_const I)))
  have hK1 (ω : Ω) : ‖Y ω * cexp ((u * (subDrift B θ t ω - subDrift B θ s ω) : ℝ) * I)‖ ≤ K := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hK ω
  have hK2 (ω : Ω) :
      ‖Y ω * cexp (-(u ^ 2 * t / 2 : ℝ) + (-(u * subDrift B θ s ω) : ℝ) * I)‖ ≤
        K * Real.exp (-(u ^ 2 * t / 2)) := by
    rw [norm_mul, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (hK ω) (Real.exp_pos _).le
  set J := itoIntegral P F B θ
  calc ∫ ω, Y ω * cexp ((u * (subDrift B θ t ω - subDrift B θ s ω) : ℝ) * I)
        ∂girsanovMeasure P F B θ T
      = ∫ ω, Y ω * cexp ((u * (subDrift B θ t ω - subDrift B θ s ω) : ℝ) * I) *
          expProc 0 B J θ T ω ∂P := integral_girsanovMeasure hB hBF hInd hθ hC T _
    _ = ∫ ω, Y ω * cexp ((u * (subDrift B θ t ω - subDrift B θ s ω) : ℝ) * I) *
          expProc 0 B J θ t ω ∂P := integral_mul_expProc hB hBF hInd hθ hC 0 htT hm1 hK1
    _ = ∫ ω, Y ω * cexp (-(u ^ 2 * t / 2 : ℝ) + (-(u * subDrift B θ s ω) : ℝ) * I) *
          expProc u B J θ t ω ∂P := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [expProc_eq_expProc_zero_mul u, mul_assoc]
        rw [mul_left_comm (cexp _) (expProc 0 B J θ t ω), ← Complex.exp_add,
          mul_comm (cexp _) (expProc 0 B J θ t ω)]
        congr 3
        simp only [subDrift]
        push_cast
        ring
    _ = ∫ ω, Y ω * cexp (-(u ^ 2 * t / 2 : ℝ) + (-(u * subDrift B θ s ω) : ℝ) * I) *
          expProc u B J θ s ω ∂P := integral_mul_expProc hB hBF hInd hθ hC u hst hm2 hK2
    _ = ∫ ω, cexp (-(u ^ 2 * (t - s) / 2 : ℝ)) * (Y ω * expProc 0 B J θ s ω) ∂P := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [expProc_eq_expProc_zero_mul u, mul_assoc]
        rw [mul_left_comm (cexp _) (expProc 0 B J θ s ω), ← Complex.exp_add,
          mul_left_comm (cexp _) (Y ω), mul_comm (cexp _) (expProc 0 B J θ s ω)]
        congr 3
        simp only [subDrift]
        push_cast
        ring
    _ = cexp (-(u ^ 2 * (t - s) / 2 : ℝ)) * ∫ ω, Y ω ∂girsanovMeasure P F B θ T := by
        rw [integral_const_mul, integral_girsanovMeasure hB hBF hInd hθ hC T Y,
          integral_mul_expProc hB hBF hInd hθ hC 0 (hst.trans htT) hY hK]

private theorem setIntegral_cexp_increment (u : ℝ) {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    ∫ ω in A, cexp ((u * (subDrift B θ t ω - subDrift B θ s ω) : ℝ) * I)
        ∂girsanovMeasure P F B θ T =
      cexp (-(u ^ 2 * (t - s) / 2 : ℝ)) * (girsanovMeasure P F B θ T).real A := by
  have h := integral_mul_cexp_increment hB hBF hInd hθ hC u hst htT
    (Y := A.indicator fun _ ↦ 1) (K := 1) (measurable_const.indicator hA)
    (fun ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp))
  rw [integral_indicator (F.le s _ hA), setIntegral_const] at h
  rw [← integral_indicator (F.le s _ hA)]
  convert h using 2
  · funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  · simp

-- On every event known at time `s`, the increment has the law `N(0, t - s)` under the new measure.
private theorem map_restrict_increment {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) {A : Set Ω}
    (hA : MeasurableSet[F s] A) :
    ((girsanovMeasure P F B θ T).restrict A).map
        (fun ω ↦ subDrift B θ t ω - subDrift B θ s ω) =
      girsanovMeasure P F B θ T A • gaussianReal 0 (t - s) := by
  have := isProbabilityMeasure_girsanovMeasure hB hBF hInd hθ hC T
  have hD := measurable_subDrift_sub hBF hθ s t
  have : IsFiniteMeasure (girsanovMeasure P F B θ T A • gaussianReal 0 (t - s)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_apply_real, integral_map hD.aemeasurable (by fun_prop), charFun_apply_real,
    integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal]
  have h := setIntegral_cexp_increment hB hBF hInd hθ hC u hst htT hA
  simp only [Complex.ofReal_mul] at h
  rw [h, mul_comm, Complex.real_smul, NNReal.coe_sub hst]
  congr 2
  push_cast
  ring

private theorem hasLaw_increment_girsanovMeasure {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    HasLaw (fun ω ↦ subDrift B θ t ω - subDrift B θ s ω) (gaussianReal 0 (t - s))
      (girsanovMeasure P F B θ T) := by
  have := isProbabilityMeasure_girsanovMeasure hB hBF hInd hθ hC T
  refine ⟨(measurable_subDrift_sub hBF hθ s t).aemeasurable, ?_⟩
  simpa using map_restrict_increment hB hBF hInd hθ hC hst htT MeasurableSet.univ

private theorem indep_increment_girsanovMeasure {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    Indep (MeasurableSpace.comap (fun ω ↦ subDrift B θ t ω - subDrift B θ s ω) inferInstance)
      (F s) (girsanovMeasure P F B θ T) := by
  have := isProbabilityMeasure_girsanovMeasure hB hBF hInd hθ hC T
  have hD := measurable_subDrift_sub hBF hθ s t
  refine (indep_iff_forall_indepSet _).2 fun E A hE hA ↦ ?_
  obtain ⟨E, hE, rfl⟩ := hE
  refine (indepSet_iff_measure_inter_eq_mul (hD hE) (F.le s _ hA) _).2 ?_
  have h := congrArg (fun ν : Measure ℝ ↦ ν E)
    (map_restrict_increment hB hBF hInd hθ hC hst htT hA)
  rw [← (hasLaw_increment_girsanovMeasure hB hBF hInd hθ hC hst htT).map_eq] at h
  simp only [smul_apply, smul_eq_mul, Measure.map_apply hD hE,
    Measure.restrict_apply (hD hE)] at h
  rw [h, mul_comm]

private theorem condExp_cexp_increment {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (u : ℝ) :
    (girsanovMeasure P F B θ T)[fun ω ↦
        cexp (I * u * (subDrift B θ t ω - subDrift B θ s ω)) | F s]
      =ᵐ[girsanovMeasure P F B θ T] fun _ ↦ (Real.exp (-(u ^ 2 * (t - s) / 2)) : ℂ) := by
  have := isProbabilityMeasure_girsanovMeasure hB hBF hInd hθ hC T
  have hu (ω : Ω) : I * u * (subDrift B θ t ω - subDrift B θ s ω) =
      (u * (subDrift B θ t ω - subDrift B θ s ω) : ℝ) * I := by
    push_cast
    ring
  simp only [hu]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (.of_bound (C := 1) ?_ ?_)
    (fun A _ _ ↦ (integrable_const _).integrableOn) (fun A hA _ ↦ ?_)
    aestronglyMeasurable_const).symm
  · exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((measurable_subDrift_sub hBF hθ s t).const_mul u)).mul_const I)).aestronglyMeasurable
  · exact .of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le
  · rw [setIntegral_cexp_increment hB hBF hInd hθ hC u hst htT hA, setIntegral_const,
      Complex.real_smul, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]

end Girsanov

/-! ### The Wright–Fisher coefficients -/

section WrightFisher

private theorem mul_div_sqrt_eq (α x : ℝ) :
    α * x * (1 - x) / √(x * (1 - x)) = α * √(x * (1 - x)) := by
  rw [mul_assoc, mul_div_assoc, Real.div_sqrt]

private theorem abs_mul_sqrt_le (α x : ℝ) : |α * √(x * (1 - x))| ≤ |α| / 2 := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩) (abs_nonneg α)
  nlinarith [sq_nonneg (2 * x - 1)]

private theorem sqrt_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < √(x * (1 - x)) :=
  Real.sqrt_pos.2 (mul_pos hx.1 (sub_pos.2 hx.2))

private theorem tendsto_mutation_nhdsGT_zero {ϑ₁ : ℝ} (h : 0 < ϑ₁) (ϑ₂ : ℝ) :
    Tendsto (fun x : ℝ ↦ (ϑ₁ * (1 - x) - ϑ₂ * x) / 2 / √(x * (1 - x))) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ (ϑ₁ * (1 - x) - ϑ₂ * x) / 2) (𝓝[>] 0) (𝓝 (ϑ₁ / 2)) := by
    have hc : Continuous fun x : ℝ ↦ (ϑ₁ * (1 - x) - ϑ₂ * x) / 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ √(x * (1 - x))) (𝓝[>] 0) (𝓝[>] 0) := by
    have hc : Continuous fun x : ℝ ↦ √(x * (1 - x)) := by fun_prop
    refine tendsto_nhdsWithin_iff.2
      ⟨by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx using sqrt_pos_of_mem_Ioo hx
  simpa only [div_eq_mul_inv, Function.comp_def] using
    h1.pos_mul_atTop (half_pos h) (tendsto_inv_nhdsGT_zero.comp h2)

private theorem tendsto_mutation_nhdsLT_one (ϑ₁ : ℝ) {ϑ₂ : ℝ} (h : 0 < ϑ₂) :
    Tendsto (fun x : ℝ ↦ (ϑ₁ * (1 - x) - ϑ₂ * x) / 2 / √(x * (1 - x))) (𝓝[<] 1) atBot := by
  have h1 : Tendsto (fun x : ℝ ↦ (ϑ₁ * (1 - x) - ϑ₂ * x) / 2) (𝓝[<] 1) (𝓝 (-ϑ₂ / 2)) := by
    have hc : Continuous fun x : ℝ ↦ (ϑ₁ * (1 - x) - ϑ₂ * x) / 2 := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ √(x * (1 - x))) (𝓝[<] 1) (𝓝[>] 0) := by
    have hc : Continuous fun x : ℝ ↦ √(x * (1 - x)) := by fun_prop
    refine tendsto_nhdsWithin_iff.2
      ⟨by simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using sqrt_pos_of_mem_Ioo hx
  simpa only [div_eq_mul_inv, Function.comp_def] using h1.neg_mul_atTop
    (div_neg_of_neg_of_pos (neg_neg_of_pos h) zero_lt_two) (tendsto_inv_nhdsGT_zero.comp h2)

private theorem exists_lt_abs_mutation {ϑ₁ ϑ₂ : ℝ} (h : 0 < ϑ₁ ∨ 0 < ϑ₂) (K : ℝ) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, K < |(ϑ₁ * (1 - x) - ϑ₂ * x) / 2 / √(x * (1 - x))| := by
  rcases h with h | h
  · obtain ⟨x, hx, hx'⟩ := (((tendsto_mutation_nhdsGT_zero h ϑ₂).eventually_gt_atTop K).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨x, hx', hx.trans_le (le_abs_self _)⟩
  · obtain ⟨x, hx, hx'⟩ := (((tendsto_mutation_nhdsLT_one ϑ₁ h).eventually_lt_atBot (-K)).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
    exact ⟨x, hx', (lt_neg.1 hx).trans_le (neg_le_abs _)⟩

end WrightFisher

/-- **Girsanov's theorem for bounded progressive drift.** Let
$(\Omega, \mathcal F, (\mathcal F_t)_{t \ge 0}, \mathbb P)$ be a filtered probability space and let
$B$ be a real $(\mathcal F_t)$-Brownian motion. This means the following.
* `hB`: the finite-dimensional laws of $B$ are those of Brownian motion, so $\mathbb P$ is a
  probability measure, $B_0 = 0$ almost surely and $B_t - B_s$ has law $\mathcal N(0, t - s)$ for
  $s \le t$. Almost every path of $B$ is continuous.
* `hBF`: $B$ is adapted.
* `hInd`: $B_t - B_s$ is independent of $\mathcal F_s$ for $s \le t$.

Let $\theta$ be progressively measurable (`hθ`) with $|\theta_s(\omega)| \le C$ for all $s$ and
$\omega$ (`hC`), and let $T > 0$ (`_hT`). Put
$$Z_t = \exp\Bigl(\int_0^t \theta \, dB - \frac12 \int_0^t \theta_s^2 \, ds\Bigr), \qquad
  W_t = B_t - \int_0^t \theta_s \, ds,$$
and let $\mathbb Q$ be the measure with density $Z_T$ with respect to $\mathbb P$. It is defined on
all of $\mathcal F$, and in particular on $\mathcal F_T$.

1. $Z$ is a martingale and $\mathbb Q$ is a probability measure. Under $\mathbb Q$ the process $W$
   is an $(\mathcal F_t)$-Brownian motion on $[0, T]$: it is adapted, $\mathbb Q$-almost surely
   $W_0 = 0$ and the path of $W$ is continuous, and for $0 \le s \le t \le T$ the increment
   $W_t - W_s$ is independent of $\mathcal F_s$ with law $\mathcal N(0, t - s)$. Moreover
   $$\mathbb E_{\mathbb Q}\bigl[e^{iu(W_t - W_s)} \bigm| \mathcal F_s\bigr] = e^{-u^2 (t - s) / 2}
     \qquad \mathbb Q\text{-almost surely}$$
   for every real $u$. For every $\omega$ one has $W_0 = B_0$, and the path of $W$ is continuous if
   the path of $B$ is.
2. *Genic selection in a Wright–Fisher diffusion.* For real $\alpha$ let $r$ be the quotient of the
   drift $\alpha x (1 - x)$ by the diffusion coefficient $\sqrt{x (1 - x)}$. Division by zero gives
   $0$ in Lean, so $r(0) = r(1) = 0$. For $x \in [0, 1]$ one has $r(x) = \alpha \sqrt{x (1 - x)}$
   and $|r(x)| \le |\alpha| / 2$. So for a progressively measurable process $X$ with values in
   $[0, 1]$, the process $\theta_s = r(X_s)$ is progressively measurable with
   $|\theta_s| \le |\alpha| / 2$, as part 1 requires.
3. *Two-way mutation.* For real $\vartheta_1, \vartheta_2$ let $q$ be the quotient of the drift
   $\frac12 (\vartheta_1 (1 - x) - \vartheta_2 x)$ by $\sqrt{x (1 - x)}$. If $\vartheta_1 > 0$, then
   $q(x) \to \infty$ as $x \downarrow 0$. If $\vartheta_2 > 0$, then $q(x) \to -\infty$ as
   $x \uparrow 1$. In both cases $|q|$ is unbounded on $(0, 1)$, so $\theta_s = q(X_s)$ need not
   satisfy the bound that part 1 requires.

The proof does not use $T > 0$. For $T = 0$ the density is $1$ almost surely, and there is only the
trivial increment $W_0 - W_0$ to consider.

Source: [A. Eberle, *Introduction to Stochastic Analysis* (Theorem 7.12, p. 134, and the example on
bounded drifts, p. 136)][eberle2025intro], for the shift and the density in part 1, in the setting
of the notes. The proof of Theorem 4.15 there, pp. 62–63, gives the formula for the conditional
characteristic function. These passages do not cover parts 2 and 3. -/
theorem IsBrownianReal.girsanov_of_abs_le (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hθ : IsProgressive F θ) {C : ℝ} (hC : ∀ s ω, |θ s ω| ≤ C) {T : ℝ≥0}
    (_hT : 0 < T) :
    let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦
      Real.exp (itoIntegral P F B θ t ω - (∫ s in (0 : ℝ)..t, θ s.toNNReal ω ^ 2) / 2)
    let Q : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω)
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - ∫ s in (0 : ℝ)..t, θ s.toNNReal ω
    (Martingale Z F P ∧ IsProbabilityMeasure Q ∧ Adapted F W ∧
      (∀ᵐ ω ∂Q, W 0 ω = 0 ∧ Continuous fun t ↦ W t ω) ∧
      (∀ s t, s ≤ t → t ≤ T →
        Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) Q ∧
        HasLaw (fun ω ↦ W t ω - W s ω) (gaussianReal 0 (t - s)) Q ∧
        ∀ u : ℝ, Q[fun ω ↦ cexp (I * u * (W t ω - W s ω)) | F s] =ᵐ[Q]
          fun _ ↦ (Real.exp (-(u ^ 2 * (t - s) / 2)) : ℂ)) ∧
      ∀ ω, W 0 ω = B 0 ω ∧ ((Continuous fun t ↦ B t ω) → Continuous fun t ↦ W t ω)) ∧
    (∀ α : ℝ, let r : ℝ → ℝ := fun x ↦ α * x * (1 - x) / √(x * (1 - x))
      (∀ x ∈ Set.Icc (0 : ℝ) 1, r x = α * √(x * (1 - x)) ∧ |r x| ≤ |α| / 2) ∧
      ∀ X : ℝ≥0 → Ω → ℝ, IsProgressive F X → (∀ s ω, X s ω ∈ Set.Icc (0 : ℝ) 1) →
        IsProgressive F (fun s ω ↦ r (X s ω)) ∧ ∀ s ω, |r (X s ω)| ≤ |α| / 2) ∧
    ∀ ϑ₁ ϑ₂ : ℝ, let q : ℝ → ℝ := fun x ↦ (ϑ₁ * (1 - x) - ϑ₂ * x) / 2 / √(x * (1 - x))
      (0 < ϑ₁ → Tendsto q (𝓝[>] 0) atTop) ∧ (0 < ϑ₂ → Tendsto q (𝓝[<] 1) atBot) ∧
      (0 < ϑ₁ ∨ 0 < ϑ₂ → ∀ K, ∃ x ∈ Set.Ioo (0 : ℝ) 1, K < |q x|) := by
  intro Z Q W
  have hpre := hB.toIsPreBrownianReal
  have hW0 (ω : Ω) : W 0 ω = B 0 ω := by simp [W]
  have hWc (ω : Ω) (h : Continuous fun t ↦ B t ω) : Continuous fun t ↦ W t ω := by
    have hθm : Measurable fun r : ℝ ↦ θ r.toNNReal ω :=
      (IsProgressive.measurable_toNNReal hθ).comp (measurable_id.prodMk measurable_const)
    exact h.sub ((intervalIntegral.continuous_primitive
      (intervalIntegrable_of_abs_le hθm fun r ↦ hC _ ω) 0).comp NNReal.continuous_coe)
  refine ⟨⟨martingale_density hpre hBF hInd hθ hC,
    isProbabilityMeasure_girsanovMeasure hpre hBF hInd hθ hC T, adapted_subDrift hBF hθ, ?_,
    fun s t hst htT ↦ ⟨indep_increment_girsanovMeasure hpre hBF hInd hθ hC hst htT,
      hasLaw_increment_girsanovMeasure hpre hBF hInd hθ hC hst htT,
      condExp_cexp_increment hpre hBF hInd hθ hC hst htT⟩, fun ω ↦ ⟨hW0 ω, hWc ω⟩⟩,
    fun α ↦ ?_, fun ϑ₁ ϑ₂ ↦ ⟨fun h ↦ tendsto_mutation_nhdsGT_zero h ϑ₂,
      fun h ↦ tendsto_mutation_nhdsLT_one ϑ₁ h, exists_lt_abs_mutation⟩⟩
  · refine (withDensity_absolutelyContinuous P _).ae_le ?_
    filter_upwards [hB.cont, hpre.eval_zero_ae_eq_zero] with ω hc h0
    exact ⟨(hW0 ω).trans h0, hWc ω hc⟩
  · intro r
    have hr (x : ℝ) : r x = α * √(x * (1 - x)) := mul_div_sqrt_eq α x
    have hr' (x : ℝ) : |r x| ≤ |α| / 2 := (hr x).symm ▸ abs_mul_sqrt_le α x
    have hrm : Measurable r := by fun_prop
    exact ⟨fun x _ ↦ ⟨hr x, hr' x⟩, fun X hX _ ↦ ⟨fun T ↦ hrm.comp (hX T), fun s ω ↦ hr' _⟩⟩

end ProbabilityTheory
