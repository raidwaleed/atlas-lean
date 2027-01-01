/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.WienerAtom
import MathlibExt.Analysis.Fourier.AddCircle.CesaroMean
import MathlibExt.Analysis.Fourier.AddCircle.RiemannLebesgue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circular variance and Fourier tests

On the circle of circumference `2π` the squared distance to zero agrees with `t²` on
`[-π, π]`. We compute its mean and the norms of its nonconstant Fourier coefficients.
After translating and integrating against a probability measure, we bound its Fourier
coefficients by multiples of the average loss minus the minimum.

We use `AddCircle.norm_coe_eq_abs_iff` on a centered period, `fourierCoeffOn_of_hasDerivAt`
for integration by parts and `fourierCoeffMeasure` from `MathlibExt.Analysis.WienerAtom`
with the index reversed. `AddCircle.fourier_integral_convolution` computes the translated
coefficient, and `norm_fourierCoeff_le_integral_norm` bounds it after subtracting the
minimum. For the limit criterion, `span_fourier_closure_eq_top` extends
convergence to all continuous tests. In the other direction,
`Equicontinuous.tendsto_uniformFun_iff_pi` gives uniformity in the moving center.
-/

open Set Filter MeasureTheory
open AddCircle (haarAddCircle integral_haarAddCircle)
open scoped Topology Real ComplexConjugate

noncomputable section

namespace MathlibExt

open Analysis.WienerAtomWanted.Analysis (fourierCoeffMeasure)

local notation "Torus" => AddCircle (2 * π)
local notation "haar" => (haarAddCircle : Measure Torus)
local instance periodPos : Fact (0 < 2 * π) := ⟨by positivity⟩

private theorem norm_sq_rep {t : ℝ} (ht : t ∈ Set.uIcc (-π) π) :
    ‖(t : Torus)‖ ^ 2 = t ^ 2 := by
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at ht
  rw [(AddCircle.norm_coe_eq_abs_iff _ (by positivity : 2 * π ≠ 0)).mpr, sq_abs]
  rw [abs_of_pos (by positivity : 0 < 2 * π), mul_div_cancel_left₀ _ two_ne_zero]
  exact abs_le.mpr ht

private theorem integral_norm_sq : (∫ x : Torus, ‖x‖ ^ 2 ∂haar) = π ^ 2 / 3 := by
  have he : (∫ t in -π..π, ‖(t : Torus)‖ ^ 2) = ∫ t in -π..π, t ^ 2 :=
    intervalIntegral.integral_congr fun _ ht => norm_sq_rep ht
  rw [integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) (-π) (fun x => ‖x‖ ^ 2),
    show -π + 2 * π = π by ring, he, integral_pow, smul_eq_mul]
  have hp := Real.pi_ne_zero
  push_cast
  field_simp
  ring

-- Only the modulus of the endpoint phase matters. The first derivative has a jump of 4π.
private theorem norm_quadratic_coeff {k : ℤ} (hk : k ≠ 0) :
    ‖AddCircle.fourierCoeff (fun x : Torus => (↑(‖x‖ ^ 2) : ℂ)) k‖ = 2 / (k : ℝ) ^ 2 := by
  have hab : -π < π := by linarith [Real.pi_pos]
  have he : AddCircle.fourierCoeff (fun x : Torus => (↑(‖x‖ ^ 2) : ℂ)) k =
      AddCircle.fourierCoeffOn hab (fun x => (x : ℂ) ^ 2) k := by
    rw [fourierCoeff_eq_intervalIntegral _ _ (-π), fourierCoeffOn_eq_integral,
      show -π + 2 * π = π by ring, show π - -π = 2 * π by ring]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [norm_sq_rep ht, Complex.ofReal_pow]
  have hc : AddCircle.fourierCoeffOn hab (fun _ => (2 : ℂ)) k = 0 := by
    rw [fourierCoeffOn_of_hasDerivAt hab hk (f' := fun _ => 0)
      (fun t _ => hasDerivAt_const t (2 : ℂ)) intervalIntegrable_const]
    simp [fourierCoeffOn_eq_integral]
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  rw [he, fourierCoeffOn_of_hasDerivAt hab hk (f' := fun x => 2 * (x : ℂ))
    (fun t _ => by simpa using! (hd t).pow 2)
    ((continuous_const.mul Complex.continuous_ofReal).intervalIntegrable _ _),
    fourierCoeffOn_of_hasDerivAt hab hk (f' := fun _ => 2)
      (fun t _ => by simpa using (hd t).const_mul 2) intervalIntegrable_const, hc]
  have hz : ((π : ℂ) ^ 2 - ((-π : ℝ) : ℂ) ^ 2) = 0 := by push_cast; ring
  have hp : 2 * (π : ℂ) - 2 * ((-π : ℝ) : ℂ) = 4 * π := by push_cast; ring
  rw [hz, hp, mul_zero, mul_zero, sub_zero, zero_sub, ← Complex.ofReal_sub]
  simp only [norm_mul, norm_neg, norm_div, norm_one, fourier_apply, Circle.norm_coe,
    Complex.norm_I, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat, abs_of_pos Real.pi_pos, abs_of_pos (sub_pos.mpr hab)]
  have hπ := Real.pi_ne_zero
  have hn : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [← sq_abs (k : ℝ)]
  field_simp
  ring

private def loss (μ : Measure Torus) (c : Torus) := ∫ x, dist x c ^ 2 ∂μ

private def leastLoss (μ : Measure Torus) := ⨅ c : ℝ, loss μ c

private theorem distance_integrable (μ : Measure Torus) [IsProbabilityMeasure μ] (c : Torus) :
    Integrable (fun x => dist x c ^ 2) μ :=
  (continuous_id.dist continuous_const |>.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem loss_lipschitz (μ : Measure Torus) [IsProbabilityMeasure μ] :
    LipschitzWith ⟨2 * π, by positivity⟩ (loss μ) := by
  have hd (x y : Torus) : dist x y ≤ π := by
    rw [dist_eq_norm]
    simpa only [abs_of_pos (by positivity : 0 < 2 * π), show 2 * π / 2 = π by ring]
      using AddCircle.norm_le_half_period (2 * π) (x := x - y) (by positivity)
  apply LipschitzWith.of_dist_le_mul
  intro c d
  change dist (loss μ c) (loss μ d) ≤ 2 * π * dist c d
  rw [dist_eq_norm, loss, loss, ← integral_sub (distance_integrable μ c) (distance_integrable μ d)]
  have h (x : Torus) : ‖dist x c ^ 2 - dist x d ^ 2‖ ≤ 2 * π * dist c d := by
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg),
      dist_comm x c, dist_comm x d]
    exact mul_le_mul (by linarith [hd c x, hd d x]) (abs_dist_sub_le c d x)
      (abs_nonneg _) (by positivity)
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => dist x c ^ 2 - dist x d ^ 2) (Filter.Eventually.of_forall h)

private theorem loss_min (μ : Measure Torus) [IsProbabilityMeasure μ] :
    IsLeast (range fun c : ℝ => loss μ c) (leastLoss μ) := by
  have hr : range (fun c : ℝ => loss μ c) = range (loss μ) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨r, rfl⟩
  change IsLeast (range fun c : ℝ => loss μ c) (sInf (range fun c : ℝ => loss μ c))
  rw [hr]
  obtain ⟨y, hy⟩ := (isCompact_range (loss_lipschitz μ).continuous).exists_isLeast
    (range_nonempty _)
  rwa [hy.csInf_eq]

private theorem loss_ge_min (μ : Measure Torus) [IsProbabilityMeasure μ] (x : Torus) :
    leastLoss μ ≤ loss μ x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (loss_min μ).2 ⟨r, rfl⟩

private theorem loss_haar (c : Torus) : loss haar c = π ^ 2 / 3 := by
  simp only [loss, dist_eq_norm]
  exact (integral_sub_right_eq_self (μ := haar) (fun x => ‖x‖ ^ 2) c).trans integral_norm_sq

private theorem mean_loss (μ : Measure Torus) [IsProbabilityMeasure μ] :
    (∫ c, loss μ c ∂haar) = π ^ 2 / 3 := by
  have hi : Integrable (Function.uncurry fun c x : Torus => dist x c ^ 2) (Measure.prod haar μ) :=
    (continuous_snd.dist continuous_fst |>.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold loss
  rw [integral_integral_swap hi]
  have he (x : Torus) : (∫ c, dist x c ^ 2 ∂haar) = π ^ 2 / 3 := by
    simp_rw [dist_comm x]
    exact loss_haar x
  simp_rw [he]
  simp

private theorem loss_integrable (μ : Measure Torus) [IsProbabilityMeasure μ] :
    Integrable (loss μ) haar :=
  (loss_lipschitz μ).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Average squared distance over circular centers.** For a Borel probability measure on
`ℝ/(2πℤ)`, the mean squared shortest-arc distance from a real center is continuous and
`2π`-periodic. Its average over one period is `π²/3`, so its attained minimum is at most
`π²/3`.

Source: derived here. -/
public theorem average_squared_distance_circle (μ : Measure Torus) [IsProbabilityMeasure μ] :
    let f := fun c : ℝ => ∫ x, dist x (c : Torus) ^ 2 ∂μ
    Continuous f ∧ Function.Periodic f (2 * π) ∧ IsLeast (range f) (⨅ c, f c) ∧
      (∫ c in (0 : ℝ)..2 * π, f c) / (2 * π) = π ^ 2 / 3 ∧ (⨅ c, f c) ≤ π ^ 2 / 3 := by
  refine ⟨(loss_lipschitz μ).continuous.comp (AddCircle.continuous_mk' _),
    fun c => congrArg (loss μ) (AddCircle.coe_add_period _ c), loss_min μ, ?_, ?_⟩
  · have h := mean_loss μ
    rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0 (loss μ),
      zero_add, smul_eq_mul, ← div_eq_inv_mul] at h
    exact h
  · have h := integral_mono (integrable_const (leastLoss μ)) (loss_integrable μ)
      (loss_ge_min μ)
    simpa only [integral_const, probReal_univ, one_smul, mean_loss] using! h

private theorem loss_coeff (μ : Measure Torus) [IsProbabilityMeasure μ] (k : ℤ) :
    AddCircle.fourierCoeff (fun c => (loss μ c : ℂ)) k =
      AddCircle.fourierCoeff (fun c : Torus => (↑(‖c‖ ^ 2) : ℂ)) (-k) * fourierCoeffMeasure μ (-k) := by
  have hi : Integrable (Function.uncurry fun c x : Torus =>
      AddCircle.fourier (-k) c * (↑(dist x c ^ 2) : ℂ)) (Measure.prod haar μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact ((AddCircle.fourier (-k)).continuous.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp ((continuous_snd.dist continuous_fst).pow 2))
  conv_lhs => simp only [AddCircle.fourierCoeff, smul_eq_mul, loss, ← integral_complex_ofReal,
    ← integral_const_mul]
  rw [integral_integral_swap hi, fourierCoeffMeasure, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simpa only [dist_eq_norm, smul_eq_mul] using
    AddCircle.fourier_integral_convolution (fun c : Torus => (↑(‖c‖ ^ 2) : ℂ)) (-k) x

open Analysis.Fourier.AddCircle.RiemannLebesgue in
private theorem coeff_excess (μ : Measure Torus) [IsProbabilityMeasure μ] {k : ℤ} (hk : k ≠ 0) :
    ‖AddCircle.fourierCoeff (fun c => (loss μ c : ℂ)) k‖ ≤ π ^ 2 / 3 - leastLoss μ := by
  let g := fun c => (↑(loss μ c - leastLoss μ) : ℂ)
  let b := fun _ : Torus => (leastLoss μ : ℂ)
  have hg : Integrable g haar := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact Complex.continuous_ofReal.comp ((loss_lipschitz μ).continuous.sub continuous_const)
  have hb : Integrable b haar := integrable_const _
  have he : (fun c => (loss μ c : ℂ)) = g + b := by
    ext c
    simp [g, b]
  rw [he, fourierCoeff.add hg hb, Pi.add_apply]
  have hz : AddCircle.fourierCoeff b k = 0 := by
    unfold b
    rw [fourierCoeff_const, Pi.single_eq_of_ne hk]
  rw [hz, add_zero]
  refine (norm_fourierCoeff_le_integral_norm k).trans_eq ?_
  have hn (c : Torus) : ‖g c‖ = loss μ c - leastLoss μ := by
    unfold g
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (loss_ge_min μ c))]
  simp_rw [hn]
  rw [integral_sub (loss_integrable μ) (integrable_const _), mean_loss,
    integral_const, probReal_univ, one_smul]

private theorem coeff_symm (μ : Measure Torus) (k : ℤ) :
    ‖fourierCoeffMeasure μ (-k)‖ = ‖fourierCoeffMeasure μ k‖ := by
  unfold fourierCoeffMeasure
  simp_rw [fourier_neg]
  rw [integral_conj, RCLike.norm_conj]

private theorem coeff_bound (μ : Measure Torus) [IsProbabilityMeasure μ] {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeffMeasure μ (-k)‖ ≤ (k : ℝ) ^ 2 / 2 * (π ^ 2 / 3 - leastLoss μ) := by
  have h := coeff_excess μ hk
  rw [loss_coeff, norm_mul, norm_quadratic_coeff (neg_ne_zero.mpr hk),
    Int.cast_neg, neg_sq, mul_comm] at h
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [← div_le_iff₀' (by positivity : 0 < (k : ℝ) ^ 2 / 2), div_eq_mul_inv, inv_div]
  exact h

/-- **Fourier coefficients and the circular variance deficit.** The mean squared circular
distance to a real center is continuous and `2π`-periodic with attained minimum `m`.
Write `a k` for the integral of `exp(-ikθ)` against a Borel probability measure on the
circle, using `fourierCoeffMeasure` at index `-k`. Opposite indices have equal modulus,
and for `k ≠ 0` the modulus is at most `(k²/2)(π²/3 − m)`.

Source: derived here. -/
public theorem fourier_norm_le_circle_variance_deficit (μ : Measure Torus)
    [IsProbabilityMeasure μ] :
    let f := fun c : ℝ => ∫ x, dist x (c : Torus) ^ 2 ∂μ
    let a := fun k : ℤ => fourierCoeffMeasure μ (-k)
    Continuous f ∧ Function.Periodic f (2 * π) ∧ IsLeast (range f) (⨅ c, f c) ∧
      ∀ k : ℤ, ‖a (-k)‖ = ‖a k‖ ∧ (k ≠ 0 →
        ‖a k‖ ≤ (k : ℝ) ^ 2 / 2 * (π ^ 2 / 3 - ⨅ c, f c)) := by
  obtain ⟨hc, hp, hm, _⟩ := average_squared_distance_circle μ
  exact ⟨hc, hp, hm, fun k => ⟨coeff_symm μ (-k), fun hk => coeff_bound μ hk⟩⟩

private theorem test_integrable (μ : Measure Torus) [IsProbabilityMeasure μ]
    (f : C(Torus, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_lipschitz (μ : Measure Torus) [IsProbabilityMeasure μ] :
    LipschitzWith 1 (fun f : C(Torus, ℂ) => ∫ x, f x ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, ← integral_sub (test_integrable μ f) (test_integrable μ g)]
  have h (x : Torus) : ‖f x - g x‖ ≤ dist f g := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - g x)
    (Filter.Eventually.of_forall h)

variable {μ : ℕ → Measure Torus} [∀ n, IsProbabilityMeasure (μ n)]

private theorem tendsto_character
    (hm : Tendsto (fun n => leastLoss (μ n)) atTop (𝓝 (π ^ 2 / 3))) (k : ℤ) :
    Tendsto (fun n => ∫ x, AddCircle.fourier k x ∂μ n) atTop (𝓝 (∫ x, AddCircle.fourier k x ∂haar)) := by
  by_cases hk : k = 0
  · subst k
    simp
  rw [AddCircle.integral_fourier, ite_eq_right hk, tendsto_zero_iff_norm_tendsto_zero]
  have h (n : ℕ) : ‖∫ x, AddCircle.fourier k x ∂μ n‖ ≤
      (k : ℝ) ^ 2 / 2 * (π ^ 2 / 3 - leastLoss (μ n)) := by
    change ‖fourierCoeffMeasure (μ n) k‖ ≤ _
    rw [← coeff_symm (μ n) k]
    exact ((fourier_norm_le_circle_variance_deficit (μ n)).2.2.2 k).2 hk
  refine squeeze_zero (fun _ => norm_nonneg _) h ?_
  have ht : Tendsto (fun n => π ^ 2 / 3 - leastLoss (μ n)) atTop
      (𝓝 (π ^ 2 / 3 - π ^ 2 / 3)) := tendsto_const_nhds.sub hm
  rw [sub_self] at ht
  simpa only [mul_zero] using ht.const_mul ((k : ℝ) ^ 2 / 2)

private theorem tendsto_tests
    (hm : Tendsto (fun n => leastLoss (μ n)) atTop (𝓝 (π ^ 2 / 3))) (f : C(Torus, ℂ)) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂haar)) := by
  have he := (LipschitzWith.uniformEquicontinuous _ _ fun n =>
    integral_lipschitz (μ n)).equicontinuous
  have hc := he.isClosed_setOfPred_tendsto (l := atTop) (integral_lipschitz haar).continuous
  have hs : (↑(Submodule.span ℂ (range (@AddCircle.fourier (2 * π)))) : Set C(Torus, ℂ)) ⊆
      {g | Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 (∫ x, g x ∂haar))} := by
    intro g hg
    change Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 (∫ x, g x ∂haar))
    change g ∈ Submodule.span ℂ (range (@AddCircle.fourier (2 * π))) at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      exact tendsto_character hm k
    | zero => simp
    | add g h _ _ hg hh =>
      simp only [ContinuousMap.add_apply, integral_add (test_integrable _ _) (test_integrable _ _)]
      exact hg.add hh
    | smul a g _ hg =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
      exact hg.const_mul a
  apply closure_minimal hs hc
  rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
  exact Submodule.mem_top

private theorem tendsto_leastLoss
    (ht : ∀ f : C(Torus, ℂ), Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂haar))) :
    Tendsto (fun n => leastLoss (μ n)) atTop (𝓝 (π ^ 2 / 3)) := by
  let F := fun n => loss (μ n)
  have hp : Tendsto F atTop (𝓝 (fun _ => π ^ 2 / 3)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    let f : C(Torus, ℂ) := ⟨fun x => ↑(dist x c ^ 2),
      Complex.continuous_ofReal.comp ((continuous_id.dist continuous_const).pow 2)⟩
    have h := ht f
    change Tendsto (fun n => ∫ x, (↑(dist x c ^ 2) : ℂ) ∂μ n) atTop
      (𝓝 (∫ x, (↑(dist x c ^ 2) : ℂ) ∂haar)) at h
    simp_rw [integral_complex_ofReal] at h
    have hr := (Complex.continuous_re.tendsto _).comp h
    change Tendsto (fun n => loss (μ n) c) atTop (𝓝 (π ^ 2 / 3))
    rw [← loss_haar c]
    simpa only [Function.comp_def, Complex.ofReal_re, loss] using hr
  have he : Equicontinuous F :=
    (LipschitzWith.uniformEquicontinuous _ _ (fun n => loss_lipschitz (μ n))).equicontinuous
  have hu : TendstoUniformly F (fun _ => π ^ 2 / 3) atTop :=
    UniformFun.tendsto_iff_tendstoUniformly.mp ((he.tendsto_uniformFun_iff_pi _ _).mpr hp)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn
  obtain ⟨c, hc⟩ := (loss_min (μ n)).1
  rw [← hc, dist_comm]
  exact hn c

private theorem haar_period (f : C(Torus, ℂ)) :
    (∫ x, f x ∂haar) = (∫ t in (0 : ℝ)..2 * π, f (t : Torus)) / ((2 * π : ℝ) : ℂ) := by
  rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0 f,
    zero_add, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- **Circular variance approaches its upper bound exactly at weak convergence to Haar.**
For a sequence of Borel probability measures on the circle of circumference `2π`, the
least mean squared circular distances tend to `π²/3` if and only if the integral of every
continuous complex test tends to its normalized integral over one period. In particular,
the criterion applies to sequences of angle laws of unit vectors for a unitary operator.

Source: derived here. -/
public theorem circular_variance_limit_iff_haar (μ : ℕ → Measure Torus)
    [∀ n, IsProbabilityMeasure (μ n)] :
    let m := fun n => ⨅ c : ℝ, ∫ x, dist x (c : Torus) ^ 2 ∂μ n
    Tendsto m atTop (𝓝 (π ^ 2 / 3)) ↔
      ∀ f : C(Torus, ℂ), Tendsto (fun n => ∫ x, f x ∂μ n) atTop
        (𝓝 ((∫ t in (0 : ℝ)..2 * π, f (t : Torus)) / ((2 * π : ℝ) : ℂ))) := by
  simp_rw [← haar_period]
  exact ⟨tendsto_tests, tendsto_leastLoss⟩

end MathlibExt
