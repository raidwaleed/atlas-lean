/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.DensityTruncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison with a compactly supported adjoint test

First compare truncated densities by integrating a continuous scalar correction.
The error involving the gradient of the weight admits a bound using just its
uniform norm bound. This leaves a correction continuous in time by dominated
convergence on the fixed compact spatial set. A uniform local mass bound then
lets the truncation scale tend to infinity in the iterated integral.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

variable {D : Set E} {a b L M r : ℝ} {ζ F : E → ℝ}
  {u q W m : ℝ → E → ℝ} {V : ℝ → E → E}

/-- A test weight satisfying the adjoint inequality on `D` at interior times.
The source `F` is continuous on the plane and in `[0,M]` on `D`, as is the
gradient norm there at interior times. The reaction coefficient is separately
continuous on the time piece and the plane, and between zero and `L` on `D`. -/
public structure AdjointTest (D : Set E) (a b L M : ℝ) (ζ F : E → ℝ)
    (V : ℝ → E → E) (q W m : ℝ → E → ℝ) : Prop where
  weight : TestWeight D a b M ζ W m
  source : Continuous F
  sourceBound : ∀ x ∈ D, F x ∈ Icc (0 : ℝ) M
  time : ∀ x, ContinuousOn (fun t ↦ q t x) (Icc a b)
  space : ∀ s ∈ Icc a b, Continuous (q s)
  loss : ∀ s ∈ Icc a b, ∀ x ∈ D, q s x ∈ Icc (0 : ℝ) L
  grad : ∀ s ∈ Ioo a b, ∀ x ∈ D, ‖gradient (W s) x‖ ≤ M
  adjoint : ∀ s ∈ Ioo a b, ∀ x ∈ D,
    -F x ≤ m s x + Δ (W s) x + inner ℝ (gradient (W s) x) (V s x)

private noncomputable def cost (L M r z f q w : ℝ) : ℝ :=
  capDensity r z * (f + q * w) + (capDensity r z - z * capSlope r z) * (M * L + L ^ 2 * M)

private lemma cost_bounds {z f c w : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hz : 0 ≤ z) (hf : f ∈ Icc (0 : ℝ) M) (hc : c ∈ Icc (0 : ℝ) L)
    (hw : w ∈ Icc (0 : ℝ) M) :
    0 ≤ cost L M r z f c w ∧ cost L M r z f c w ≤
      capDensity r z * (M + L * M + (M * L + L ^ 2 * M)) := by
  obtain ⟨hg, _, hd, _, h⟩ := cap_bounds hr hz
  have hi := sub_nonneg.mpr h
  have hj := add_nonneg hf.1 (mul_nonneg hc.1 hw.1)
  unfold cost
  refine ⟨by positivity, ?_⟩
  rw [mul_add (capDensity r z) (M + L * M)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hf.2 (mul_le_mul hc.2 hw.2 hw.1 hL)) hg)
    (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hz hd)) (by positivity))

private lemma cost_sufficient (hr : 0 ≤ r)
    (hu : Evolution D a b L u V q) (hw : AdjointTest D a b L M ζ F V q W m)
    (s : ℝ) (ht : s ∈ Ioo a b) (x : E) (hx : x ∈ D) :
    0 ≤ capDensity r (u s x) * (m s x + Δ (W s) x) +
      u s x * capSlope r (u s x) * (inner ℝ (gradient (W s) x) (V s x) - q s x * W s x) -
      (capDensity r (u s x) - u s x * capSlope r (u s x)) * L ^ 2 * W s x +
      cost L M r (u s x) (F x) (q s x) (W s x) := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hg, _, _, _, h⟩ := cap_bounds hr (hu.nonneg s ht' x)
  obtain ⟨hp, hb, _⟩ := hw.weight.bounds s ht' x hx
  have hi := ((le_abs_self _).trans (abs_real_inner_le_norm (gradient (W s) x) (V s x))).trans
    (mul_le_mul (hw.grad s ht x hx) ((hu.coeff s ht).speed x hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hw.grad s ht x hx)))
  have ha := mul_le_mul_of_nonneg_left (hw.adjoint s ht x hx) hg
  have he := sub_nonneg.mpr h
  unfold cost
  linarith only [ha, mul_le_mul_of_nonneg_left hi he,
    mul_le_mul_of_nonneg_left hb (mul_nonneg he (sq_nonneg L)),
    mul_nonneg he (mul_nonneg (hw.loss s ht' x hx).1 hp)]

private lemma cost_space (hr : 0 ≤ r) (hu : Evolution D a b L u V q)
    (hw : AdjointTest D a b L M ζ F V q W m) (s : ℝ) (ht : s ∈ Icc a b) :
    Continuous (fun x ↦ cost L M r (u s x) (F x) (q s x) (W s x)) := by
  have h := (hu.space s ht).continuous
  have hc := hw.space s ht
  have hw' := (hw.weight.space s ht).continuous
  have hf := hw.source
  have hp (x) : 1 + r * u s x ≠ 0 := by have := hu.nonneg s ht x; positivity
  unfold cost capDensity capSlope
  fun_prop (disch := first | exact hp | exact fun x ↦ pow_ne_zero _ (hp x))

private lemma cost_integral_continuous (hD : IsCompact D) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hr : 0 < r) (hu : Evolution D a b L u V q) (hw : AdjointTest D a b L M ζ F V q W m) :
    ContinuousOn (fun s ↦ ∫ x in D, cost L M r (u s x) (F x) (q s x) (W s x)) (Icc a b) := by
  let K := M + L * M + (M * L + L ^ 2 * M)
  have hk : 0 ≤ K := by unfold K; positivity
  apply continuousOn_of_dominated (bound := fun _ ↦ r⁻¹ * K)
    (fun s ht ↦ (cost_space hr.le hu hw s ht).aestronglyMeasurable)
    _ (integrableOn_const hD.measure_lt_top.ne)
  · apply Eventually.of_forall
    intro x
    have h := hu.time x
    have hw' := hw.weight.time x
    have hq := hw.time x
    have hp (s) (ht : s ∈ Icc a b) : 1 + r * u s x ≠ 0 := by
      have := hu.nonneg s ht x
      positivity
    have hd : ContinuousOn (fun t ↦ 1 + r * u t x) (Icc a b) :=
      continuousOn_const.add (continuousOn_const.mul h)
    have hg := h.div hd hp
    have hs : ContinuousOn (fun t ↦ capSlope r (u t x)) (Icc a b) :=
      continuousOn_const.div (hd.pow 2) (fun t ht ↦ pow_ne_zero _ (hp t ht))
    exact (hg.mul (continuousOn_const.add (hq.mul hw'))).add
      ((hg.sub (h.mul hs)).mul continuousOn_const)
  intro s ht
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  obtain ⟨h₀, h₁, _⟩ := hw.weight.bounds s ht x hx
  have hp := hu.nonneg s ht x
  obtain ⟨hn, hb⟩ := cost_bounds hr.le hL hM hp (hw.sourceBound x hx) (hw.loss s ht x hx)
    ⟨h₀, h₁⟩
  rw [Real.norm_of_nonneg hn]
  exact hb.trans (mul_le_mul_of_nonneg_right (cap_le_inv hr hp) hk)

private lemma primitive (hab : a ≤ b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) ∧
    ∀ t ∈ Ioo a b, HasDerivAt (fun v ↦ ∫ s in a..v, f s) (f t) t := by
  constructor
  · rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hab]
      exact hc.integrableOn_Icc)
  intro t ht
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma cap_integrable (hD : IsCompact D) (hr : 0 ≤ r)
    {f w : E → ℝ} (hc : Continuous f) (hp : ∀ x, 0 ≤ f x) (hw : Continuous w) :
    IntegrableOn (fun x ↦ capDensity r (f x) * w x) D := by
  have hg : Continuous (fun x ↦ capDensity r (f x)) :=
    hc.div (continuous_const.add (continuous_const.mul hc)) fun x ↦ by
      have := hp x
      change 1 + r * f x ≠ 0
      positivity
  exact (hg.mul hw).continuousOn.integrableOn_compact hD

private lemma compare_cap (hD : IsCompact D) (hvol : 0 < volume.real D) (hab : a ≤ b)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hr : 0 < r) (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0)
    (hu : Evolution D a b L u V q) (hw : AdjointTest D a b L M ζ F V q W m) :
    (∫ x in D, capDensity r (u a x) * W a x) ≤ (∫ x in D, capDensity r (u b x) * W b x) +
      ∫ s in Ioc a b, ∫ x in D, cost L M r (u s x) (F x) (q s x) (W s x) := by
  let e := fun s x ↦ cost L M r (u s x) (F x) (q s x) (W s x)
  let f s := ∫ x in D, e s x
  have hc : ContinuousOn f (Icc a b) := cost_integral_continuous hD hL hM hr hu hw
  have hv : ContinuousOn (fun s ↦ f s / volume.real D) (Icc a b) := hc.div_const _
  obtain ⟨hp, hd⟩ := primitive hab hv
  have hn (s) (ht : s ∈ Ioo a b) : 0 ≤ f s / volume.real D := by
    have ht' := Ioo_subset_Icc_self ht
    apply div_nonneg _ hvol.le
    apply setIntegral_nonneg hD.measurableSet
    intro x hx
    obtain ⟨h₀, h₁, _⟩ := hw.weight.bounds s ht' x hx
    exact (cost_bounds hr.le hL hM (hu.nonneg s ht' x) (hw.sourceBound x hx)
      (hw.loss s ht' x hx) ⟨h₀, h₁⟩).1
  have hi (s) (_ : s ∈ Ioo a b) : volume.real D * (f s / volume.real D) = ∫ x in D, e s x :=
    mul_div_cancel₀ (f s) hvol.ne'
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have h := cap_comparison (e := e) hD hL hM hr hζ hs hu hw.weight hp hd hn
    (fun s ht ↦ cost_space hr.le hu hw s (Ioo_subset_Icc_self ht)) hi
    (cost_sufficient hr.le hu hw) ha hb hab
  have hb' := cap_integrable hD hr.le (hu.space b hb).continuous (hu.nonneg b hb)
    (hw.weight.space b hb).continuous
  simp only [intervalIntegral.integral_same, add_zero] at h
  rw [integral_add hb' (integrableOn_const hD.measure_lt_top.ne), setIntegral_const,
    smul_eq_mul, intervalIntegral.integral_div, mul_div_cancel₀ _ hvol.ne',
    intervalIntegral.integral_of_le hab] at h
  exact h

/-- On a compact set the integrals of a continuous nonnegative density times a
continuous weight are recovered as the reciprocal truncation scale tends to zero
through positive values. -/
public lemma cap_integral_limit (hD : IsCompact D) {f w : E → ℝ} (hc : Continuous f)
    (hp : ∀ x, 0 ≤ f x) (hw : Continuous w) :
    Tendsto (fun r ↦ ∫ x in D, capDensity r (f x) * w x) (𝓝[>] 0)
      (𝓝 (∫ x in D, f x * w x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x * w x‖)
    _ _ ((hc.mul hw).norm.continuousOn.integrableOn_compact hD)
  · apply Eventually.of_forall
    intro x
    have h : ContinuousAt (fun r ↦ capDensity r (f x) * w x) 0 := by
      unfold capDensity
      fun_prop (disch := norm_num)
    simpa [capDensity] using h.continuousWithinAt (s := Ioi 0) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (cap_integrable hD (mem_Ioi.mp hr).le hc hp hw).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply Eventually.of_forall
    intro x
    obtain ⟨h₀, h₁, _⟩ := cap_bounds (mem_Ioi.mp hr).le (hp x)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h₀, Real.norm_of_nonneg (hp x)]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

private lemma integral_limit {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {K : ℝ}
    (hm : ∀ r, 0 < r → AEStronglyMeasurable (f r) (volume.restrict (Ioc a b)))
    (hb : ∀ r, 0 < r → ∀ s ∈ Ioc a b, ‖f r s‖ ≤ K)
    (hl : ∀ s ∈ Ioc a b, Tendsto (fun r ↦ f r s) (𝓝[>] 0) (𝓝 (g s))) :
    IntegrableOn g (Ioc a b) ∧
    Tendsto (fun r ↦ ∫ s in Ioc a b, f r s) (𝓝[>] 0) (𝓝 (∫ s in Ioc a b, g s)) := by
  have hK : IntegrableOn (fun _ ↦ K) (Ioc a b) := integrableOn_const isCompact_Icc.measure_lt_top.ne
    |>.mono_set Ioc_subset_Icc_self
  have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))
  constructor
  · refine hK.mono' (aestronglyMeasurable_of_tendsto_ae (𝓝[>] 0)
      (f := fun r ↦ if 0 < r then f r else 0) ?_ ?_) ?_
    · intro r
      split_ifs with h
      · exact hm r h
      · exact aestronglyMeasurable_const
    · filter_upwards [ha] with s hs
      apply (hl s hs).congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [ite_eq_left (mem_Ioi.mp hr)]
    filter_upwards [ha] with s hs
    exact le_of_tendsto (hl s hs).norm
      (mem_of_superset self_mem_nhdsWithin fun r hr ↦ hb r hr s hs)
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (mem_of_superset self_mem_nhdsWithin fun r hr ↦ hm r hr)
      (mem_of_superset self_mem_nhdsWithin fun r hr ↦ ha.mono fun s hs ↦ hb r hr s hs)
      hK (ha.mono hl)

/-- An iterated dominated limit on a compact spatial set and `(a,b]`. Assume
the spatial slices of `u` are continuous with integrals bounded above by `B`.
For each positive parameter the integrands have continuous spatial slices,
almost everywhere strongly measurable slice integrals in time, and norms
at most `K * u` on the cylinder for `K ≥ 0`. Pointwise convergence there
as the parameter decreases to zero gives time integrability of the limiting
spatial integral and convergence of the iterated integrals. -/
public theorem slice_integral_limit (hD : IsCompact D) {B K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ t ∈ Ioc a b, Continuous (u t)) (hm : ∀ t ∈ Ioc a b, (∫ x in D, u t x) ≤ B)
    {f : ℝ → ℝ → E → ℝ} {g : ℝ → E → ℝ}
    (hc : ∀ r, 0 < r → ∀ t ∈ Ioc a b, Continuous (f r t))
    (ht : ∀ r, 0 < r → AEStronglyMeasurable (fun t ↦ ∫ x in D, f r t x)
      (volume.restrict (Ioc a b)))
    (hb : ∀ r, 0 < r → ∀ t ∈ Ioc a b, ∀ x ∈ D, ‖f r t x‖ ≤ K * u t x)
    (hl : ∀ t ∈ Ioc a b, ∀ x ∈ D, Tendsto (fun r ↦ f r t x) (𝓝[>] 0) (𝓝 (g t x))) :
    IntegrableOn (fun t ↦ ∫ x in D, g t x) (Ioc a b) ∧
    Tendsto (fun r ↦ ∫ t in Ioc a b, ∫ x in D, f r t x) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc a b, ∫ x in D, g t x)) := by
  apply integral_limit (K := K * B) ht
  · intro r hr t h
    apply (norm_integral_le_integral_norm _).trans
    apply (setIntegral_mono_on ((hc r hr t h).norm.continuousOn.integrableOn_compact hD)
      (((hu t h).continuousOn.integrableOn_compact hD).const_mul K)
      hD.measurableSet (hb r hr t h)).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hm t h) hK
  intro t h
  have ha := ae_restrict_mem (μ := volume) hD.measurableSet
  exact tendsto_integral_filter_of_dominated_convergence (fun x ↦ K * u t x)
    (mem_of_superset self_mem_nhdsWithin fun r hr ↦ (hc r hr t h).aestronglyMeasurable)
    (mem_of_superset self_mem_nhdsWithin fun r hr ↦ ha.mono (hb r hr t h))
    (((hu t h).continuousOn.integrableOn_compact hD).const_mul K) (ha.mono (hl t h))

/-- Endpoint comparison for `a ≤ b` under a uniform local mass bound on `(a,b]`.
Assume a compact set of positive area, a supported profile and an evolution with
bound `L ≥ 0`, and an adjoint test with bound `M ≥ 0`. The integral of the density
times the weight at the start is at most the corresponding final integral plus
the integrated source and reaction costs, whose spatial integral is time integrable. -/
public theorem adjoint_comparison (hD : IsCompact D) (hvol : 0 < volume.real D)
    (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M) (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0)
    (hu : Evolution D a b L u V q) (hw : AdjointTest D a b L M ζ F V q W m)
    {B : ℝ} (hm : ∀ t ∈ Ioc a b, (∫ x in D, u t x) ≤ B) :
    IntegrableOn (fun t ↦ ∫ x in D, u t x * (F x + q t x * W t x)) (Ioc a b) ∧
    (∫ x in D, u a x * W a x) ≤ (∫ x in D, u b x * W b x) +
      ∫ t in Ioc a b, ∫ x in D, u t x * (F x + q t x * W t x) := by
  let f := fun r t x ↦ cost L M r (u t x) (F x) (q t x) (W t x)
  let g := fun t x ↦ u t x * (F x + q t x * W t x)
  let K := M + L * M + (M * L + L ^ 2 * M)
  have hk : 0 ≤ K := by unfold K; positivity
  have hb (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : t ∈ Ioc a b) (x) (hx : x ∈ D) :
      ‖f r t x‖ ≤ K * u t x := by
    have ht' := Ioc_subset_Icc_self ht
    have hp := hu.nonneg t ht' x
    obtain ⟨hn, hi, _⟩ := hw.weight.bounds t ht' x hx
    obtain ⟨h₀, h₁⟩ := cost_bounds hr.le hL hM hp (hw.sourceBound x hx)
      (hw.loss t ht' x hx) ⟨hn, hi⟩
    rw [Real.norm_of_nonneg h₀, mul_comm K]
    exact h₁.trans (mul_le_mul_of_nonneg_right (cap_bounds hr.le hp).2.1 hk)
  have hl (t) (_ : t ∈ Ioc a b) (x) (_ : x ∈ D) :
      Tendsto (fun r ↦ f r t x) (𝓝[>] 0) (𝓝 (g t x)) := by
    have h : ContinuousAt (fun r ↦ f r t x) 0 := by
      unfold f cost capDensity capSlope
      fun_prop (disch := norm_num)
    simpa [f, g, cost, capDensity, capSlope] using h.continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨hi, hlim⟩ := slice_integral_limit hD hk
    (fun t ht ↦ (hu.space t (Ioc_subset_Icc_self ht)).continuous) hm (f := f)
    (fun r hr t ht ↦ cost_space hr.le hu hw t (Ioc_subset_Icc_self ht))
    (fun r hr ↦ ((cost_integral_continuous hD hL hM hr hu hw).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) hb hl
  have he (s) (ht : s ∈ Icc a b) := cap_integral_limit hD
    (hu.space s ht).continuous (hu.nonneg s ht) (hw.weight.space s ht).continuous
  refine ⟨hi, le_of_tendsto_of_tendsto (he a (left_mem_Icc.mpr hab))
    ((he b (right_mem_Icc.mpr hab)).add hlim) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact compare_cap hD hvol hab hL hM hr hζ hs hu hw

end FluxLimitedChemotaxis
