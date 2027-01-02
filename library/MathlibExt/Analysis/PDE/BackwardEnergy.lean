/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith

/-!
# Testing with backward differences

For space-time `L²` data, shifting the time argument gives a continuous correlation.
Averaging this correlation justifies moving a backward average across a pairing, even
when neither factor is differentiable in time. Backward differences tested against
the current value control a terminal time slab.
-/

namespace MathlibExt.Analysis.PDE.BackwardEnergy

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {f g : ℝ → X → ℝ}

private theorem shifted_integrable (hf : MemLp (Function.uncurry f) 2 (volume.prod μ))
    (hg : MemLp (Function.uncurry g) 2 (volume.prod μ)) (h : ℝ) :
    Integrable (fun p : ℝ × ℝ => ∫ x, f (p.2 - p.1) x * g p.2 x ∂μ)
      ((volume.restrict (Ioc 0 h)).prod volume) := by
  let ν := volume.restrict (Ioc 0 h)
  have h₁ := measurePreserving_prodAssoc ν (volume : Measure ℝ) μ
  have h₂ := (measurePreserving_prod_sub ν volume).prod (MeasurePreserving.id μ)
  exact (((hf.comp_snd ν).comp_measurePreserving (h₁.comp h₂)).integrable_mul
    ((hg.comp_snd ν).comp_measurePreserving h₁)).integral_prod_left

/-- The time integral of the spatial pairing of the preceding `h`-window integral of `f`
with `g` is the integral of their time-shift correlation over shifts from `0` to `h`.
Both factors are square integrable in space-time, the spatial measure is s-finite,
and `h` is positive. The time integrand is integrable. -/
public theorem window_pairing (hf : MemLp (Function.uncurry f) 2 (volume.prod μ))
    (hg : MemLp (Function.uncurry g) 2 (volume.prod μ)) {h : ℝ} (hh : 0 < h) :
    Integrable (fun t => ∫ s in t-h..t, ∫ x, f s x * g t x ∂μ) ∧
    (∫ t, ∫ s in t-h..t, ∫ x, f s x * g t x ∂μ) =
      ∫ r in 0..h, ∫ t, ∫ x, f (t-r) x * g t x ∂μ := by
  have hi := shifted_integrable hf hg h
  have he : (fun t => ∫ s in t-h..t, ∫ x, f s x * g t x ∂μ) =
      fun t => ∫ r in Ioc 0 h, ∫ x, f (t-r) x * g t x ∂μ := by
    funext t
    rw [← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_comp_sub_left (fun s => ∫ x, f s x * g t x ∂μ), sub_zero]
  rw [he, intervalIntegral.integral_of_le hh.le]
  exact ⟨hi.integral_prod_right, (integral_integral_swap (f := fun r t =>
    ∫ x, f (t-r) x * g t x ∂μ) hi).symm⟩

/-- Pairing the preceding `h`-average of a space-time `L²` function against a second
space-time `L²` function converges to their pairing as `h` decreases to zero. The spatial
measure is s-finite on a second-countable `R₁` space with its Borel σ-algebra. The product
measure on time and space is locally finite and inner regular on sets of finite measure. -/
public theorem tendsto_window_pairing [TopologicalSpace X] [BorelSpace X] [R1Space X]
    [SecondCountableTopology X] [((volume : Measure ℝ).prod μ).InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure ((volume : Measure ℝ).prod μ)]
    (hf : MemLp (Function.uncurry f) 2 (volume.prod μ))
    (hg : MemLp (Function.uncurry g) 2 (volume.prod μ)) :
    Tendsto (fun h : ℝ => (∫ t, ∫ s in t-h..t, ∫ x, f s x * g t x ∂μ) / h)
      (𝓝[>] 0) (𝓝 (∫ t, ∫ x, f t x * g t x ∂μ)) := by
  let ν := (volume : Measure ℝ).prod μ
  let A : C(ℝ × (ℝ × X), ℝ × X) :=
    ⟨fun p => (p.2.1 - p.1, p.2.2), (continuous_snd.fst.sub continuous_fst).prodMk
      continuous_snd.snd⟩
  have hA (r) : MeasurePreserving (A.curry r) ν ν :=
    (measurePreserving_sub_right volume r).prod (MeasurePreserving.id μ)
  let F (r) := Lp.compMeasurePreserving (A.curry r) (hA r) (hf.toLp _)
  let C (r) := ∫ t, ∫ x, f (t-r) x * g t x ∂μ
  have hc : Continuous C := by
    have hF : Continuous F := (continuous_const (y := hf.toLp _)).compMeasurePreservingLp
      A.curry.continuous hA (by simp)
    refine (hF.inner (𝕜 := ℝ) (continuous_const (y := hg.toLp _))).congr fun r => ?_
    have he := (Lp.coeFn_compMeasurePreserving (hf.toLp _) (hA r)).trans
      (hf.coeFn_toLp.comp_tendsto (hA r).quasiMeasurePreserving.tendsto_ae)
    rw [L2.inner_def]
    refine Eq.trans ?_ (integral_prod _ ((hf.comp_measurePreserving (hA r)).integrable_mul hg))
    apply integral_congr_ae
    change (F r : ℝ × X → ℝ) =ᵐ[ν] _ at he
    filter_upwards [he, hg.coeFn_toLp] with p hp hq
    rw [hp, hq, Real.inner_apply]
    rfl
  have ha := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).tendsto_slope_zero_right
  have hc₀ : C 0 = ∫ t, ∫ x, f t x * g t x ∂μ := by simp [C]
  rw [← hc₀]
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [(window_pairing hf hg hh).2, zero_add, intervalIntegral.integral_same, sub_zero,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- When a space-time `L²` function vanishes at nonpositive times, pairing the backward
increment with the current value over `(0,T)` controls half its squared norm on `(T-h,T)`
for every `0 < h ≤ T`. The spatial measure is s-finite. -/
public theorem terminal_slab (hf : MemLp (Function.uncurry f) 2 (volume.prod μ))
    (hz : ∀ t ≤ 0, ∀ x, f t x = 0) {h T : ℝ} (hh : 0 < h) (ht : h ≤ T) :
    (∫ t in T-h..T, ∫ x, f t x ^ 2 ∂μ) ≤
      2 * ∫ t in (0:ℝ)..T, ∫ x, (f t x - f (t-h) x) * f t x ∂μ := by
  let e t := ∫ x, f t x ^ 2 ∂μ
  let p t := ∫ x, (f t x - f (t-h) x) * f t x ∂μ
  have hshift := hf.comp_measurePreserving
    ((measurePreserving_sub_right volume h).prod (MeasurePreserving.id μ))
  have hi : Integrable e := hf.integrable_sq.integral_prod_left
  have hs : Integrable (fun t => e (t-h)) := hshift.integrable_sq.integral_prod_left
  have hip := (hf.sub hshift).integrable_mul hf
  have hp : Integrable p := hip.integral_prod_left
  have he : ∀ᵐ t, e t - e (t-h) ≤ 2 * p t := by
    filter_upwards [hf.integrable_sq.prod_right_ae, hshift.integrable_sq.prod_right_ae,
      hip.prod_right_ae] with t ht₁ ht₂ ht₃
    unfold e p
    change Integrable (fun x => f t x ^ 2) μ at ht₁
    change Integrable (fun x => f (t-h) x ^ 2) μ at ht₂
    change Integrable (fun x => (f t x - f (t-h) x) * f t x) μ at ht₃
    rw [← integral_sub ht₁ ht₂, ← integral_const_mul]
    apply integral_mono (ht₁.sub ht₂) (ht₃.const_mul _)
    intro x
    change f t x ^ 2 - f (t-h) x ^ 2 ≤ 2 * ((f t x - f (t-h) x) * f t x)
    nlinarith [sq_nonneg (f t x - f (t-h) x)]
  have low : (∫ t in -h..(0:ℝ), e t) = 0 := by
    rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hh.le)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by simp [e, hz t ht.2]
  have ha := intervalIntegral.integral_mono_ae (hh.le.trans ht)
    (hi.sub hs).intervalIntegrable (hp.const_mul 2).intervalIntegrable he
  change (∫ t in (0:ℝ)..T, e t - e (t-h)) ≤ (∫ t in (0:ℝ)..T, 2 * p t) at ha
  rw [intervalIntegral.integral_sub hi.intervalIntegrable hs.intervalIntegrable,
    intervalIntegral.integral_comp_sub_right, zero_sub, intervalIntegral.integral_const_mul] at ha
  have hl := intervalIntegral.integral_add_adjacent_intervals (a := -h) (b := 0) (c := T-h)
    hi.intervalIntegrable hi.intervalIntegrable
  have hr := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := T-h) (c := T)
    hi.intervalIntegrable hi.intervalIntegrable
  change (∫ t in T-h..T, e t) ≤ 2 * ∫ t in (0:ℝ)..T, p t
  linarith

/-- For an s-finite spatial measure, the preceding `h`-slab average of the squared spatial
norm of a space-time `L²` function converges as `h` decreases to zero to the squared spatial
norm at almost every time. -/
public theorem ae_terminal_limit (hf : MemLp (Function.uncurry f) 2 (volume.prod μ)) :
    ∀ᵐ T : ℝ, Tendsto (fun h : ℝ => (∫ t in T-h..T, ∫ x, f t x ^ 2 ∂μ) / h)
      (𝓝[>] 0) (𝓝 (∫ x, f T x ^ 2 ∂μ)) := by
  let e t := ∫ x, f t x ^ 2 ∂μ
  have hi : Integrable e := hf.integrable_sq.integral_prod_left
  have hn : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) using neg_lt_zero.mpr hh
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable] with T hT
  refine ((hT T).tendsto_slope_zero_left.comp hn).congr' (Eventually.of_forall fun h => ?_)
  simp only [Function.comp_apply, intervalIntegral.integral_same, sub_zero, inv_neg,
    smul_eq_mul, ← sub_eq_add_neg, intervalIntegral.integral_symm T (T-h), neg_mul,
    mul_neg, div_eq_mul_inv, mul_comm, e]

end MathlibExt.Analysis.PDE.BackwardEnergy
