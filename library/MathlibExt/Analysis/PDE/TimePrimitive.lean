/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.BackwardEnergy
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Time primitives and backward testing on a finite cylinder

Truncating the second argument of a correlation at the terminal time gives a bound
on every prefix. The first argument is extended by zero to negative times. All spatial
pairings take place before any time integration, so no choice of a representative in a
space of vector-valued functions is needed.
-/

namespace MathlibExt.Analysis.PDE.TimePrimitive

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.PDE.BackwardEnergy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {T S t h : ℝ} {f g : ℝ → X → ℝ}

/-- Square integrability of the uncurried field with spatial measure `μ` on `(0,T]`. -/
public abbrev OnCylinder (μ : Measure X) (T : ℝ) (f : ℝ → X → ℝ) : Prop :=
  MemLp (Function.uncurry f) 2 ((volume.restrict (Ioc 0 T)).prod μ)

/-- Extension by zero outside `(0,T]` in time. -/
@[expose] public noncomputable def cut (T : ℝ) (f : ℝ → X → ℝ) := (Ioc 0 T).indicator f

/-- The integral over the last `h` units of time, clipped at zero, of `f` paired with
`g` frozen at the current time `t`. -/
@[expose] public noncomputable def lag (μ : Measure X) (h : ℝ) (f g : ℝ → X → ℝ) (t : ℝ) :=
  ∫ s in Ioc (max 0 (t - h)) t, ∫ x, f s x * g t x ∂μ

/-- For an s-finite spatial measure, a square-integrable field on `(0,T] × X` stays
square integrable on `(0,S] × X` for `S ≤ T`, by `MeasureTheory.MemLp.mono_measure`. -/
public theorem on_prefix (hf : OnCylinder μ T f) (hs : S ≤ T) : OnCylinder μ S f := by
  exact hf.mono_measure (Measure.prod_mono
    (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hs)) le_rfl)

/-- For an s-finite spatial measure, almost every spatial slice of a square-integrable
field on `(0,T] × X` lies in `L²(X)`. -/
public theorem slices (hf : OnCylinder μ T f) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), MemLp (f t) 2 μ := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae]
    with t hm hi using (memLp_two_iff_integrable_sq hm).mpr hi

/-- For an s-finite spatial measure and `0 ≤ t ≤ T`, the primitive over `(0,t]` of a field
in `L²((0,T] × X)` belongs to `L²(X)`. Its squared norm is at most `t` times the squared
norm on `(0,t] × X`. -/
public theorem primitive_bound (hf : OnCylinder μ T f) (ht : t ∈ Icc 0 T) :
    MemLp (fun x => ∫ s in Ioc 0 t, f s x) 2 μ ∧
      (∫ x, (∫ s in Ioc 0 t, f s x) ^ 2 ∂μ) ≤ t * ∫ s in Ioc 0 t, ∫ x, f s x ^ 2 ∂μ := by
  let ν := volume.restrict (Ioc 0 t)
  have h := on_prefix hf ht.2
  have hm : AEStronglyMeasurable (fun x => ∫ s, f s x ∂ν) μ :=
    h.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hb : ∀ᵐ x ∂μ, (∫ s, f s x ∂ν) ^ 2 ≤ t * ∫ s, f s x ^ 2 ∂ν := by
    filter_upwards [h.aestronglyMeasurable.prodMk_right, h.integrable_sq.prod_left_ae]
      with x h₁ h₂
    have hx : MemLp (fun s => f s x) 2 ν := (memLp_two_iff_integrable_sq h₁).mpr h₂
    have he {a b : ℝ → ℝ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
        ⟪ha.toLp a, hb.toLp b⟫ = ∫ s, a s * b s ∂ν := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with s hs hs'
      rw [hs, hs', Real.inner_apply]
    have hone : MemLp (fun _ => (1 : ℝ)) 2 ν := memLp_const _
    have hcs := real_inner_mul_inner_self_le (hone.toLp _) (hx.toLp _)
    rw [he hone hx, he hone hone, he hx hx] at hcs
    simpa only [ν, one_mul, ← sq, one_pow, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc, sub_zero, max_eq_left ht.1] using hcs
  have hbound := h.integrable_sq.integral_prod_right.const_mul t
  have hi : Integrable (fun x => (∫ s, f s x ∂ν) ^ 2) μ := by
    apply hbound.mono' (hm.pow 2)
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi, ?_⟩
  have he := integral_mono_ae hi hbound hb
  rw [integral_const_mul] at he
  exact he.trans_eq (congrArg (t * ·) (integral_integral_swap
    (f := fun s x => f s x ^ 2) h.integrable_sq).symm)

/-- By `MeasureTheory.integral_integral_swap`, integration in time over `(0,t]` commutes
with pairing against a fixed spatial `L²` function for any square-integrable field on
`(0,T] × X` and `t ≤ T`, with s-finite spatial measure. -/
public theorem primitive_pair (hf : OnCylinder μ T f) (ht : t ≤ T) {v : X → ℝ}
    (hv : MemLp v 2 μ) : (∫ x, (∫ s in Ioc 0 t, f s x) * v x ∂μ) =
      ∫ s in Ioc 0 t, ∫ x, f s x * v x ∂μ := by
  simp_rw [← integral_mul_const]
  exact (integral_integral_swap (f := fun s x => f s x * v x)
    ((on_prefix hf ht).integrable_mul (hv.comp_snd _))).symm

private theorem cut_mem (hf : OnCylinder μ T f) :
    MemLp (Function.uncurry (cut T f)) 2 (volume.prod μ) := by
  have he : Function.uncurry (cut T f) =
      (Ioc 0 T ×ˢ (univ : Set X)).indicator (Function.uncurry f) := by
    ext ⟨s, x⟩
    by_cases hs : s ∈ Ioc 0 T <;> simp [cut, Function.uncurry, hs]
  rw [he, memLp_indicator_iff_restrict (measurableSet_Ioc.prod
    MeasurableSet.univ).nullMeasurableSet, ← Measure.prod_restrict, Measure.restrict_univ]
  exact hf

private theorem lag_cut (hf : OnCylinder μ T f) (hg : OnCylinder μ T g) (hs : S ≤ T) (hh : 0 < h) :
    IntegrableOn (lag μ h f g) (Ioc 0 S) ∧
    (∫ t in Ioc 0 S, lag μ h f g t) =
      ∫ t, ∫ s in t-h..t, ∫ x, cut T f s x * cut S g t x ∂μ := by
  have hi := (window_pairing (cut_mem hf) (cut_mem (on_prefix hg hs)) hh).1
  have he : (fun t => ∫ s in t-h..t, ∫ x, cut T f s x * cut S g t x ∂μ) =
      (Ioc 0 S).indicator (lag μ h f g) := by
    funext t
    by_cases ht : t ∈ Ioc 0 S
    · have hi' : (fun s => ∫ x, cut T f s x * cut S g t x ∂μ) =
          (Ioc 0 T).indicator (fun s => ∫ x, f s x * g t x ∂μ) := by
        funext s
        by_cases hst : s ∈ Ioc 0 T <;> simp [cut, ht, hst]
      rw [hi', indicator_of_mem ht, intervalIntegral.integral_of_le (sub_le_self _ hh.le),
        setIntegral_indicator measurableSet_Ioc, inter_comm, Ioc_inter_Ioc,
        min_eq_right (ht.2.trans hs)]
      rfl
    · simp [cut, ht]
  rw [he, integrable_indicator_iff measurableSet_Ioc] at hi
  rw [he, integral_indicator measurableSet_Ioc]
  exact ⟨hi, rfl⟩

/-- Over `(0,S]`, `S ≤ T`, the backward pairing with a positive window length is integrable
for two square-integrable fields on `(0,T] × X` with s-finite spatial measure. -/
public theorem lag_integrable (hf : OnCylinder μ T f) (hg : OnCylinder μ T g)
    (hs : S ≤ T) (hh : 0 < h) : IntegrableOn (lag μ h f g) (Ioc 0 S) := by
  exact (lag_cut hf hg hs hh).1

/-- The integral over `(0,S]` of the preceding time average of `f` (zero before time zero)
paired with `g` tends to the integral of their pairing as the window decreases to zero.
Both fields lie in `L²((0,T] × X)`, and `S ≤ T`. The spatial measure is s-finite on a
second-countable `R₁` space with its Borel σ-algebra. The product measure is locally finite
and inner regular on sets of finite measure. -/
public theorem lag_limit [TopologicalSpace X] [BorelSpace X] [R1Space X]
    [SecondCountableTopology X] [((volume : Measure ℝ).prod μ).InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure ((volume : Measure ℝ).prod μ)]
    (hf : OnCylinder μ T f) (hg : OnCylinder μ T g) (hs : S ≤ T) :
    Tendsto (fun h => (∫ t in Ioc 0 S, lag μ h f g t) / h) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc 0 S, ∫ x, f t x * g t x ∂μ)) := by
  have he : (∫ t, ∫ x, cut T f t x * cut S g t x ∂μ) =
      ∫ t in Ioc 0 S, ∫ x, f t x * g t x ∂μ := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc 0 S
    · simp only [cut, indicator_of_mem ht, indicator_of_mem (Ioc_subset_Ioc_right hs ht)]
    · simp [cut, ht]
  rw [← he]
  refine (tendsto_window_pairing (cut_mem hf) (cut_mem (on_prefix hg hs))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [(lag_cut hf hg hs hh).2]

/-- For a square-integrable field on `(0,T] × X`, the pairing of a backward increment
with the current value controls half the energy on the final slab of `(0,S]`, `0 < h ≤ S ≤ T`.
The spatial measure is s-finite, and the past value is zero at nonpositive times. -/
public theorem slab (hf : OnCylinder μ T f) (hs : S ≤ T) (hh : 0 < h) (hh' : h ≤ S) :
    (∫ t in S-h..S, ∫ x, f t x ^ 2 ∂μ) ≤
      2 * ∫ t in Ioc 0 S, ∫ x, (f t x - cut T f (t-h) x) * f t x ∂μ := by
  have hz (s) (hs' : s ≤ 0) (x) : cut T f s x = 0 := by
    simp [cut, show s ∉ Ioc 0 T from fun h => hs'.not_gt h.1]
  have hE := terminal_slab (cut_mem hf) hz hh hh'
  have h0 := hh.le.trans hh'
  rw [intervalIntegral.integral_of_le h0] at hE
  refine le_trans (le_of_eq ?_) (hE.trans_eq ?_)
  · rw [intervalIntegral.integral_of_le (sub_le_self _ hh.le),
      intervalIntegral.integral_of_le (sub_le_self _ hh.le)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hst
    simp only [cut, indicator_of_mem (Ioc_subset_Ioc (sub_nonneg.mpr hh') hs hst)]
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hst
    simp only [cut, indicator_of_mem (Ioc_subset_Ioc_right hs hst)]

/-- For a square-integrable field on `(0,T] × X` with s-finite spatial measure, the preceding
average of the squared spatial norm converges to the squared norm at almost every `S ∈ (0,T]`
as the window decreases to zero. -/
public theorem terminal_limit (hf : OnCylinder μ T f) :
    ∀ᵐ S ∂volume.restrict (Ioc 0 T),
      Tendsto (fun h : ℝ => (∫ t in S-h..S, ∫ x, f t x ^ 2 ∂μ) / h)
        (𝓝[>] 0) (𝓝 (∫ x, f S x ^ 2 ∂μ)) := by
  filter_upwards [ae_restrict_of_ae (ae_terminal_limit (cut_mem hf)),
    ae_restrict_mem measurableSet_Ioc] with S hl hs
  have he : cut T f S = f S := indicator_of_mem hs _
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.1)]
    with h (hh : 0 < h) (hh' : h < S)
  rw [intervalIntegral.integral_of_le (sub_le_self _ hh.le),
    intervalIntegral.integral_of_le (sub_le_self _ hh.le)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [cut, indicator_of_mem (Ioc_subset_Ioc (sub_nonneg.mpr hh'.le) hs.2 ht)]

private theorem clipped_scalar {v u : ℝ → ℝ} {u₀ k : ℝ} (hT : 0 ≤ T)
    (hv : IntegrableOn v (Ioc 0 T))
    (hu : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t = u₀ + ∫ s in Ioc 0 t, v s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    let W t := max (u₀ + (∫ s in Ioc 0 t, v s) - k) 0
    W b ^ 2 - W a ^ 2 = 2 * ∫ t in Ioc a b, v t * max (u t - k) 0 := by
  intro W
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hv
  let A t := u₀ + (∫ s in (0 : ℝ)..t, v s) - k
  let B (t : ℝ) := max (A t) 0
  have hl : LipschitzWith 1 (fun r : ℝ => max (u₀ + r - k) 0) := by
    apply LipschitzWith.max_const
    apply LipschitzWith.of_dist_le_mul
    intro r s
    simp only [dist_sub_right, dist_add_left, NNReal.coe_one, one_mul, le_refl]
  have hac : AbsolutelyContinuousOnInterval B 0 T :=
    hl.comp_absolutelyContinuousOnInterval
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hi' : AbsolutelyContinuousOnInterval B a b := hac.mono (by
    rw [uIcc_of_le hab, uIcc_of_le hT]; exact Icc_subset_Icc ha hb)
  have hw (x : ℝ) (hx : 0 ≤ x) : W x = B x := by
    simp only [W, B, A, intervalIntegral.integral_of_le hx]
  rw [hw a ha, hw b (ha.trans hab), sq, sq, ← hi'.integral_deriv_mul_eq_sub hi',
    intervalIntegral.integral_of_le hab, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc ha hb)) hu,
    ae_restrict_of_ae hi.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioc]
    with t ht hd ht'
  have h0t := ha.trans ht'.1.le
  have hA : A t = u t - k := by simp only [A, ht, intervalIntegral.integral_of_le h0t]
  by_cases hpos : 0 < A t
  · have hd' : HasDerivAt A (v t) t := ((hd (by rw [uIcc_of_le hT]
                                                exact ⟨h0t, ht'.2.trans hb⟩)
      0 left_mem_uIcc).const_add u₀).sub_const k
    have he : B =ᶠ[𝓝 t] A := by
      filter_upwards [hd'.continuousAt.eventually (lt_mem_nhds hpos)] with s hs
      exact max_eq_left (le_of_lt hs)
    change deriv B t * B t + B t * deriv B t = 2 * (v t * max (u t - k) 0)
    rw [he.deriv_eq, hd'.deriv, ← hA]
    unfold B
    ring
  · change deriv B t * B t + B t * deriv B t = 2 * (v t * max (u t - k) 0)
    simp only [B, ← hA, max_eq_right (not_lt.mp hpos), zero_mul, mul_zero, add_zero]

private theorem swap_primitive {u₀ : X → ℝ} {v u : ℝ → X → ℝ}
    (h₀ : MemLp u₀ 2 μ) (hv : OnCylinder μ T v) (hu : OnCylinder μ T u)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂μ, u t x = u₀ x + ∫ s in Ioc 0 t, v s x) :
    ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t x = u₀ x + ∫ s in Ioc 0 t, v s x := by
  let ν := volume.restrict (Ioc 0 T)
  let U := hu.aestronglyMeasurable.mk (Function.uncurry u)
  let V := hv.aestronglyMeasurable.mk (Function.uncurry v)
  let B := h₀.aestronglyMeasurable.mk u₀
  let A (t : ℝ) (x : X) := B x + ∫ s in Ioc 0 t, V (s, x)
  have hA : Measurable (Function.uncurry A) := by
    have hm : Measurable (fun p : (ℝ × X) × ℝ => (Ioc 0 p.1.1).indicator
        (fun s => V (s, p.1.2)) p.2) := by
      have hV : Measurable V := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      exact (hV.comp (measurable_snd.prodMk measurable_fst.snd)).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst.fst))
    have hi := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have he (p : ℝ × X) : (∫ s, (Ioc 0 p.1).indicator
        (fun r => V (r, p.2)) s) = ∫ s in Ioc 0 p.1, V (s, p.2) :=
      integral_indicator measurableSet_Ioc
    simp only [he] at hi
    exact (h₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).add hi
  have hV : ∀ᵐ x ∂μ, ∀ᵐ s ∂ν, v s x = V (s, x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      hv.aestronglyMeasurable.ae_eq_mk)
  have he : ∀ᵐ x ∂μ, ∀ t ≤ T, u₀ x + (∫ s in Ioc 0 t, v s x) = A t x := by
    filter_upwards [hV, h₀.aestronglyMeasurable.ae_eq_mk] with x hx hx₀ t ht
    exact congrArg₂ (· + ·) hx₀ (integral_congr_ae
      (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)) hx))
  have hs : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, U (t, x) = A t x := by
    apply (Measure.ae_ae_comm (p := fun t x => U (t, x) = A t x)
      (measurableSet_eq_fun hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable hA)).mp
    filter_upwards [hrep, Measure.ae_ae_of_ae_prod hu.aestronglyMeasurable.ae_eq_mk,
      ae_restrict_mem measurableSet_Ioc] with t ht ht' ht''
    filter_upwards [ht, ht', he] with x hx hx' hx''
    exact hx'.symm.trans (hx.trans (hx'' t ht''.2))
  have hU : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, u t x = U (t, x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      hu.aestronglyMeasurable.ae_eq_mk)
  filter_upwards [hU, hs, he] with x hx hx' hx''
  filter_upwards [hx, hx', ae_restrict_mem measurableSet_Ioc] with t ht ht' ht''
  exact ht.trans (ht'.trans (hx'' t ht''.2).symm)

/-- On a finite measure space and `0 ≤ T`, take an `L²` initial value `u₀` and two fields
`u, v` in `L²((0,T] × X)` such that at almost every time `u` equals the primitive of `v`
from `u₀` almost everywhere in space. For each real `k`, the squared `L²` norm of the
primitive's excess over `k` is continuous on `[0,T]`. Half its increment between any two
ordered times there equals the integral of `v` times the excess of `u` on that interval. -/
public theorem clipped_increment [IsFiniteMeasure μ] {u₀ : X → ℝ} {v u : ℝ → X → ℝ}
    (hT : 0 ≤ T) (h₀ : MemLp u₀ 2 μ) (hv : OnCylinder μ T v) (hu : OnCylinder μ T u)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂μ, u t x = u₀ x + ∫ s in Ioc 0 t, v s x)
    (k : ℝ) :
    let W := fun t x => max (u₀ x + (∫ s in Ioc 0 t, v s x) - k) 0
    ContinuousOn (fun t => ∫ x, W t x ^ 2 ∂μ) (Icc 0 T) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        ((∫ x, W b x ^ 2 ∂μ) - ∫ x, W a x ^ 2 ∂μ) / 2 =
          ∫ s in Ioc a b, ∫ x, v s x * max (u s x - k) 0 ∂μ := by
  intro W
  let B (t : ℝ) := ∫ x, W t x ^ 2 ∂μ
  let F t := ∫ x, v t x * max (u t x - k) 0 ∂μ
  have hF : Integrable (Function.uncurry fun t x => v t x * max (u t x - k) 0)
      ((volume.restrict (Ioc 0 T)).prod μ) :=
    hv.integrable_mul ((hu.sub (memLp_const k)).sup (memLp_const 0))
  have hW (t) (ht : t ∈ Icc 0 T) : MemLp (W t) 2 μ :=
    ((h₀.add (primitive_bound hv ht).1).sub (memLp_const k)).sup (memLp_const 0)
  have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      (B b - B a) / 2 = ∫ s in Ioc a b, F s := by
    have hf := hF.mono_measure (Measure.prod_mono
      (Measure.restrict_mono_set volume (Ioc_subset_Ioc ha hb)) le_rfl)
    rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
    unfold B F
    rw [← integral_sub (hW _ ⟨ha.trans hab, hb⟩).integrable_sq
      (hW _ ⟨ha, hab.trans hb⟩).integrable_sq, integral_integral_swap hf,
      mul_comm, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(hv.integrable (by norm_num)).prod_left_ae,
      swap_primitive h₀ hv hu hrep] with x hx hx'
    exact clipped_scalar (k := k) hT hx hx' ha hab hb
  refine ⟨?_, hi⟩
  have hfi : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hF.integral_prod_left
  have hcont := (hfi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  rw [uIcc_of_le hT] at hcont
  refine ((continuousOn_const (c := B 0)).add
    ((continuousOn_const (c := (2 : ℝ))).mul hcont)).congr fun t ht => ?_
  change B t = B 0 + 2 * ∫ s in (0 : ℝ)..t, F s
  rw [intervalIntegral.integral_of_le ht.1]
  linarith [hi 0 t le_rfl ht.1 ht.2]

end MathlibExt.Analysis.PDE.TimePrimitive
