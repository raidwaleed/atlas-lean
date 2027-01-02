/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.DeficitTest
public import Domains.Biology.FluxLimitedChemotaxisHalftime.TimeComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted time comparison for the planar density

Close the time levels of bounded spatial derivatives on an enlarged compact set.
First and mixed differences pass to the closure by continuity in time at fixed
spatial points. The resulting levels control the integrated absolute rate and
the costs of deficit tests whose profiles are the slices at those times.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

variable {D : Set E} {a b L : ℝ} {u : ℝ → E → ℝ}

private lemma plane_laplacian_bound {f : E → ℝ} {x : E} {N : ℝ}
    (h : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ N) : |Δ f x| ≤ 2 * N := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← Real.norm_eq_abs, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  apply (norm_sum_le _ _).trans
  have hd (v : E) (hv : ‖v‖ = 1) : ‖fderiv ℝ (fderiv ℝ f) x v v‖ ≤ N := by
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [hv, mul_one]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa [hv] using h)
  calc
    _ ≤ ∑ _i : Fin 2, N := Finset.sum_le_sum fun i _ ↦ by
      simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using hd (e i) (e.norm_eq_one _)
    _ = _ := by simp [two_mul]

private lemma translated_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} (hf : Differentiable ℝ f) (x : E) {N : ℝ}
    (hl : ∀ z ∈ Metric.closedBall (0 : E) 1, ‖fderiv ℝ f (x + z)‖ ≤ N)
    (y : E) (hy : y ∈ Metric.closedBall (0 : E) 1) : ‖f (x + y) - f x‖ ≤ N * ‖y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z ↦ f (x + z))
    (fun z _ ↦ (differentiableAt_comp_add_left x).mpr (hf (x + z)))
    (fun z hz ↦ by rw [fderiv_comp_add_left]; exact hl z hz)
    (convex_closedBall (0 : E) 1) (Metric.mem_closedBall_self zero_le_one) hy
  simpa using h

private lemma mixed_bound {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) {N : ℝ}
    (hl : ∀ y ∈ Metric.closedBall (0 : E) 1, ∀ z ∈ Metric.closedBall (0 : E) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + y + z)‖ ≤ N)
    (y : E) (hy : y ∈ Metric.closedBall (0 : E) 1)
    (z : E) (hz : z ∈ Metric.closedBall (0 : E) 1) :
    ‖(f (x + y + z) - f (x + z)) - (f (x + y) - f x)‖ ≤ N * ‖y‖ * ‖z‖ := by
  have hd := hf.differentiable (by norm_num)
  have hg := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let g := fun w ↦ f (x + y + w) - f (x + w)
  have hg' (w) : HasFDerivAt g (fderiv ℝ f (x + y + w) - fderiv ℝ f (x + w)) w :=
    ((hasFDerivAt_comp_add_left (x + y)).mpr (hd _).hasFDerivAt).sub
      ((hasFDerivAt_comp_add_left x).mpr (hd _).hasFDerivAt)
  have hb (w) (hw : w ∈ Metric.closedBall (0 : E) 1) : ‖fderiv ℝ g w‖ ≤ N * ‖y‖ := by
    rw [(hg' w).fderiv, add_right_comm x y w]
    exact translated_bound hg (x + w) (hl w hw) y hy
  simpa [g] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ (hg' w).differentiableAt) hb (convex_closedBall (0 : E) 1)
    (Metric.mem_closedBall_self zero_le_one) hz

/-- For nonnegative, spatially twice continuously differentiable slices continuous
in time at every point of the plane on `[a,b]`, any compact spatial set admits a
countable closed cover of times in the interval with profile bound `2*n` on level `n`. -/
public theorem closed_profile_cover (hD : IsCompact D)
    (ht : ∀ x, ContinuousOn (fun t ↦ u t x) (Icc a b))
    (hs : ∀ t ∈ Icc a b, ContDiff ℝ 2 (u t)) (hp : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x) :
    ∃ J : ℕ → Set ℝ, (∀ n, IsClosed (J n)) ∧ (∀ t ∈ Icc a b, ∃ n, t ∈ J n) ∧
      ∀ n, ∀ t ∈ J n, t ∈ Icc a b ∧ Profile D (2 * n) (u t) := by
  let B := Metric.closedBall (0 : E) 1
  have hb : IsCompact B := isCompact_closedBall _ _
  have h0 : (0 : E) ∈ B := Metric.mem_closedBall_self zero_le_one
  let K := image2 (· + ·) (image2 (· + ·) D B) B
  have hk : IsCompact K := (hD.add hb).add hb
  have hm (x) (hx : x ∈ D) (y) (hy : y ∈ B) (z) (hz : z ∈ B) : x + y + z ∈ K :=
    mem_image2_of_mem (mem_image2_of_mem hx hy) hz
  let S (n : ℕ) := {t ∈ Icc a b | ∀ x ∈ K,
    u t x ≤ n ∧ ‖fderiv ℝ (u t) x‖ ≤ n ∧ ‖fderiv ℝ (fderiv ℝ (u t)) x‖ ≤ n}
  refine ⟨fun n ↦ closure (S n), fun _ ↦ isClosed_closure, ?_, ?_⟩
  · intro t ht'
    have hu := hs t ht'
    have hg := hu.fderiv_right (m := 1) (by norm_num)
    obtain ⟨A, hA⟩ := hk.exists_bound_of_continuousOn hu.continuous.continuousOn
    obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hg.continuous.continuousOn
    obtain ⟨G, hG⟩ := hk.exists_bound_of_continuousOn
      (hg.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge (max A (max C G))
    rw [max_le_iff, max_le_iff] at hn
    exact ⟨n, subset_closure (s := S n) ⟨ht', fun x hx ↦
      ⟨(le_abs_self _).trans ((hA x hx).trans hn.1), (hC x hx).trans hn.2.1,
        (hG x hx).trans hn.2.2⟩⟩⟩
  intro n t htn
  have ht' : t ∈ Icc a b :=
    closure_minimal (s := S n) (t := Icc a b) (fun _ h ↦ h.1) isClosed_Icc htn
  have pass {g : ℝ → ℝ} {C : ℝ} (hg : ContinuousOn g (Icc a b)) (h : ∀ s ∈ S n, g s ≤ C) :
      g t ≤ C :=
    (closure_minimal (s := S n) (t := {s ∈ Icc a b | g s ≤ C}) (fun s h' ↦ ⟨h'.1, h s h'⟩)
      (isClosed_Icc.isClosed_le hg continuousOn_const) htn).2
  refine ⟨ht', hs t ht', hp t ht', ?_⟩
  intro x hx
  have hx' (y) (hy : y ∈ B) : x + y ∈ K := by simpa using hm x hx y hy 0 h0
  have hv : u t x ≤ n := pass (ht x) fun s h ↦ (h.2 x (by simpa using hx' 0 h0)).1
  have h1 : ‖fderiv ℝ (u t) x‖ ≤ n := by
    have hd : HasFDerivAt (fun z ↦ u t (x + z)) (fderiv ℝ (u t) x) 0 :=
      (hasFDerivAt_comp_add_left x).mpr (by simpa using
        ((hs t ht').differentiable (by norm_num) x).hasFDerivAt)
    apply hd.le_of_lip' (by positivity)
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) zero_lt_one] with z hz
    simp only [add_zero, sub_zero]
    exact pass ((ht _).sub (ht _)).norm fun s h ↦
      translated_bound ((hs s h.1).differentiable (by norm_num)) x
        (fun w hw ↦ (h.2 _ (hx' w hw)).2.1) z hz
  have h2 : ‖fderiv ℝ (fderiv ℝ (u t)) x‖ ≤ n := by
    rw [← add_zero x, ← fderiv_comp_add_left]
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) zero_lt_one] with y hy
    simp only [add_zero, sub_zero]
    have hd := (hs t ht').differentiable (by norm_num)
    have hd' (w : E) : HasFDerivAt (fun z ↦ u t (w + z)) (fderiv ℝ (u t) w) 0 :=
      (hasFDerivAt_comp_add_left w).mpr (by simpa using (hd w).hasFDerivAt)
    apply ((hd' (x + y)).sub (hd' x)).le_of_lip' (by positivity)
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) zero_lt_one] with z hz
    simp only [Pi.sub_apply, add_zero, sub_zero]
    exact pass (((ht _).sub (ht _)).sub ((ht _).sub (ht _))).norm fun s h ↦
      mixed_bound (hs s h.1) x (fun v hv w hw ↦ (h.2 _ (hm x hx v hv w hw)).2.2) y hy z hz
  have hg : ‖gradient (u t) x‖ ≤ n := by simpa [gradient] using h1
  exact ⟨by linarith, by linarith, plane_laplacian_bound h2⟩

/-- A separately continuous nonnegative density with twice continuously differentiable
spatial slices on `[a,b]`. At interior times the coefficients satisfy the bounds
on `D` and the pointwise right derivative satisfies the diffusion, transport,
and reaction equation on the plane. -/
public structure Evolution (D : Set E) (a b L : ℝ) (u : ℝ → E → ℝ)
    (V : ℝ → E → E) (q : ℝ → E → ℝ) : Prop where
  time : ∀ x, ContinuousOn (fun t ↦ u t x) (Icc a b)
  space : ∀ t ∈ Icc a b, ContDiff ℝ 2 (u t)
  nonneg : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x
  coeff : ∀ t ∈ Ioo a b, Coefficients D L (V t) (q t)
  rate : ∀ t ∈ Ioo a b, ∀ x,
    HasDerivWithinAt (fun s ↦ u s x) (densityRate (u t) (V t) (q t) x) (Ioi t) t

/-- A bounded test density on `[a,b] × D`, separately continuous on the interval and
the plane. Its drop on `D` is controlled by elapsed time and the weighted positive
drop in `u`. At each interior time its spatially continuous right rate has nonnegative
integral over `D`, and its negative is bounded there by a fixed multiple of one plus
the absolute density rate. -/
public structure WeightedTest (D : Set E) (a b : ℝ) (ζ : E → ℝ) (u : ℝ → E → ℝ)
    (V : ℝ → E → E) (q k : ℝ → E → ℝ) : Prop where
  time : ∀ x, ContinuousOn (fun t ↦ k t x) (Icc a b)
  space : ∀ t ∈ Icc a b, Continuous (k t)
  bound : ∃ M : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ D, ‖k t x‖ ≤ M
  drop : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → ∀ x ∈ D,
    k s x - k t x ≤ C * ((t - s) + ζ x * max (u s x - u t x) 0)
  rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo a b, ∃ d : E → ℝ,
    (∀ x, HasDerivWithinAt (fun s ↦ k s x) (d x) (Ioi t) t) ∧
    Continuous d ∧ (0 ≤ ∫ x in D, d x) ∧
    ∀ x ∈ D, -d x ≤ C * (1 + |densityRate (u t) (V t) (q t) x|)

variable {ζ U : E → ℝ} {V : ℝ → E → E} {q k : ℝ → E → ℝ} {N δ : ℝ}

private noncomputable def correctedDeficit (ζ U : E → ℝ) (u : ℝ → E → ℝ)
    (N L δ t : ℝ) (x : E) : ℝ :=
  allowance N L * t - ζ x * deficit δ (U x - u t x)

private lemma deficit_test (hD : IsCompact D) (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q)
    (hU : Profile D N U) (hδ : 0 < δ) :
    WeightedTest D a b ζ u V q (correctedDeficit ζ U u N L δ) := by
  have ha := allowance_nonneg hN hL
  have hd := (deficit_smooth hδ).continuous
  constructor
  · exact fun x ↦ (continuousOn_const.mul (continuousOn_id' _)).sub
      (continuousOn_const.mul (hd.comp_continuousOn (continuousOn_const.sub (hu.time x))))
  · exact fun t ht ↦ continuous_const.sub (hζ.smooth.continuous.mul (hd.comp
      (hU.smooth.continuous.sub (hu.space t ht).continuous)))
  · refine ⟨allowance N L * max |a| |b| + L * N, ?_⟩
    intro t ht x hx
    obtain ⟨hp, hd', _⟩ := deficit_bounds hδ (U x - u t x)
    have h := hd'.trans (max_le ((sub_le_self _ (hu.nonneg t ht x)).trans
      (hU.bound x hx).1) hN)
    unfold correctedDeficit
    rw [Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg ha, abs_of_nonneg (hζ.nonneg x)]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_le_max_abs_abs ht.1 ht.2) ha)
      (mul_le_mul (hζ.bound x hx).1 h hp hL)
  · refine ⟨1, zero_le_one, ?_⟩
    intro s _ t _ hst x _
    have h := deficit_sub_le hδ (U x - u t x) (U x - u s x)
    rw [sub_sub_sub_cancel_left] at h
    unfold correctedDeficit
    linarith only [hst, mul_nonneg ha (sub_nonneg.mpr hst.le),
      mul_le_mul_of_nonneg_left h (hζ.nonneg x)]
  refine ⟨L, hL, ?_⟩
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hc := hu.coeff t ht
  let r := densityRate (u t) (V t) (q t)
  have hr : Continuous r := continuous_densityRate (hu.space t ht') hc.drift hc.reaction
  refine ⟨fun x ↦ allowance N L + ζ x * (deficitSlope δ (U x - u t x) * r x), ?_,
    continuous_const.add (hζ.smooth.continuous.mul
      (((continuous_deficitSlope hδ).comp
        (hU.smooth.continuous.sub (hu.space t ht').continuous)).mul hr)),
    integral_deficit_rate hD hδ hN hL (hu.space t ht') (hu.nonneg t ht') hU hζ hs hc, ?_⟩
  · intro x
    have hd' := (deficit_deriv hδ (U x - u t x)).comp_hasDerivWithinAt t
      ((hu.rate t ht x).const_sub (U x))
    have h := (((hasDerivAt_id' t).const_mul (allowance N L)).hasDerivWithinAt).fun_sub
      (hd'.const_mul (ζ x))
    simpa only [correctedDeficit, Function.comp_def, mul_one, mul_neg, sub_neg_eq_add, r] using h
  intro x hx
  obtain ⟨h1, h2⟩ := deficitSlope_mem hδ (U x - u t x)
  have h3 := mul_le_of_le_one_right (hζ.nonneg x) h2
  have h4 := mul_le_mul_of_nonneg_right (h3.trans (hζ.bound x hx).1) (abs_nonneg (r x))
  have h5 := mul_le_mul_of_nonneg_left (neg_le_abs (r x)) (mul_nonneg (hζ.nonneg x) h1)
  change -(allowance N L + ζ x * (deficitSlope δ (U x - u t x) * r x)) ≤ L * (1 + |r x|)
  linarith only [ha, h4, h5, hL]

private lemma weighted_drop_of_ordered (hD : IsCompact D) (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q)
    {s t : ℝ} (hp : Profile D N (u s)) (ht : t ∈ Icc a b)
    (horder : ∀ j, WeightedTest D a b ζ u V q j → (∫ x in D, j s x) ≤ ∫ x in D, j t x) :
    (∫ x in D, ζ x * max (u s x - u t x) 0) ≤ volume.real D * allowance N L * (t - s) := by
  let A := volume.real D * allowance N L * (t - s)
  have hl : Tendsto (fun δ : ℝ ↦ A + 3 * δ * ∫ x in D, ζ x) (𝓝[>] 0) (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).add
      ((tendsto_const_nhds (x := (3 : ℝ)) |>.mul (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0))).mul
          (tendsto_const_nhds (x := ∫ x in D, ζ x)))
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hz : 0 < δ := hδ
  have h := horder _ (deficit_test hD hL hN hζ hs hu hp hz)
  have c := hp.smooth.continuous.sub (hu.space t ht).continuous
  have hi := (hζ.smooth.continuous.mul ((deficit_smooth hz).continuous.comp c)).continuousOn
    |>.integrableOn_compact (μ := volume) hD
  have hj := hζ.smooth.continuous.continuousOn.integrableOn_compact (μ := volume) hD
  have hzero (x : E) : deficit δ (u s x - u s x) = 0 := by simp [deficit, hz.le]
  simp only [correctedDeficit, hzero, mul_zero, sub_zero] at h
  erw [setIntegral_const, integral_sub (integrableOn_const hD.measure_lt_top.ne) hi,
    setIntegral_const, smul_eq_mul, smul_eq_mul] at h
  have hcmp := setIntegral_mono_on
    ((hζ.smooth.continuous.mul (c.max continuous_const)).continuousOn.integrableOn_compact
      (μ := volume) hD) (hi.add (hj.const_mul (3 * δ))) hD.measurableSet
      (fun x _ ↦ show ζ x * max (u s x - u t x) 0 ≤
        ζ x * deficit δ (u s x - u t x) + 3 * δ * ζ x by
        rw [mul_comm (3 * δ), ← mul_add]
        exact mul_le_mul_of_nonneg_left (deficit_bounds hz _).2.2 (hζ.nonneg x))
  erw [integral_add hi (hj.const_mul (3 * δ)), integral_const_mul] at hcmp
  apply hcmp.trans
  apply add_le_add_left
  unfold A
  linarith only [h]

private lemma integral_max_bound (hD : IsCompact D) {f g : E → ℝ} {C r : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hp : ∀ x ∈ D, 0 ≤ g x) (h : ∀ x ∈ D, f x ≤ C * (r + g x)) :
    (∫ x in D, max (f x) 0) ≤ C * (volume.real D * r + ∫ x in D, g x) := by
  have hi : IntegrableOn (fun _ ↦ r) D := integrableOn_const hD.measure_lt_top.ne
  have hj := hg.continuousOn.integrableOn_compact (μ := volume) hD
  apply (setIntegral_mono_on ((hf.max continuous_const).continuousOn.integrableOn_compact hD)
    ((hi.add hj).const_mul C) hD.measurableSet
    (fun x hx ↦ max_le (h x hx) (mul_nonneg hC (add_nonneg hr (hp x hx))))).trans
  erw [integral_const_mul, integral_add hi hj, setIntegral_const, smul_eq_mul]

/-- On a compact spatial set, take a nonnegative weight supported there with
the bounds of `Profile D L` for `L ≥ 0`. For an evolution with the same coefficient
bound and a test satisfying `WeightedTest` on `[a,b]`, its spatial integral is
nondecreasing throughout the interval. The comparison is simultaneous over all tests,
including the corrected deficits for every profile and positive threshold. -/
public theorem weighted_comparison (hD : IsCompact D) (hL : 0 ≤ L) (hζ : Profile D L ζ)
    (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q)
    (hk : WeightedTest D a b ζ u V q k) :
    MonotoneOn (fun t ↦ ∫ x in D, k t x) (Icc a b) := by
  let ι := {j // WeightedTest D a b ζ u V q j}
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  obtain ⟨J, hJ, hc, hp⟩ := closed_profile_cover hD hu.time hu.space hu.nonneg
  refine test_integrals_monotone (μ := volume.restrict D) (f := fun i : ι ↦ i.val)
    hJ hc (fun i ↦ i.property.time) (fun i ↦ i.property.space) ?_ ?_ ⟨k, hk⟩
  · intro i
    obtain ⟨M, hm⟩ := i.property.bound
    exact ⟨fun _ ↦ M, integrable_const _, fun t ht ↦
      (ae_restrict_mem hD.measurableSet).mono fun x hx ↦ hm t ht x hx⟩
  intro n i
  obtain ⟨C, hC, hd⟩ := i.property.rate
  obtain ⟨B, hB, hb⟩ := i.property.drop
  let N : ℝ := 2 * n
  have hN : 0 ≤ N := by unfold N; positivity
  have hA := allowance_nonneg hN hL
  let X := C * (volume.real D * 1 + volume.real D * (N + (N * L + N * L) + N * L))
  let Y := B * (volume.real D + volume.real D * allowance N L)
  have hv : 0 ≤ volume.real D := measureReal_nonneg
  refine ⟨max X Y, le_max_of_le_left (by unfold X; positivity), ?_, ?_⟩
  · intro t ht ht'
    obtain ⟨d, hdt, hs', hi, hneg⟩ := hd t ht'
    have he := hu.coeff t ht'
    have hr := continuous_densityRate (hu.space t (hp n t ht).1) he.drift he.reaction
    refine ⟨d, hdt, hs', hs'.continuousOn.integrableOn_compact hD, hi, le_max_of_le_left ?_⟩
    apply (integral_max_bound hD hs'.neg hr.abs hC zero_le_one
      (fun _ _ ↦ abs_nonneg _) hneg).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (integral_abs_rate hD hN hL (hp n t ht).2 he)) hC
  intro s hsn t _ hs' ht hst horder
  have hw := weighted_drop_of_ordered hD hL hN hζ hs hu (hp n s hsn).2 ht
    (fun j hj ↦ horder ⟨j, hj⟩)
  have hg : Continuous (fun x ↦ ζ x * max (u s x - u t x) 0) := hζ.smooth.continuous.mul
    (((hu.space s hs').continuous.sub (hu.space t ht).continuous).max continuous_const)
  have hi := integral_max_bound hD ((i.property.space s hs').sub (i.property.space t ht))
    hg hB (sub_nonneg.mpr hst.le) (fun x _ ↦ mul_nonneg (hζ.nonneg x) (le_max_right _ _))
    (hb s hs' t ht hst)
  apply hi.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right X Y) (sub_nonneg.mpr hst.le))
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hB).trans
  unfold Y N
  exact le_of_eq (by ring)

/-- Uniform integrated deficit estimate. If the starting slice has profile bound `N ≥ 0`
and the evolution and compactly supported weight have bound `L ≥ 0` on a compact set,
the weighted drop positive part is bounded by area times the allowance times elapsed
time for any two ordered times in the interval. -/
public theorem weighted_drop (hD : IsCompact D) (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q)
    {s t : ℝ} (h₁ : s ∈ Icc a b) (h₂ : t ∈ Icc a b) (hst : s ≤ t)
    (hp : Profile D N (u s)) :
    (∫ x in D, ζ x * max (u s x - u t x) 0) ≤ volume.real D * allowance N L * (t - s) :=
  weighted_drop_of_ordered hD hL hN hζ hs hu hp h₂
    fun _ hj ↦ weighted_comparison hD hL hζ hs hu hj h₁ h₂ hst

end FluxLimitedChemotaxis
