/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth tests on domains with inward patches

An inward patch provides a family of translations for which mollification only samples
points inside the domain. On a bounded domain covered by such patches this gives smooth
approximation up to the boundary, with no zero-trace condition. We also approximate
positive parts, with zero gradient on the truncation level.
-/

namespace MathlibExt.Analysis.PDE.InwardPatches

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Convolution Pointwise
open ContinuousLinearMap (lsmul)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted

variable {d : ℕ} {Ω : Set (E d)}

/-- A finite open cover of the closure of `Ω`, each member admitting an open ball of
vectors whose segments, except for their starting points in that member of the closure,
lie in `Ω` up to and including unit time. -/
@[expose] public def HasInwardCover (Ω : Set (E d)) : Prop :=
  ∃ U : Finset (Set (E d)), closure Ω ⊆ (⋃ P ∈ U, P) ∧
    ∀ P ∈ U, IsOpen P ∧ ∃ a : E d, ∃ δ > 0,
      ∀ x ∈ closure Ω ∩ P, ∀ v ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • v ∈ Ω

private theorem inward_at {ρ : E d → ℝ} (hρ : ContDiff ℝ 1 ρ) (he : Ω = {x | ρ x < 0})
    (hr : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) {x : E d} (hx : x ∈ closure Ω) :
    ∃ P : Set (E d), x ∈ P ∧ IsOpen P ∧ ∃ a : E d, ∃ δ > 0,
      ∀ y ∈ closure Ω ∩ P, ∀ v ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, y + t • v ∈ Ω := by
  have hle : ∀ y ∈ closure Ω, ρ y ≤ 0 := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le hρ.continuous continuous_const)
    rw [he] at hy
    exact le_of_lt hy
  have hball {r : ℝ} {y w : E d} {s : ℝ} (hy : y ∈ ball x (r / 2))
      (hw : ‖w‖ < r / 2) (hs : s ∈ Icc (0 : ℝ) 1) : y + s • w ∈ ball x r := by
    have h := dist_triangle (y + s • w) y x
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.1] at h
    rw [mem_ball] at hy ⊢
    linarith [mul_le_of_le_one_left (norm_nonneg w) hs.2]
  rcases (hle x hx).eq_or_lt with hx₀ | hx₀
  · let L := fderiv ℝ ρ x
    have hn : L.toLinearMap ≠ 0 := fun e => hr x hx₀
      (ContinuousLinearMap.ext fun y => LinearMap.congr_fun e y)
    obtain ⟨a, ha⟩ := LinearMap.surjective_iff_ne_zero.mpr hn (-1)
    change fderiv ℝ ρ x a = -1 at ha
    have hd : Continuous (fun p : E d × E d => fderiv ℝ ρ p.1 p.2) :=
      ((hρ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
    have hl : {p : E d × E d | fderiv ℝ ρ p.1 p.2 < 0} ∈ 𝓝 (x, a) :=
      hd.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa only [ha] using neg_one_lt_zero))
    obtain ⟨U, hU, V, hV, hd'⟩ := mem_nhds_prod_iff.mp hl
    obtain ⟨r, hr', hu⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ, hδ, hv⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨c, hc, hcr⟩ := exists_pos_mul_lt (half_pos hr') (‖a‖ + δ)
    refine ⟨ball x (r / 2), mem_ball_self (half_pos hr'), isOpen_ball, c • a, ‖c‖ * δ,
      mul_pos (norm_pos_iff.mpr hc.ne') hδ, ?_⟩
    intro y hy w hw t ht
    rw [← smul_ball hc.ne'] at hw
    obtain ⟨v, hv', rfl⟩ := mem_smul_set.mp hw
    have hw' : ‖c • v‖ < r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_comm]
      refine lt_trans (mul_lt_mul_of_pos_right ?_ hc) hcr
      have hh := norm_le_norm_add_norm_sub a v
      rw [← dist_eq_norm, dist_comm] at hh
      linarith [mem_ball.mp hv']
    have hm : StrictAntiOn (fun s : ℝ => ρ (y + s • c • v)) (Icc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
        (hρ.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
        (fun s hs => ?_)
      have hneg : fderiv ℝ ρ (y + s • c • v) v < 0 :=
        hd' (show (y + s • c • v, v) ∈ U ×ˢ V from
          ⟨hu (hball hy.2 hw' (interior_subset hs)), hv hv'⟩)
      have h := ((hasDerivAt_id' s).smul_const (c • v)).const_add y
      rw [one_smul] at h
      have h' := ((hρ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h).deriv
      rw [Function.comp_def] at h'
      rw [h', map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hc hneg
    rw [he]
    exact lt_of_lt_of_le (hm (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self ht) ht.1)
      (by simpa using hle y hy.1)
  · obtain ⟨r, hr', hu⟩ := Metric.mem_nhds_iff.mp
      (hρ.continuous.continuousAt.preimage_mem_nhds (gt_mem_nhds hx₀))
    refine ⟨ball x (r / 2), mem_ball_self (half_pos hr'), isOpen_ball, 0, r / 2,
      half_pos hr', ?_⟩
    intro y hy v hv s hs
    rw [he]
    exact hu (hball hy.2 (mem_ball_zero_iff.mp hv) (Ioc_subset_Icc_self hs))

/-- A bounded strict negative sublevel of a `C¹` function with nonzero differential
on its zero set admits an inward cover. -/
public theorem exists_inward_cover (hΩ : Bornology.IsBounded Ω) {ρ : E d → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (he : Ω = {x | ρ x < 0})
    (hr : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) : HasInwardCover Ω := by
  classical
  let B := {P : Set (E d) | IsOpen P ∧ ∃ a : E d, ∃ δ > 0,
    ∀ y ∈ closure Ω ∩ P, ∀ v ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, y + t • v ∈ Ω}
  have hc : closure Ω ⊆ ⋃ P ∈ B, P := by
    intro x hx
    obtain ⟨P, hp, h⟩ := inward_at hρ he hr hx
    exact mem_iUnion₂.mpr ⟨P, h, hp⟩
  obtain ⟨U, hb, hf, hU⟩ := hΩ.isCompact_closure.elim_finite_subcover_image
    (c := id) (b := B) (fun _ hp => hp.1) hc
  exact ⟨hf.toFinset, by simpa using hU, fun P hp => hb (hf.mem_toFinset.mp hp)⟩

/-- Simultaneous `L²(Ω)` approximation of a scalar function and a family of partials
by compact smooth whole-space functions and their classical partials. -/
@[expose] public def Approximable (Ω : Set (E d)) (u : E d → ℝ) (D : Fin d → E d → ℝ) : Prop :=
  ∃ φ : ℕ → E d → ℝ, (∀ k, IsTestFunctionOn univ (φ k)) ∧
    Tendsto (fun k => eLpNorm (φ k - u) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - D i) 2
      (volume.restrict Ω)) atTop (𝓝 0)

-- For normalized bumps, Young's bound and a.e. convergence give strong convergence
-- by the parallelogram argument of InteriorH2Regularity. Translate the result in L².
private theorem shifted_limit {B : ℕ → ContDiffBump (0 : E d)}
    (hr : Tendsto (fun m => (B m).rOut) atTop (𝓝 0))
    (hb : ∀ m, (B m).rOut ≤ 2 * (B m).rIn) {v : E d → ℝ} (hv : MemLp v 2)
    {c : ℕ → E d} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm ((fun x => ((B m).normed volume ⋆[lsmul ℝ ℝ] v) (c m + x)) - v)
      2 volume) atTop (𝓝 0) := by
  let w (m : ℕ) := (B m).normed volume ⋆[lsmul ℝ ℝ] v
  have hK (m) : eLpNorm ((B m).normed volume) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (B m).continuous_normed.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (B m).integrable_normed]
    simp only [Real.norm_of_nonneg ((B m).nonneg_normed _), ContDiffBump.integral_normed,
      ENNReal.ofReal_one]
  have he (m) : eLpNorm (w m) 2 volume ≤ eLpNorm v 2 volume := by
    have hy := YoungConvolution.eLpNorm_convolution_le
      ((B m).continuous_normed (μ := volume)).aestronglyMeasurable hv.aestronglyMeasurable
      (p := 1) (q := 2) (r := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, hK, one_mul] at hy
    exact hy
  have hw (m) : MemLp (w m) 2 :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((he m).trans_lt hv.eLpNorm_lt_top)
  have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr
    (.of_forall hb) (hv.locallyIntegrable (by norm_num))
  have hd : eLpNorm (v + v) 2 volume = 2 * eLpNorm v 2 volume := by
    rw [← two_nsmul, eLpNorm_nsmul]; norm_num
  have hadd : Tendsto (fun m => eLpNorm (w m + v) 2 volume) atTop
      (𝓝 (eLpNorm (v + v) 2 volume)) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · exact Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m => ((hw m).add hv).aestronglyMeasurable)
        _ (hv.add hv).aestronglyMeasurable (ha.mono fun x hx => hx.add tendsto_const_nhds)
    · apply limsup_le_of_le (by isBoundedDefault)
      refine .of_forall fun m => (eLpNorm_add_le (by norm_num)).trans ?_
      rw [hd, two_mul]
      exact add_le_add (he m) le_rfl
  let a := hv.toLp v
  let b m := (hw m).toLp (w m)
  have hab (m) : ‖b m‖ ≤ ‖a‖ := by
    simp only [a, b, Lp.norm_toLp]
    exact ENNReal.toReal_mono hv.eLpNorm_ne_top (he m)
  have hn : Tendsto (fun m => ‖b m + a‖) atTop (𝓝 (2 * ‖a‖)) := by
    have hh := (ENNReal.tendsto_toReal (hv.add hv).eLpNorm_ne_top).comp hadd
    simp only [Function.comp_def, hd, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hh
    simpa only [b, a, ← MemLp.toLp_add, Lp.norm_toLp] using hh
  have hsq : Tendsto (fun m => ‖b m - a‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun m => sq_nonneg _)
      (g := fun m => (2 * ‖a‖) ^ 2 - ‖b m + a‖ ^ 2)
    · intro m
      nlinarith [parallelogram_law_with_norm ℝ (b m) a,
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hab m)]
    · have hh := (tendsto_const_nhds (x := (2 * ‖a‖) ^ 2)).sub (hn.pow 2)
      rw [sub_self] at hh
      exact hh
  have ht : Tendsto b atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have htr := ((DomAddAct.continuous_mk.tendsto _).comp hc).vadd ht
  simp only [Function.comp_apply, DomAddAct.mk_zero, zero_vadd, b, DomAddAct.mk_vadd_toLp] at htr
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun m => (hw m).comp_measurePreserving
    (measurePreserving_add_left volume (c m))) v hv).mp htr

-- The reflected kernel is an interior test, as in the local argument in Caccioppoli.
private theorem partial_inside (ho : IsOpen Ω) {u g : E d → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) {i : Fin d} (hg : IsWeakPartialDerivOn Ω i u g)
    (B : ContDiffBump (0 : E d)) (z : E d) (hz : closedBall z B.rOut ⊆ Ω) :
    partialDeriv i (B.normed volume ⋆[lsmul ℝ ℝ] Ω.indicator u) z =
      (B.normed volume ⋆[lsmul ℝ ℝ] Ω.indicator g) z := by
  let K := B.normed volume
  let v := EuclideanSpace.single i (1 : ℝ)
  let φ (y : E d) := K (z - y)
  have hK : ContDiff ℝ ∞ K := B.contDiff_normed
  have hKc : HasCompactSupport K := B.hasCompactSupport_normed
  have hφ : IsTestFunctionOn Ω φ := by
    refine ⟨hK.comp (contDiff_const.sub contDiff_id),
      hKc.comp_homeomorph (Homeomorph.subLeft z), (closure_minimal ?_ isClosed_closedBall).trans hz⟩
    intro y hy
    have hmem : z - y ∈ Function.support K := hy
    rw [show Function.support K = ball 0 B.rOut from B.support_normed_eq] at hmem
    simpa [dist_eq_norm_sub'] using (mem_ball_zero_iff.mp hmem).le
  have hd (y : E d) : partialDeriv i φ y = -fderiv ℝ K (z - y) v := by
    have hs : HasFDerivAt (fun w : E d => z - w) (-(ContinuousLinearMap.id ℝ (E d))) y :=
      ((hasFDerivAt_const z y).fun_sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
    change fderiv ℝ (K ∘ (z - ·)) y v = _
    rw [((hK.differentiable (by simp) _).hasFDerivAt.comp y hs).fderiv]
    simp
  have h := hg φ hφ
  simp only [hd, mul_neg, integral_neg, neg_inj] at h
  have hW := ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2
    hu).locallyIntegrable (by norm_num)
  have hcomm (w : E d → ℝ) : K ⋆[lsmul ℝ ℝ] w = w ⋆[lsmul ℝ ℝ] K := by
    funext y
    simp only [convolution_lsmul_swap (f := K), convolution_lsmul, smul_eq_mul]
    exact integral_congr_ae (.of_forall fun t => mul_comm _ _)
  rw [partialDeriv, hcomm, (hKc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hW
    (hK.of_le (by simp)) z).fderiv, convolution_precompR_apply _ hW (hKc.fderiv ℝ)
    (hK.continuous_fderiv (by simp)), hcomm]
  change (∫ y, Ω.indicator u y * fderiv ℝ K (z - y) v) = ∫ y, Ω.indicator g y * φ y
  rw [← integral_indicator ho.measurableSet, ← integral_indicator ho.measurableSet] at h
  simpa only [indicator_mul_left] using h

private theorem patch_approx (ho : IsOpen Ω) {P : Set (E d)} {a : E d} {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ x ∈ closure Ω ∩ P, ∀ v ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • v ∈ Ω)
    {u : E d → ℝ} {D : Fin d → E d → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (D i))
    {ζ : E d → ℝ} (hζ : IsTestFunctionOn P ζ) :
    Approximable Ω (ζ * u) (fun i => ζ * D i + partialDeriv i ζ * u) := by
  let t (m : ℕ) := 1 / ((m : ℝ) + 1)
  have ht (m) : 0 < t m := by unfold t; positivity
  have hlo : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c m := t m • a
  have hc : Tendsto c atTop (𝓝 0) := by simpa [c] using hlo.smul_const a
  let r m := t m * δ / 2
  have hr (m) : 0 < r m := half_pos (mul_pos (ht m) hδ)
  let B (m) : ContDiffBump (0 : E d) := ⟨r m / 2, r m, half_pos (hr m), half_lt_self (hr m)⟩
  have hlim : Tendsto (fun m => (B m).rOut) atTop (𝓝 0) := by
    simpa [B, r] using (hlo.mul_const δ).div_const 2
  have hb (m) : (B m).rOut ≤ 2 * (B m).rIn := by dsimp [B]; linarith
  let W (f : E d → ℝ) (m : ℕ) (x : E d) :=
    ((B m).normed volume ⋆[lsmul ℝ ℝ] Ω.indicator f) (c m + x)
  have hW (m) : ContDiff ℝ ∞ (W u m) :=
    ((B m).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (B m).contDiff_normed
      (((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 hu).locallyIntegrable
        (by norm_num))).comp (contDiff_const.add contDiff_id)
  have hball (m) {x} (hx : x ∈ Ω) (hp : x ∈ P) : closedBall (c m + x) (B m).rOut ⊆ Ω := by
    intro y hy
    have hmem : y - x ∈ t m • ball a δ := by
      rw [smul_ball (ht m).ne', Real.norm_of_nonneg (ht m).le, mem_ball, ← dist_add_right _ _ x,
        sub_add_cancel]
      exact (mem_closedBall.mp hy).trans_lt (half_lt_self (mul_pos (ht m) hδ))
    obtain ⟨v, hv, hv'⟩ := mem_smul_set.mp hmem
    have h₁ : t m ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    simpa only [hv', add_sub_cancel] using hin x ⟨subset_closure hx, hp⟩ v hv (t m) ⟨ht m, h₁⟩
  let μ := volume.restrict Ω
  have hmul {z f : E d → ℝ} (hz : Continuous z) (hs : HasCompactSupport z)
      (hf : MemLp f 2 μ) : Tendsto (fun m => eLpNorm (z * (W f m - f)) 2 μ) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hz
    have ht' := shifted_limit hlim hb
      ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 hf) hc
    have ht'' := ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) ht' (.inr (by finiteness))
    rw [mul_zero] at ht''
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht''
      (fun _ => bot_le) fun m => ?_
    rw [← eLpNorm_const_smul]
    refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := Ω)))
    have hm : Continuous (W f m) :=
      ((B m).hasCompactSupport_normed.continuous_convolution_left _ (B m).continuous_normed
        (((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 hf).locallyIntegrable
          (by norm_num))).comp (continuous_const.add continuous_id)
    apply eLpNorm_mono_ae (hz.aestronglyMeasurable.mul
      (hm.aestronglyMeasurable.sub hf.aestronglyMeasurable))
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    change ‖z x * (W f m x - f x)‖ ≤ ‖C • (W f m x - Ω.indicator f x)‖
    rw [indicator_of_mem hx, norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg _)
  refine ⟨fun m => ζ * W u m, fun m => ⟨hζ.1.mul (hW m), hζ.2.1.mul_right, subset_univ _⟩,
    by simpa only [mul_sub] using hmul hζ.1.continuous hζ.2.1 hu, ?_⟩
  intro i
  have hζ' : Continuous (partialDeriv i ζ) :=
    (hζ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have htot := (hmul hζ.1.continuous hζ.2.1 (hD i).1).add (hmul hζ' (hζ.2.1.fderiv_apply ℝ _) hu)
  rw [add_zero] at htot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htot
    (fun _ => bot_le) fun m => ?_
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le (by norm_num))
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  have he : ζ x * partialDeriv i (W u m) x = ζ x * W (D i) m x := by
    by_cases hp : x ∈ P
    · congr 1
      unfold partialDeriv W
      rw [fderiv_comp_add_left]
      exact partial_inside ho hu (hD i).2 (B m) _ (hball m hx hp)
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hp (hζ.2.2 h))]
  have hp : partialDeriv i (ζ * W u m) x =
      ζ x * partialDeriv i (W u m) x + partialDeriv i ζ x * W u m x := by
    unfold partialDeriv
    rw [fderiv_mul (hζ.1.differentiable (by simp) x) ((hW m).differentiable (by simp) x)]
    simp [mul_comm]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, hp, he, mul_sub]
  abel

private theorem sum_approx {ι : Type*} [Fintype ι] {ζ : ι → E d → ℝ}
    (ho : IsOpen Ω) (hζ : ∀ j, IsTestFunctionOn univ (ζ j))
    (hone : ∀ x ∈ Ω, ∑ j, ζ j x = 1) {u : E d → ℝ} {D : Fin d → E d → ℝ}
    (ha : ∀ j, Approximable Ω (ζ j * u) (fun i => ζ j * D i + partialDeriv i (ζ j) * u)) :
    Approximable Ω u D := by
  classical
  unfold Approximable at ha
  choose φ hφ hv hd using ha
  let ψ (m : ℕ) (x : E d) := ∑ j, φ j m x
  have hsum {w : ι → ℕ → E d → ℝ} {v : ι → E d → ℝ} {r : ℕ → E d → ℝ} {s : E d → ℝ}
      (he : ∀ m x, r m x = ∑ j, w j m x) (hs : ∀ x ∈ Ω, ∑ j, v j x = s x)
      (ht : ∀ j, Tendsto (fun m => eLpNorm (w j m - v j) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
      Tendsto (fun m => eLpNorm (r m - s) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    have ht' := tendsto_finsetSum Finset.univ (fun j _ => ht j)
    rw [Finset.sum_const_zero] at ht'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => bot_le) fun m => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae (g := ∑ j, (w j m - v j)) ?_))
      (eLpNorm_sum_le (by norm_num))
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, he, hs x hx]
  refine ⟨ψ, fun m => ⟨ContDiff.sum fun j _ => (hφ j m).1, ?_, subset_univ _⟩,
    hsum (fun _ _ => rfl) ?_ hv, fun i => hsum ?_ ?_ (fun j => hd j i)⟩
  · change HasCompactSupport (fun x => ∑ j, φ j m x)
    simpa only [← Finset.sum_apply] using
      (HasCompactSupport.finset_sum (s := Finset.univ) (f := fun j => φ j m)
        fun j _ => (hφ j m).2.1)
  · intro x hx
    simp [← Finset.sum_mul, hone x hx]
  · intro m x
    simp only [ψ, partialDeriv, fderiv_fun_sum (fun j _ => (hφ j m).1.differentiable (by simp) x),
      sum_apply]
  · intro x hx
    have hz : (fun y => ∑ j, ζ j y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [ho.mem_nhds hx] with y hy using hone y hy
    have hzero : ∑ j, partialDeriv i (ζ j) x = 0 := by
      have h := hz.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_fun_sum (fun j _ => (hζ j).1.differentiable (by simp) x)] at h
      simpa [partialDeriv] using congrArg (fun L : E d →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1)) h
    simp [Finset.sum_add_distrib, ← Finset.sum_mul, hone x hx, hzero]

/-- On a bounded open set with an inward cover, a function and its weak partials in
`L²` are simultaneous `L²` limits of compact smooth whole-space tests and their partials. -/
public theorem smooth_approx (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hc : HasInwardCover Ω) {u : E d → ℝ} {D : Fin d → E d → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (D i)) :
    Approximable Ω u D := by
  classical
  obtain ⟨U, hcov, hp⟩ := hc
  let O (j : U) : TopologicalSpace.Opens (E d) := ⟨j.val, (hp _ j.property).1⟩
  have hU : closure Ω ⊆ ⋃ j : U, (O j : Set (E d)) := by
    intro x hx
    obtain ⟨P, hP, hx'⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨P, hP⟩, hx'⟩
  obtain ⟨ζ, -, hs, h1⟩ := testFunction_partitionOfUnity hΩ.isCompact_closure hU
  refine sum_approx (ζ := fun j => ζ j) ho (fun j =>
    ⟨(ζ j).contDiff, (ζ j).hasCompactSupport, subset_univ _⟩)
    (fun _ hx => h1 _ (subset_closure hx)) fun j => ?_
  obtain ⟨a, δ, hδ, hin⟩ := (hp _ j.property).2
  exact patch_approx ho hδ hin hu hD ⟨(ζ j).contDiff, (ζ j).hasCompactSupport, hs j⟩

-- The transition factors may change with the approximants. Uniform boundedness
-- controls the moving part, and dominated convergence handles the fixed part.
private theorem weighted_limit {μ : Measure (E d)} {S : Set (E d)} (hS : NullMeasurableSet S μ)
    {f w : ℕ → E d → ℝ} {g : E d → ℝ} (hg : MemLp g 2 μ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (ht : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0))
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) {C : ℝ} (hc : ∀ n x, ‖w n x‖ ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (S.indicator (fun _ => 1) x))) :
    Tendsto (fun n => eLpNorm (w n * f n - S.indicator g) 2 μ) atTop (𝓝 0) := by
  let z n := w n * g - S.indicator g
  have hz (n) : AEStronglyMeasurable (z n) μ :=
    ((hw n).mul hg.aestronglyMeasurable).sub (hg.indicator hS).aestronglyMeasurable
  have hb (n x) : ‖z n x‖ ≤ (C + 1) * ‖g x‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Pi.mul_apply, norm_mul, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hc n x) (norm_nonneg _))
      (norm_indicator_le_norm_self _ _)
  have hi (n) : MemLp (z n) 2 μ := hg.of_le_mul (hz n) (Eventually.of_forall (hb n))
  have hs : Tendsto (fun n => ∫ x, ‖z n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => (C + 1) ^ 2 * g x ^ 2)
      (fun n => (hz n).norm.pow 2) (hg.integrable_sq.const_mul _)
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · simpa only [Real.norm_eq_abs, abs_pow, abs_abs, mul_pow, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (hb n x) 2
    · filter_upwards [hl] with x hx
      have he : S.indicator (fun _ => (1:ℝ)) x * g x = S.indicator g x := by
        by_cases h : x ∈ S <;> simp [h]
      have h := (((hx.mul_const (g x)).sub_const (S.indicator g x)).norm).pow 2
      rw [he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
      exact h
  have hz' : Tendsto (fun n => eLpNorm (z n) 2 μ) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hs)
    simp only [Real.sqrt_zero, ENNReal.ofReal_zero, Function.comp_apply] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change ENNReal.ofReal (Real.sqrt (∫ x, ‖z n x‖ ^ 2 ∂μ)) = eLpNorm (z n) 2 μ
    rw [(hi n).eLpNorm_eq_integral_rpow_norm (by simp) (by simp), Real.sqrt_eq_rpow]
    norm_num
  have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) ht (.inr (by finiteness))
  have htotal := hh.add hz'
  rw [mul_zero, add_zero] at htotal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal
    (fun _ => bot_le) fun n => ?_
  have he : w n * f n - S.indicator g = w n * (f n - g) + z n := by
    unfold z; rw [mul_sub]; abel
  rw [he]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ le_rfl)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hw n).mul ((hf n).sub hg.aestronglyMeasurable))
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc n x) (norm_nonneg _)

private theorem truncate_approx (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {u : E d → ℝ} {D : Fin d → E d → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω)) (ha : Approximable Ω u D) (k : ℝ) :
    Approximable Ω (fun x => max (u x - k) 0) (fun i => {x | k < u x}.indicator (D i)) := by
  classical
  let μ := volume.restrict Ω
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨φ, hφ, hv, hd⟩ := ha
  -- Choose the approximation error small compared to the ramp width.
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have htε := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at htε
  have hchoose (n : ℕ) : ∃ m ≥ n, eLpNorm ((n : ℝ) • (φ m - u)) 2 μ ≤ ENNReal.ofReal (ε n) := by
    have h := ENNReal.Tendsto.const_mul (a := ‖(n : ℝ)‖ₑ) hv (.inr (by finiteness))
    rw [mul_zero] at h
    obtain ⟨m, hm, he⟩ := ((eventually_ge_atTop n).and
      (h.eventually_lt_const (ENNReal.ofReal_pos.mpr (hε n)))).exists
    exact ⟨m, hm, by rw [eLpNorm_const_smul]; exact he.le⟩
  choose m hm he using hchoose
  have hs : Tendsto (fun n : ℕ => eLpNorm ((n : ℝ) • (φ (m n) - u) - (0 : E d → ℝ)) 2 μ)
      atTop (𝓝 0) := by
    simp only [sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htε (fun _ => bot_le) he
  obtain ⟨j, hj, hj'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by simp) hs).exists_seq_tendsto_ae
  have hjm := (tendsto_atTop_mono hm tendsto_id).comp hj.tendsto_atTop
  let a n := (j n : ℝ)
  let F n x := φ (m (j n)) x - k
  let L n x := a n * F n x
  let S := {x | k < u x}
  have hS : NullMeasurableSet S μ :=
    aestronglyMeasurable_const.nullMeasurableSet_lt hu.aestronglyMeasurable
  have hF (n) : ContDiff ℝ ∞ (F n) := (hφ _).1.sub contDiff_const
  have hL (n) : ContDiff ℝ ∞ (L n) := contDiff_const.mul (hF n)
  let θ := Real.smoothTransition
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  let Dθ (r : ℝ) := θ r + r * deriv θ r
  have hDθ : Continuous Dθ := hθ.continuous.add (continuous_id.mul
    (hθ.continuous_deriv (by simp)))
  have hneg (r) (hr : r < 0) : Dθ r = 0 := by
    have h : θ =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hr] with y hy using Real.smoothTransition.zero_of_nonpos
        (le_of_lt hy)
    simp [Dθ, h.deriv_eq, h.eq_of_nhds]
  have hpos (r) (hr : 1 < r) : Dθ r = 1 := by
    have h : θ =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hr] with y hy using Real.smoothTransition.one_of_one_le
        (le_of_lt hy)
    simp [Dθ, h.deriv_eq, h.eq_of_nhds]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hDθ.continuousOn (s := Icc 0 1))
  have hb (r) : ‖Dθ r‖ ≤ max C 1 := by
    rcases lt_or_ge r 0 with h|h
    · rw [hneg r h, norm_zero]; exact le_trans zero_le_one (le_max_right _ _)
    rcases lt_or_ge 1 r with h'|h'
    · rw [hpos r h', norm_one]; exact le_max_right _ _
    exact (hC r ⟨h, h'⟩).trans (le_max_left _ _)
  have hlim {b : ℝ → ℝ} (hbc : Continuous b) (hb₀ : b 0 = 0)
      (hbn : ∀ r < 0, b r = 0) (hbp : ∀ r > 1, b r = 1) :
      ∀ᵐ x ∂μ, Tendsto (fun n => b (L n x)) atTop (𝓝 (S.indicator (fun _ => 1) x)) := by
    filter_upwards [hj'] with x hx
    change Tendsto (fun n => a n * (φ (m (j n)) x - u x)) atTop (𝓝 0) at hx
    have htop : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop
    have heq (n) : L n x = a n * (u x - k) + a n * (φ (m (j n)) x - u x) := by
      unfold L F; ring
    rcases lt_trichotomy (u x) k with h|h|h
    · have ht : Tendsto (fun n => L n x) atTop atBot := by
        simp_rw [heq]; exact (htop.atTop_mul_const_of_neg (sub_neg.mpr h)).atBot_add hx
      rw [indicator_of_notMem (show x ∉ S from not_lt.mpr h.le)]
      exact tendsto_const_nhds.congr' ((ht.eventually (eventually_lt_atBot 0)).mono
        fun n hn => (hbn _ hn).symm)
    · rw [indicator_of_notMem (show x ∉ S from not_lt.mpr h.le)]
      rw [h] at hx
      exact hb₀ ▸ (hbc.tendsto 0).comp hx
    · have ht : Tendsto (fun n => L n x) atTop atTop := by
        simp_rw [heq]; exact (htop.atTop_mul_const (sub_pos.mpr h)).atTop_add hx
      rw [indicator_of_mem (show x ∈ S from h)]
      exact tendsto_const_nhds.congr' ((ht.eventually (eventually_gt_atTop 1)).mono
        fun n hn => (hbp _ hn).symm)
  obtain ⟨r, hr, hball⟩ := hΩ.subset_ball_lt 0 0
  let B : ContDiffBump (0 : E d) := ⟨r, r+1, hr, by linarith⟩
  let ψ n x := θ (L n x) * F n x
  let χ n := (⇑B) * ψ n
  have hone (n) {x} (hx : x ∈ Ω) : χ n =ᶠ[𝓝 x] ψ n := by
    filter_upwards [B.eventuallyEq_one_of_mem_ball (hball hx)] with y hy
    simp [χ, hy]
  refine ⟨χ, fun n => ⟨B.contDiff.mul ((hθ.comp (hL n)).mul (hF n)),
    B.hasCompactSupport.mul_right, subset_univ _⟩, ?_, ?_⟩
  · have he : Tendsto (fun n => eLpNorm (F n - (fun x => u x - k)) 2 μ) atTop (𝓝 0) := by
      refine (hv.comp hjm).congr' (Eventually.of_forall fun n => ?_)
      exact eLpNorm_congr_ae (Eventually.of_forall fun x => (sub_sub_sub_cancel_right _ _ _).symm)
    have ht := weighted_limit hS (hu.sub (memLp_const k))
      (fun n => (hF n).continuous.aestronglyMeasurable) he
      (fun n => (hθ.continuous.comp (hL n).continuous).aestronglyMeasurable)
      (C := 1) (fun n x => by
        rw [Function.comp_apply, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
      (hlim hθ.continuous Real.smoothTransition.zero (fun _ h =>
        Real.smoothTransition.zero_of_nonpos h.le)
        (fun _ h => Real.smoothTransition.one_of_one_le h.le))
    refine ht.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have heq : S.indicator (u - fun _ => k) x = max (u x - k) 0 := by
      by_cases h : k < u x
      · exact (indicator_of_mem (show x ∈ S from h) _).trans
          (max_eq_left (sub_nonneg.mpr h.le)).symm
      · exact (indicator_of_notMem (show x ∉ S from h) _).trans
          (max_eq_right (sub_nonpos.mpr (not_lt.mp h))).symm
    exact congrArg₂ (· - ·) (hone n hx).eq_of_nhds.symm heq
  · intro i
    have ht := weighted_limit hS (hD i) (fun n =>
      (((hφ _).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
      ((hd i).comp hjm) (fun n => (hDθ.comp (hL n).continuous).aestronglyMeasurable)
      (fun n x => hb _) (hlim hDθ (by simp [Dθ, θ]) hneg hpos)
    refine ht.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hdF := (hF n).differentiable (by simp) x
    have ht' := ((hθ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      (hdF.hasFDerivAt.const_mul (a n))).fderiv
    change Dθ (L n x) * partialDeriv i (φ (m (j n))) x - _ = partialDeriv i (χ n) x - _
    congr 1
    unfold partialDeriv
    rw [(hone n hx).fderiv_eq]
    change _ = fderiv ℝ ((θ ∘ L n) * F n) x _
    rw [fderiv_mul ((hθ.comp (hL n)).differentiable (by simp) x) hdF]
    change fderiv ℝ (θ ∘ L n) x = deriv θ (L n x) • (a n • fderiv ℝ (F n) x) at ht'
    rw [ht']
    simp only [Dθ, Function.comp_apply, add_apply, smul_apply, smul_eq_mul, L, F, fderiv_sub_const]
    ring

/-- For an `L²` function with all weak partials in `L²` on a bounded open set admitting
an inward cover, the excess over any real level and the partials cut off to the strict
superlevel set belong to `L²` and admit simultaneous smooth approximation. -/
public theorem positive_part (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hc : HasInwardCover Ω) {u : E d → ℝ} {D : Fin d → E d → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (D i)) (k : ℝ) :
    let v := fun x => max (u x - k) 0
    let G := fun i => {x | k < u x}.indicator (D i)
    MemLp v 2 (volume.restrict Ω) ∧
      (∀ i, MemLp (G i) 2 (volume.restrict Ω)) ∧ Approximable Ω v G := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  refine ⟨?_, ?_, truncate_approx ho hΩ hu (fun i => (hD i).1) (smooth_approx ho hΩ hc hu hD) k⟩
  · exact (hu.sub (memLp_const k)).sup (memLp_const 0)
  · intro i
    exact (hD i).1.indicator (aestronglyMeasurable_const.nullMeasurableSet_lt
      hu.aestronglyMeasurable)

end MathlibExt.Analysis.PDE.InwardPatches
