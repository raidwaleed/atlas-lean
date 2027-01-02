/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Wiman
public import MathlibExt.Analysis.HadamardConvexityEquality
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import MathlibExt.Analysis.Complex.Wiman.MaximumModulusAttained
import MathlibExt.Analysis.Complex.Wiman.MaximumTermTendsToInfinity
import MathlibExt.Analysis.Complex.Wiman.MaximumTermLeModulus
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Logarithmic maximum modulus and its levels

Remove the zero at the origin before taking logarithmic coordinates. Three lines applied to
an exponential pullback gives convexity. The inverse images of a geometric progression then
provide bands with a linear upper bound on their width.
-/

open Complex Set Filter Metric Topology
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {F : ℂ → ℂ} {L : ℝ → ℝ}

/-- The logarithm of the Wiman maximum modulus at radius `exp x`. -/
public abbrev height := HadamardConvexityEqualityWanted.logMaxModulus

/-- The Wiman maximum modulus of a transcendental entire function tends to infinity. -/
public lemma modulus_tendsto (hF : Differentiable ℂ F) (ht : IsTranscendental F) :
    Tendsto (wimanMaximumModulus F) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_wimanMaximumTerm_atTop F hF ht)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact wimanMaximumTerm_le_wimanMaximumModulus F hF hr

private lemma factor_zero (hF : Differentiable ℂ F) (ht : IsTranscendental F) :
    ∃ (g : ℂ → ℂ) (n : ℕ), Differentiable ℂ g ∧ g 0 ≠ 0 ∧ ∀ z, F z = z ^ n * g z := by
  have hne : ¬∀ᶠ z in 𝓝 (0 : ℂ), F z = 0 := by
    intro hz
    have he := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (f := F) (g := fun _ => (0 : ℂ)) (𝕜 := ℂ) (fun z _ => hF.analyticAt z)
      analyticOnNhd_const isPreconnected_univ (mem_univ 0) hz
    exact ht ⟨0, fun z => by simpa using he (mem_univ z)⟩
  obtain ⟨n, f, ha, hf, he⟩ := (hF.analyticAt 0).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  simp only [sub_zero, smul_eq_mul] at he
  let g := fun z : ℂ => if z = 0 then f 0 else F z / z ^ n
  have he' : g =ᶠ[𝓝 0] f := by
    filter_upwards [he] with z hz
    by_cases h : z = 0
    · simp [g, h]
    · simp only [g, ite_eq_right h, hz, mul_div_cancel_left₀ _ (pow_ne_zero n h)]
  refine ⟨g, n, ?_, by simpa [g] using hf, ?_⟩
  · intro z
    by_cases h : z = 0
    · subst z
      exact ha.differentiableAt.congr_of_eventuallyEq he'
    · have hpow : DifferentiableAt ℂ (fun u : ℂ => u ^ n) z := by fun_prop
      refine ((hF z).div hpow (pow_ne_zero n h)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds h] with u hu
      simp [g, hu]
  · intro z
    by_cases h : z = 0
    · subst z
      simpa [g] using he.self_of_nhds
    simp [g, h, mul_div_cancel₀ _ (pow_ne_zero n h)]

/-- From a transcendental entire function one can remove the zero at the origin to obtain a
transcendental entire function nonzero at zero, with no larger modulus or maximum modulus at
points of norm at least one. -/
public lemma remove_zero (hF : Differentiable ℂ F) (ht : IsTranscendental F) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ IsTranscendental g ∧ g 0 ≠ 0 ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ → ‖g z‖ ≤ ‖F z‖ ∧ wimanMaximumModulus g ‖z‖ ≤ wimanMaximumModulus F ‖z‖ := by
  obtain ⟨g, n, hg, hg0, he⟩ := factor_zero hF ht
  have hle (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖g z‖ ≤ ‖F z‖ := by
    rw [he, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)
  refine ⟨g, hg, ?_, hg0, fun z hz => ⟨hle z hz, ?_⟩⟩
  · rintro ⟨p, hp⟩
    exact ht ⟨Polynomial.X ^ n * p, fun z => by simp [he, hp]⟩
  · obtain ⟨w, hw, heq, -⟩ := exists_mem_sphere_eq_wimanMaximumModulus g hg (norm_nonneg z)
    rw [mem_sphere, dist_zero_right] at hw
    rw [heq]
    exact (hle _ (hz.trans hw.ge)).trans (norm_le_wimanMaximumModulus hF.continuous hw)

/-- By `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`, an entire function
bounded on the closed strip `a ≤ Re z ≤ b`, `a < b`, with bounds `exp u` and `exp v` on its
boundary lines is bounded by the exponential of the linear interpolation of `u` and `v`. -/
public lemma strip_bound (hF : Differentiable ℂ F) {a b u v M : ℝ} (hab : a < b)
    (hM : ∀ z : ℂ, z.re ∈ Icc a b → ‖F z‖ ≤ M)
    (hu : ∀ z : ℂ, z.re = a → ‖F z‖ ≤ Real.exp u)
    (hv : ∀ z : ℂ, z.re = b → ‖F z‖ ≤ Real.exp v) {z : ℂ} (hz : z.re ∈ Icc a b) :
    ‖F z‖ ≤ Real.exp (u + (v - u) * ((z.re - a) / (b - a))) := by
  have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := F) (z := z)
    hab hz hF.differentiableOn.diffContOnCl
    ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact hM w hw⟩ hu hv
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at h
  exact h.trans_eq (congrArg Real.exp (by ring))

private lemma on_disk (hF : Differentiable ℂ F) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z‖ ≤ wimanMaximumModulus F r := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0 : ℂ)) (r := r))
    hF.differentiableOn.diffContOnCl ?_ ?_
  · rw [frontier_ball 0 hr.ne']
    intro w hw
    rw [mem_sphere, dist_zero_right] at hw
    exact norm_le_wimanMaximumModulus hF.continuous hw
  rwa [closure_ball 0 hr.ne', mem_closedBall, dist_zero_right]

private lemma height_exp (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) (x : ℝ) :
    Real.exp (height F x) = wimanMaximumModulus F (Real.exp x) := by
  exact Real.exp_log ((norm_pos_iff.mpr h0).trans_le
    (on_disk hF (Real.exp_pos x) (by simp [(Real.exp_pos x).le])))

private lemma height_convex (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) :
    ConvexOn ℝ univ (height F) := by
  refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_univ, fun x y z _ _ hxy hyz => ?_⟩
  obtain ⟨w, hw, he, -⟩ := exists_mem_sphere_eq_wimanMaximumModulus F hF (Real.exp_pos y).le
  rw [mem_sphere, dist_zero_right] at hw
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ Real.exp_pos y)
  have hl : (log w).re = y := by rw [log_re, hw, Real.log_exp]
  have hbound (a : ℝ) (p : ℂ) (hp : p.re = a) : ‖(F ∘ exp) p‖ ≤ Real.exp (height F a) := by
    rw [height_exp hF h0]
    exact norm_le_wimanMaximumModulus hF.continuous ((norm_exp p).trans (congrArg Real.exp hp))
  have hs := strip_bound (hF.comp differentiable_exp) (hxy.trans hyz)
    (M := wimanMaximumModulus F (Real.exp z))
    (fun p hp => on_disk hF (Real.exp_pos _) ((norm_exp p).le.trans (Real.exp_le_exp.mpr hp.2)))
    (hbound x) (hbound z) (z := log w) (by rw [hl]; exact ⟨hxy.le, hyz.le⟩)
  rw [Function.comp_apply, exp_log hw', hl, ← he, ← height_exp hF h0, Real.exp_le_exp] at hs
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  have hp := sub_pos.mpr (hxy.trans hyz)
  field_simp at hs
  linarith

/-- For a transcendental entire function nonzero at zero the logarithmic maximum modulus is
convex and nondecreasing on the whole real line, tends to infinity, and its exponential bounds
the modulus of the exponential pullback on each vertical line. -/
public theorem growth (hF : Differentiable ℂ F) (ht : IsTranscendental F) (h0 : F 0 ≠ 0) :
    ConvexOn ℝ univ (height F) ∧ Monotone (height F) ∧ Tendsto (height F) atTop atTop ∧
      ∀ z : ℂ, ‖(F ∘ exp) z‖ ≤ Real.exp (height F z.re) := by
  refine ⟨height_convex hF h0, ?_, Real.tendsto_log_atTop.comp
    ((modulus_tendsto hF ht).comp Real.tendsto_exp_atTop), ?_⟩
  · intro x y hxy
    rw [← Real.exp_le_exp, height_exp hF h0, height_exp hF h0]
    obtain ⟨z, hz, he, -⟩ := exists_mem_sphere_eq_wimanMaximumModulus F hF (Real.exp_pos x).le
    rw [mem_sphere, dist_zero_right] at hz
    rw [he]
    exact on_disk hF (Real.exp_pos _) (hz.le.trans (Real.exp_le_exp.mpr hxy))
  · intro z
    rw [height_exp hF h0]
    exact norm_le_wimanMaximumModulus hF.continuous (norm_exp z)

private lemma inverse_linear (hc : ConvexOn ℝ univ L) (hm : Monotone L)
    (ht : Tendsto L atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ x : ℝ, L x = B → x ≤ C * B := by
  obtain ⟨a, ha⟩ := (ht.eventually_ge_atTop (L 0 + 1)).exists
  have hp : 0 < a := hm.reflect_lt (by linarith)
  refine ⟨2 * a, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (L a), eventually_ge_atTop (-L 0)] with B hb hb'
  intro x hx
  have hax : a < x := hm.reflect_lt (by rwa [hx])
  have h := hc.secant_mono_aux1 (mem_univ _) (mem_univ _) hp hax
  rw [hx] at h
  linarith [mul_le_mul_of_nonneg_left ha (hp.trans hax).le,
    mul_le_mul_of_nonneg_left hb' hp.le]

/-- For a nondecreasing convex function on `ℝ` tending to infinity, a cutoff `Q` and ratio
`l > 1`, every sufficiently large starting height `B` admits strictly increasing abscissas
above `Q` with heights `B l^n`. The width over two steps is at most a fixed positive constant
times the starting height of those steps. The abscissas tend to infinity. -/
public theorem levels (hc : ConvexOn ℝ univ L) (hm : Monotone L) (ht : Tendsto L atTop atTop)
    (Q : ℝ) {l : ℝ} (hl : 1 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∃ X : ℕ → ℝ, StrictMono X ∧ Tendsto X atTop atTop ∧
      (∀ i, Q < X i) ∧ (∀ i, L (X i) = B * l ^ i) ∧
      ∀ i, X (i + 2) - X i ≤ C * (B * l ^ i) := by
  obtain ⟨C, hC, hlin⟩ := inverse_linear hc hm ht
  have hp : 0 < l := by linarith
  refine ⟨C * l ^ 2, by positivity, ?_⟩
  obtain ⟨D, hD⟩ := eventually_atTop.1 hlin
  filter_upwards [eventually_gt_atTop (L (max Q 0)), eventually_gt_atTop 0,
    eventually_ge_atTop D] with B hB hb hbd
  have hb' (i : ℕ) : B ≤ B * l ^ i := le_mul_of_one_le_right hb.le (one_le_pow₀ hl.le)
  have haux (i : ℕ) : ∃ x, L x = B * l ^ i := by
    obtain ⟨y, hy⟩ := (ht.eventually_ge_atTop (B * l ^ i)).exists
    have hy' := hm.reflect_lt ((hB.trans_le (hb' i)).trans_le hy)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hy'.le
      (hc.continuousOn isOpen_univ |>.mono (subset_univ _)) ⟨(hB.trans_le (hb' i)).le, hy⟩
    exact ⟨x, hx⟩
  choose X hX using haux
  have hx (i) : max Q 0 < X i := hm.reflect_lt (by rw [hX]; exact hB.trans_le (hb' i))
  refine ⟨X, ?_, ?_, fun i => (le_max_left _ _).trans_lt (hx i), hX, ?_⟩
  · refine strictMono_nat_of_lt_succ fun i => hm.reflect_lt ?_
    rw [hX, hX, pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (by positivity) hl
  · apply Filter.tendsto_atTop.2
    intro a
    have h := (tendsto_pow_atTop_atTop_of_one_lt hl).const_mul_atTop hb
    filter_upwards [h.eventually (eventually_gt_atTop (L a))] with i hi
    exact (hm.reflect_lt (by rw [hX]; exact hi : L a < L (X i))).le
  · intro i
    have hh := hD _ (hbd.trans (hb' (i + 2))) _ (hX (i + 2))
    rw [pow_add] at hh
    linarith [(le_max_right Q 0).trans_lt (hx i)]

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
