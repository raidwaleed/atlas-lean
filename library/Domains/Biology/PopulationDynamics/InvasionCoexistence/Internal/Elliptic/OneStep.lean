/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Elliptic.Comparison

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open MathlibExt.Probability.Diffusion.Frozen
open scoped NNReal ENNReal

variable {n : ℕ} {d : EcologicalCoefficients n 1} {K : ℝ≥0 → Kernel (State n 1) (State n 1)}

open Real MathlibExt.Probability.Diffusion

local notation "V" => Fin n → ℝ
local notation "X" => State n 1

namespace Localization

variable {χ : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (l : Localization d χ a)

include l in
private theorem measurable_average {s : ℝ} (hs : 0 < s) {f : (V) → ℝ} (hf : Continuous f) :
    Measurable (fun z : X => Frozen.average a f s (vec z)) := by
  have c : Continuous (fun p : (X) × (V) => density (a p.2) s (vec p.1) p.2) :=
    continuousOn_univ.mp (continuous_density (l.cont.comp continuous_snd).continuousOn
      (fun _ _ => l.pos _) continuousOn_const (fun _ _ => hs)
      (continuous_vec.comp continuous_fst).continuousOn continuousOn_snd)
  exact ((hf.comp continuous_snd).mul c).stronglyMeasurable.integral_prod_right.measurable

/- Mass lost in removing the cutoff is of order T by the same generator identity,
   now applied to the cutoff itself. -/
include l in
private theorem remove (hK : Solves d K) (x : X) (hx : χ (vec x) = 1) (T : ℝ≥0)
    {f : (V) → ℝ} (hf : Continuous f) (hb : ∀ y, |f y| ≤ 1) :
    (∫ z, χ (vec z) * f (vec z) ∂K T x) - l.L * T ≤ ∫ z, f (vec z) ∂K T x := by
  have := hK.markov
  have e := hK.dynkin (fun _ => χ) (fun _ => ⟨l.smooth, l.support⟩) T x
  have c : 1 - (∫ z, χ (vec z) ∂K T x) ≤ l.L * T := by
    have h : |∫ s in (0 : ℝ)..(T : ℝ), ∫ z, d.generator (fun _ => χ) z ∂K s.toNNReal x| ≤
        l.L * T := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := l.L) ?_).trans_eq ?_
      · intro t _
        exact (norm_integral_le_of_norm_le_const (C := l.L) (.of_forall l.gen)).trans_eq (by simp)
      · rw [sub_zero, abs_of_nonneg T.coe_nonneg]
    change (∫ z, χ (vec z) ∂K T x) = χ (vec x) + _ at e
    rw [e, hx]
    linarith [(abs_le.mp h).1]
  have i (g : (V) → ℝ) (hg : Continuous g) (h : ∀ y, |g y| ≤ 1) :
      Integrable (fun z => g (vec z)) (K T x) :=
    .of_bound (hg.comp continuous_vec).aestronglyMeasurable 1 (.of_forall fun _ => h _)
  have b (y) : |χ y| ≤ 1 := (abs_of_nonneg (l.unit y).1).trans_le (l.unit y).2
  have ic := i χ l.smooth.continuous b
  have ip := i (fun y => χ y * f y) (l.smooth.continuous.mul hf) (fun y => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hb y)).trans (b y))
  have le : (∫ z, χ (vec z) * f (vec z) - f (vec z) ∂K T x) ≤ ∫ z, 1 - χ (vec z) ∂K T x := by
    refine integral_mono (ip.sub (i f hf hb)) ((integrable_const _).sub ic) fun z => ?_
    change χ (vec z) * f (vec z) - f (vec z) ≤ 1 - χ (vec z)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (l.unit (vec z)).2)
      (show 0 ≤ f (vec z) + 1 by linarith [(abs_le.mp (hb (vec z))).1])]
  rw [integral_sub ip (i f hf hb), integral_sub (integrable_const _) ic, integral_const,
    probReal_univ, one_smul] at le
  linarith

variable [Nonempty (Fin n)]

/- Let the regularized terminal time decrease to the transition time, using
   the common mass bound on destination-frozen averages for domination. -/
include l in
private theorem lower (hd : Regular d) (hK : Solves d K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ≥0, T ≤ 1 → ∀ x : X, χ (vec x) = 1 →
      ∀ f : (V) → ℝ, Continuous f → HasCompactSupport f → (∀ y, |f y| ≤ 1) →
        (∫ z, f (vec x + √(T : ℝ) • z) * density (a (vec x)) 1 0 z) - C * √(T : ℝ) ≤
          ∫ z, f (vec z) ∂K T x := by
  have := hK.markov
  obtain ⟨D, hD, e⟩ := l.compare hd hK
  obtain ⟨B, hB, b⟩ := average_error l.compact l.pd l.mem l.nonneg l.lip
  have hL := l.nonneg
  refine ⟨B + 2 * D + l.L, by positivity, ?_⟩
  intro T ht x hx f hf hk hb
  have hT : (T : ℝ) ≤ 1 := by exact_mod_cast ht
  let Y (u : ℝ) (z : X) := χ (vec z) * Frozen.average a f (√(u - T)) (vec z)
  let g (u : ℝ) := ∫ z, f (vec x + √u • z) * density (a (vec x)) 1 0 z
  have cg : Continuous g := (continuous_rescaled (l.pos _) hf hb (vec x)).comp continuous_sqrt
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (T : ℝ)) (𝓝 (T : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun u : ℝ => √(u - T)) (𝓝[>] (T : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (hu.sub_const (T : ℝ)).sqrt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u h using sqrt_pos.mpr (sub_pos.mpr h)
  have ev : ∀ᶠ u in 𝓝[>] (T : ℝ), (T : ℝ) < u ∧ u ≤ 2 := by
    filter_upwards [self_mem_nhdsWithin, hu.eventually (ge_mem_nhds (by linarith : (T : ℝ) < 2))]
      with u h₁ h₂ using ⟨h₁, h₂⟩
  have tl : Tendsto (fun u => ∫ z, Y u z ∂K T x) (𝓝[>] (T : ℝ))
      (𝓝 (∫ z, χ (vec z) * f (vec z) ∂K T x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1 + B * 2) ?_ ?_
      (integrable_const _) (.of_forall fun z => ?_)
    · filter_upwards [ev] with u h
      exact (((l.smooth.continuous.comp continuous_vec).measurable.mul
        (l.measurable_average (sqrt_pos.mpr (sub_pos.mpr h.1)) hf))).aestronglyMeasurable
    · filter_upwards [ev] with u h
      refine .of_forall fun z => ?_
      have h₁ : √(u - T) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [T.coe_nonneg, h.2]⟩
      unfold Y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (l.unit _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (l.unit _).2).trans
        ((b _ (sqrt_pos.mpr (sub_pos.mpr h.1)) (vec z) f hf hb).2.trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hB)))
    · exact ((terminal l.compact l.pd l.mem l.nonneg l.lip hf hb (vec z)).comp hs).const_mul _
  have start := ((cg.tendsto T).mono_left nhdsWithin_le_nhds).sub (hu.sqrt.const_mul (B + 2 * D))
  have hle : g T - (B + 2 * D) * √(T : ℝ) ≤ ∫ z, χ (vec z) * f (vec z) ∂K T x := by
    refine le_of_tendsto_of_tendsto start tl ?_
    filter_upwards [ev] with u h
    have b' : -(B * √u) ≤ Frozen.average a f (√u) (vec x) - g u :=
      (abs_le.mp (b _ (sqrt_pos.mpr (T.coe_nonneg.trans_lt h.1)) (vec x) f hf hb).1).1
    exact le_trans (by linarith only [b']) (e x hx T u h.1 h.2 f hf hk hb)
  have hT' : (T : ℝ) ≤ √(T : ℝ) := by
    rw [le_sqrt T.coe_nonneg T.coe_nonneg]
    exact pow_le_of_le_one T.coe_nonneg hT (by decide)
  change g T - _ ≤ _
  linarith only [hle, l.remove hK x hx T hf hb, mul_le_mul_of_nonneg_left hT' hL]

end Localization

/- Uniformly on an interior box, a short transition in the original density coordinates
   differs by O(√T) from a Gaussian with covariance frozen at the start. -/
theorem one_step (hn : 0 < n) (hd : Regular d) (hK : Solves d K) (h : d.Nondegenerate)
    {v : Fin n → ℝ} {R R' : ℝ} (hR : 0 < R) (hR' : R < R')
    (hp : ∀ w ∈ closedBall v R', ∀ i, 0 < w i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ≥0, T ≤ 1 →
      ∀ x : State n 1, vec x ∈ closedBall v R → ∀ f : (Fin n → ℝ) → ℝ, Continuous f →
        HasCompactSupport f → (∀ z, |f z| ≤ 1) →
          |(∫ y, f (vec y) ∂K T x) -
            ∫ z, f (vec x + √(T : ℝ) • z) * density (cov d x) 1 0 z| ≤ C * √(T : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨χ, a, ⟨l⟩, hχ⟩ := localize hd h hR hR' hp
  obtain ⟨C, hC, e⟩ := l.lower hd hK
  refine ⟨C, hC, ?_⟩
  intro T ht x hx f hf hk hb
  have hx' := hχ _ hx
  have he : a (vec x) = cov d x := l.agree x (subset_tsupport χ (hx'.trans_ne one_ne_zero))
  have h₁ := e T ht x hx' f hf hk hb
  have h₂ := e T ht x hx' (-f) hf.neg hk.neg (fun z => by simpa using hb z)
  simp only [Pi.neg_apply, neg_mul, integral_neg, he] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic
