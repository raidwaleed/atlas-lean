/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Elliptic.OneStep
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Accessible
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import MathlibExt.InformationTheory.TotalVariationProduct
import MathlibExt.Probability.TotalVariationTestFunctions

/-!
# Common mass after one short step

Take a nondegenerate diffusion with a single mode and starts in a fixed box strictly inside the
orthant. At time `s²`, for small `s`, the law of the densities is within `C s` in total variation
of a Gaussian law, whose covariance is `s²` times the covariance at the start. From any start in
the box within `2 s` of a point `y`, that Gaussian law dominates one constant density on the ball
of radius `s` at `y`, whose mass does not depend on `s`. So for small `s` the ball is reached, and
the laws overlap, with one constant.
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open MathlibExt.InformationTheory.MeasurePinsker MathlibExt.InformationTheory.TotalVariationProduct
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Probability.Diffusion.Frozen
open scoped NNReal ENNReal

variable {n : ℕ} {d : EcologicalCoefficients n 1} {K : ℝ≥0 → Kernel (State n 1) (State n 1)}

/- Continuous tests with compact support already detect the variation distance of two laws. -/
private theorem tvDist_le_of_tests {μ ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {b : ℝ} (h : ∀ f : (Fin n → ℝ) → ℝ, Continuous f →
      HasCompactSupport f → (∀ z, |f z| ≤ 1) → (∫ z, f z ∂μ) - ∫ z, f z ∂ν ≤ b) :
    tvDist μ ν ≤ b := by
  obtain ⟨g, hg, hb, e⟩ := (isGreatest_integral_sub_integral (μ := μ) (ν := ν)).1
  rw [tvDist_eq_two_mul_totalVariationDist, e]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hi (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ] : Integrable g ρ :=
    .of_bound hg.aestronglyMeasurable 1 (.of_forall hb)
  obtain ⟨u, hu, hd, hc, hiu⟩ := (hi (μ + ν)).exists_hasCompactSupport_integral_sub_le hε
  -- Clamping the approximation to `[-1, 1]` moves it closer to `g`.
  let f (z : Fin n → ℝ) : ℝ := max (-1) (min 1 (u z))
  have hf : Continuous f := by fun_prop
  have hf₁ (z : Fin n → ℝ) : |f z| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hfs : HasCompactSupport f := hu.comp_left (g := fun t => max (-1) (min 1 t)) (by simp)
  have hfg (z : Fin n → ℝ) : ‖g z - f z‖ ≤ ‖g z - u z‖ := by
    have := abs_le.mp (hb z)
    simp only [f, Real.norm_eq_abs]
    grind
  have hj (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ] (h : Integrable u ρ) :
      |(∫ z, g z ∂ρ) - ∫ z, f z ∂ρ| ≤ ∫ z, ‖g z - u z‖ ∂ρ := by
    rw [← integral_sub (hi ρ) (.of_bound hf.aestronglyMeasurable 1 (.of_forall hf₁))]
    exact norm_integral_le_of_norm_le ((hi ρ).sub h).norm (.of_forall hfg)
  have hμ := hiu.left_of_add_measure
  have hν := hiu.right_of_add_measure
  rw [integral_add_measure (f := fun z => ‖g z - u z‖) ((hi μ).sub hμ).norm
    ((hi ν).sub hν).norm] at hd
  linarith [h f hf hfs hf₁, (abs_le.mp (hj μ hμ)).2, (abs_le.mp (hj ν hν)).1]

/- The Gaussian law with mean `x` and covariance `s² A`. -/
private noncomputable def gaussian (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (x : Fin n → ℝ) :
    Measure (Fin n → ℝ) := volume.withDensity fun y => ENNReal.ofReal (density A s x y)

section Gaussian

variable {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {s : ℝ} (hs : 0 < s) (x : Fin n → ℝ)
include hA hs

/- The Gaussian law is a probability. -/
private theorem gaussian_prob : IsProbabilityMeasure (gaussian A s x) := by
  refine ⟨?_⟩
  have hi : Integrable (density A s x) := .of_integral_ne_zero (by
    rw [integral_density hA hs]; exact one_ne_zero)
  rw [gaussian, withDensity_apply _ .univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => (density_pos hA hs x y).le),
    integral_density hA hs, ENNReal.ofReal_one]

/- Its means, in the variable that has unit scale. -/
private theorem integral_gaussian (f : (Fin n → ℝ) → ℝ) :
    ∫ y, f y ∂gaussian A s x = ∫ z, f (x + s • z) * density A 1 0 z := by
  rw [← rescale f x hs, gaussian, integral_withDensity_eq_integral_toReal_smul
    (continuous_fixed hA hs x).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change (ENNReal.ofReal (density A s x y)).toReal • f y = _
  rw [ENNReal.toReal_ofReal (density_pos hA hs x y).le, smul_eq_mul, mul_comm]

omit hA in
/- Where the unit density is at least `m` on the ball of radius `3`, the law started within `2 s`
of `y` dominates the constant density `m / sⁿ` on the ball of radius `s` at `y`. -/
private theorem le_gaussian {m : ℝ} (hm : ∀ z, ‖z‖ ≤ 3 → m ≤ density A 1 0 z) {y : Fin n → ℝ}
    (hy : dist x y ≤ 2 * s) :
    ENNReal.ofReal ((s ^ n)⁻¹ * m) • volume.restrict (ball y s) ≤ gaussian A s x := by
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [gaussian, withDensity_apply _ hB, smul_apply, Measure.restrict_apply hB, smul_eq_mul,
    ← setLIntegral_const]
  refine (setLIntegral_mono' (hB.inter measurableSet_ball) fun z hz => ENNReal.ofReal_le_ofReal ?_)
    |>.trans (lintegral_mono_set inter_subset_left)
  have e : density A s x z = (s ^ n)⁻¹ * density A 1 0 (s⁻¹ • (z - x)) := by simp [density]
  rw [e]
  refine mul_le_mul_of_nonneg_left (hm _ ?_) (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs,
    ← dist_eq_norm]
  linarith [dist_triangle_right z x y, mem_ball.mp hz.2]

end Gaussian

/- The mass of that constant density does not depend on the radius `s`. -/
private theorem mass_real {s : ℝ} (hs : 0 < s) {m : ℝ} (hm : 0 ≤ m) {y : Fin n → ℝ}
    {B : Set (Fin n → ℝ)} (hB : ball y s ⊆ B) :
    (ENNReal.ofReal ((s ^ n)⁻¹ * m) • volume.restrict (ball y s)).real B = 2 ^ n * m := by
  rw [measureReal_ennreal_smul_apply, measureReal_def, Measure.restrict_apply_superset hB,
    Real.volume_pi_ball y hs, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), Fintype.card_fin, mul_pow]
  field_simp

/- The unit density is bounded below on a ball, uniformly over the starts in a box. -/
private theorem exists_lower (hd : Regular d) (h : d.Nondegenerate) {v : Fin n → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hp : ∀ w ∈ closedBall v R, ∀ i, 0 < w i) : ∃ m : ℝ, 0 < m ∧
      ∀ x : State n 1, vec x ∈ closedBall v R → ∀ z, ‖z‖ ≤ 3 → m ≤ density (cov d x) 1 0 z := by
  have hc : IsCompact (closedBall v R ×ˢ closedBall (0 : Fin n → ℝ) 3) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hpos (p : (Fin n → ℝ) × (Fin n → ℝ)) (hq : p ∈ closedBall v R ×ˢ closedBall 0 3) :
      (cov d (point p.1)).PosDef :=
    cov_pos h fun i => by simpa [vec, point, coords] using hp _ hq.1 i
  obtain ⟨p, hq, hmin⟩ := hc.exists_isMinOn ⟨(v, 0), mem_closedBall_self hR,
    mem_closedBall_self (by norm_num)⟩ (continuous_density
      ((continuous_cov hd).comp (continuous_point.comp continuous_fst)).continuousOn hpos
      (continuousOn_const (c := (1 : ℝ))) (fun _ _ => one_pos)
      (continuousOn_const (c := (0 : Fin n → ℝ))) continuousOn_snd)
  refine ⟨_, density_pos (hpos p hq) one_pos 0 p.2, fun x hx z hz => ?_⟩
  have := hmin (show (vec x, z) ∈ closedBall v R ×ˢ closedBall 0 3 from
    ⟨hx, mem_closedBall_zero_iff.mpr hz⟩)
  simpa [point_vec] using this

/- At time `s²`, from a start in the box within `2 s` of `y`, the ball of radius `s` at `y` has
probability at least `q`, and the laws from any two such starts overlap. One `q` serves all starts
in the box and all small `s`. -/
theorem exists_step (hn : 0 < n) (hd : Regular d) (hK : Solves d K) (h : d.Nondegenerate)
    {v : Fin n → ℝ} {R R' : ℝ} (hR : 0 < R) (hR' : R < R')
    (hp : ∀ w ∈ closedBall v R', ∀ i, 0 < w i) :
    ∃ q : ℝ, 0 < q ∧ ∃ s₀ : ℝ≥0, 0 < s₀ ∧ ∀ s : ℝ≥0, 0 < s → s ≤ s₀ → ∀ y : Fin n → ℝ,
      ∀ x : State n 1, vec x ∈ closedBall v R → dist (vec x) y ≤ 2 * s →
        q ≤ (K (s ^ 2) x).real (vec ⁻¹' ball y s) ∧
          ∀ x' : State n 1, vec x' ∈ closedBall v R → dist (vec x') y ≤ 2 * s →
            tvDist (K (s ^ 2) x) (K (s ^ 2) x') ≤ 2 * (1 - q) := by
  have := hK.markov
  obtain ⟨m, hm, hlow⟩ := exists_lower hd h hR.le fun w hw =>
    hp w (closedBall_subset_closedBall hR'.le hw)
  obtain ⟨C, hC, hone⟩ := one_step hn hd hK h hR hR' hp
  have hq : 0 < 2 ^ n * m / 2 := by positivity
  obtain ⟨q, hq', hqm⟩ : ∃ q, 0 < q ∧ 2 ^ n * m = 2 * q := ⟨_, hq, by ring⟩
  have hs₀ : 0 < min 1 (q / (C + 1)) := lt_min one_pos (by positivity)
  refine ⟨q, hq', ⟨min 1 (q / (C + 1)), hs₀.le⟩, hs₀, fun s hs hle y x hx hy => ?_⟩
  have hle' : (s : ℝ) ≤ min 1 (q / (C + 1)) := hle
  have hs' : (0 : ℝ) < s := hs
  have hCs : C * s ≤ q := by
    have := (le_div_iff₀ (by positivity)).mp (hle'.trans (min_le_right _ _))
    nlinarith
  have hpos (x : State n 1) (hx : vec x ∈ closedBall v R) : (cov d x).PosDef :=
    cov_pos h (hp _ (closedBall_subset_closedBall hR'.le hx))
  -- The law after time `s²` is close to a Gaussian law.
  have hnear (x : State n 1) (hx : vec x ∈ closedBall v R) :
      tvDist ((K (s ^ 2) x).map vec) (gaussian (cov d x) s (vec x)) ≤ q := by
    have := gaussian_prob (hpos x hx) hs' (vec x)
    refine tvDist_le_of_tests fun f hf hfs hf₁ => ?_
    rw [integral_map continuous_vec.measurable.aemeasurable hf.aestronglyMeasurable,
      integral_gaussian (hpos x hx) hs']
    have e := hone (s ^ 2) (pow_le_one₀ bot_le (by
      exact_mod_cast hle'.trans (min_le_left _ _))) x hx f hf hfs hf₁
    rw [NNReal.coe_pow, Real.sqrt_sq hs'.le] at e
    exact (le_abs_self _).trans (e.trans hCs)
  have hball : ENNReal.ofReal ((s ^ n : ℝ)⁻¹ * m) • volume.restrict (ball y s) ≤
      gaussian (cov d x) s (vec x) := le_gaussian hs' _ (hlow x hx) hy
  have := gaussian_prob (hpos x hx) hs' (vec x)
  refine ⟨?_, fun x' hx' hy' => ?_⟩
  · have h₁ := abs_sub_le_totalVariationDist (μ := (K (s ^ 2) x).map vec)
      (ν := gaussian (cov d x) s (vec x)) (measurableSet_ball (x := y) (ε := s))
    have h₂ := hnear x hx
    have h₃ := ENNReal.toReal_mono (measure_ne_top _ _) (hball (ball y s))
    rw [← measureReal_def, ← measureReal_def, mass_real hs' hm.le subset_rfl, hqm] at h₃
    rw [tvDist_eq_two_mul_totalVariationDist] at h₂
    rw [map_measureReal_apply continuous_vec.measurable measurableSet_ball] at h₁
    linarith [(abs_le.mp h₁).1]
  · have := gaussian_prob (hpos x' hx') hs' (vec x')
    have h₁ := tvDist_le_of_common hball (le_gaussian hs' _ (hlow x' hx') hy')
    rw [mass_real hs' hm.le (subset_univ _), hqm] at h₁
    have h₂ := tvDist_triangle ((K (s ^ 2) x).map vec) (gaussian (cov d x) s (vec x))
      ((K (s ^ 2) x').map vec)
    have h₃ := tvDist_triangle (gaussian (cov d x) s (vec x)) (gaussian (cov d x') s (vec x'))
      ((K (s ^ 2) x').map vec)
    have h₄ := hnear x' hx'
    rw [tvDist_comm] at h₄
    have e (μ : Measure (State n 1)) : (μ.map vec).map point = μ := by
      rw [Measure.map_map continuous_point.measurable continuous_vec.measurable,
        show point ∘ vec = id from funext point_vec, Measure.map_id]
    have h₅ : tvDist (((K (s ^ 2) x).map vec).map point) (((K (s ^ 2) x').map vec).map point) ≤
        tvDist ((K (s ^ 2) x).map vec) ((K (s ^ 2) x').map vec) := by
      rw [tvDist_eq_two_mul_totalVariationDist, tvDist_eq_two_mul_totalVariationDist]
      exact mul_le_mul_of_nonneg_left
        (totalVariationDist_map_le continuous_point.measurable _ _) zero_le_two
    rw [e, e] at h₅
    linarith [hnear x hx]

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic
