/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Elliptic.Product
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Elliptic.Field
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Elliptic.Time
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Gaussian comparison with a spatial cutoff

The cutoff and its derivatives vanish off a fixed compact subset of the open
orthant. Inside that set the generator error costs at most a constant divided
by the remaining standard deviation, after integration in the destination.
-/

@[expose] public noncomputable section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic

open MeasureTheory ProbabilityTheory Filter Set Topology Metric Real
open scoped NNReal ENNReal Matrix.Norms.Operator
open MathlibExt.Probability.Diffusion Frozen

variable {n : ℕ} {d : EcologicalCoefficients n 1} {K : ℝ≥0 → Kernel (State n 1) (State n 1)}
  {χ : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}

local notation "V" => Fin n → ℝ
local notation "X" => State n 1
local notation "M" => Matrix (Fin n) (Fin n) ℝ

structure Localization (d : EcologicalCoefficients n 1) (χ : (V) → ℝ) (a : (V) → M) where
  smooth : ContDiff ℝ 2 χ
  support : HasCompactSupport χ
  unit : ∀ v, χ v ∈ Icc (0 : ℝ) 1
  matrices : Set (M)
  compact : IsCompact matrices
  pd : ∀ A ∈ matrices, A.PosDef
  mem : ∀ v, a v ∈ matrices
  L : ℝ
  nonneg : 0 ≤ L
  lip : ∀ w y, ‖a w - a y‖ ≤ L * ‖w - y‖
  agree : ∀ z : X, vec z ∈ tsupport χ → a (vec z) = cov d z
  drift : ∀ z : X, vec z ∈ tsupport χ → ‖tilted d χ z‖ ≤ L
  gen : ∀ z : X, |d.generator (fun _ => χ) z| ≤ L

theorem localize (hd : Regular d) (h : d.Nondegenerate) {v : V} {R R' : ℝ} (hR : 0 < R)
    (hR' : R < R') (hp : ∀ w ∈ closedBall v R', ∀ i, 0 < w i) :
    ∃ (χ : (V) → ℝ) (a : (V) → M), Nonempty (Localization d χ a) ∧
      ∀ w ∈ closedBall v R, χ w = 1 := by
  obtain ⟨a, S, L, hk, hS, ha, hl, hlip, he⟩ := extend hd h (hR.trans hR').le hp
  let χ : ContDiffBump v := ⟨R, R', hR, hR'⟩
  have hs : ContDiff ℝ 2 (χ : (V) → ℝ) := χ.contDiff (n := 2)
  obtain ⟨C, hc⟩ := generator_bounded hd
    (admissible_of_compact (φ := fun _ => (χ : (V) → ℝ)) fun _ => ⟨hs, χ.hasCompactSupport⟩)
  obtain ⟨B, hb⟩ := (isCompact_states χ.hasCompactSupport).exists_bound_of_continuousOn
    (continuous_tilted hd hs).continuousOn
  refine ⟨χ, a, ⟨⟨hs, χ.hasCompactSupport, fun w => ⟨χ.nonneg, χ.le_one⟩, S, hk, hS, ha,
    max L (max B C), le_max_of_le_left hl, ?_, ?_, ?_, ?_⟩⟩, fun _ hw => χ.one_of_mem_closedBall hw⟩
  · exact fun w y => (hlip w y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro z hz
    rw [χ.tsupport_eq] at hz
    exact he z hz
  · exact fun z hz => (hb z hz).trans (le_max_of_le_right (le_max_left _ _))
  · exact fun z => (hc z).trans (le_max_of_le_right (le_max_right _ _))

namespace Localization

variable (l : Localization d χ a)

include l in
theorem cont : Continuous a := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨l.L, l.nonneg⟩) ?_).continuous
  intro w y
  rw [dist_eq_norm, dist_eq_norm]
  exact l.lip w y

include l in
theorem pos (v : V) : (a v).PosDef := l.pd _ (l.mem v)

include l in
private theorem cont_gen (hd : Regular d) : Continuous (d.generator (fun _ => χ)) :=
  generator_continuous hd (admissible_of_compact fun _ => ⟨l.smooth, l.support⟩)

variable [Nonempty (Fin n)]

omit [Nonempty (Fin n)] in
private theorem against_bounded {f g : (V) → ℝ} (hf : Continuous f) (hb : ∀ y, |f y| ≤ 1)
    (hi : Integrable g) : Integrable (fun y => f y * g y) ∧
      |∫ y, f y * g y| ≤ ∫ y, |g y| := by
  refine ⟨hi.bdd_mul hf.aestronglyMeasurable (c := 1) (.of_forall hb), ?_⟩
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi.abs
  exact .of_forall fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb y)

include l in
private theorem error_bound (hd : Regular d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 0 < s → s ≤ 2 →
    ∀ z : X, ∀ f : (V) → ℝ, Continuous f → HasCompactSupport f → (∀ y, |f y| ≤ 1) →
      |∫ y, f y * error d χ a s z y| ≤ D / s := by
  obtain ⟨D, hd', he⟩ := frozen_bounds l.compact l.pd l.mem l.nonneg l.lip
  obtain ⟨C, hc, hC⟩ := average_error l.compact l.pd l.mem l.nonneg l.lip
  have hL := l.nonneg
  refine ⟨2 * (l.L * (1 + C * 2)) + 2 * D, by positivity, ?_⟩
  intro s hs hs' z f hf hk hb
  by_cases hz : vec z ∈ tsupport χ
  swap
  · simp only [zero_outside hd l.smooth a s z hz, mul_zero, integral_zero, abs_zero]
    positivity
  let x := vec z
  let P := fun y => density (a y) s x y
  let r := fun b y => Frozen.residual (a y) (cov d z) b s x y
  let G := d.generator (fun _ => χ) z
  have bound (b : V) (h : ‖b‖ ≤ l.L) : Integrable (fun y => f y * r b y) ∧
      |∫ y, f y * r b y| ≤ D / s := by
    have e := he s hs x b h
    rw [show a x = cov d z from l.agree z hz] at e
    have h' := against_bounded hf hb e.1
    exact ⟨h'.1, h'.2.trans e.2.1⟩
  have cp : Continuous P := continuousOn_univ.mp
    (continuous_density l.cont.continuousOn (fun y _ => l.pos y) continuousOn_const
      (fun _ _ => hs) continuousOn_const continuousOn_id)
  have hi : Integrable (fun y => f y * P y) :=
    (hf.mul cp).integrable_of_hasCompactSupport (hk.mul_right (f' := P))
  have h₁ : |G * ∫ y, f y * P y| ≤ 2 * (l.L * (1 + C * 2)) / s := by
    rw [abs_mul]
    have b : |∫ y, f y * P y| ≤ 1 + C * 2 := (hC s hs x f hf hb).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs' hc))
    refine (mul_le_mul (l.gen z) b (abs_nonneg _) hL).trans ?_
    rw [le_div_iff₀ hs, mul_comm _ s]
    exact mul_le_mul_of_nonneg_right hs' (by positivity)
  obtain ⟨i₁, e₁⟩ := bound _ (l.drift z hz)
  obtain ⟨i₂, e₂⟩ := bound 0 (by simpa using hL)
  have h₂ : |(1 - χ x) * ∫ y, f y * r 0 y| ≤ D / s := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (l.unit x).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (l.unit x).1)).trans e₂
  have e (y) : f y * error d χ a s z y =
      G * (f y * P y) + f y * r (tilted d χ z) y - (1 - χ x) * (f y * r 0 y) := by
    unfold error G P r x
    ring
  simp only [e]
  have isum : Integrable (fun y => G * (f y * P y) + f y * r (tilted d χ z) y) :=
    (hi.const_mul G).add i₁
  rw [integral_sub isum (i₂.const_mul _), integral_add (hi.const_mul G) i₁,
    integral_const_mul, integral_const_mul]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ e₁)) h₂).trans_eq
    (by ring))

/- Apply the time-dependent identity at positive remaining variance, uniformly
   over payoffs of absolute value at most one. -/
include l in
theorem compare (hd : Regular d) (hK : Solves d K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : X), χ (vec x) = 1 → ∀ (T : ℝ≥0) (u : ℝ), (T : ℝ) < u → u ≤ 2 →
      ∀ f : (V) → ℝ, Continuous f → HasCompactSupport f → (∀ y, |f y| ≤ 1) →
        Frozen.average a f (√u) (vec x) - 2 * D * √u ≤
          ∫ z, χ (vec z) * Frozen.average a f (√(u - T)) (vec z) ∂K T x := by
  obtain ⟨D, hD, h⟩ := l.error_bound hd
  refine ⟨D, hD, ?_⟩
  intro x hx T u hu hu' f hf hk hb
  let s (t : ℝ) := √(u - t)
  let φ (y : V) (t : ℝ) (w : V) := χ w * density (a y) (s t) w y
  let ψ (y : V) (t : ℝ) (z : X) := χ (vec z) * Frozen.residual (a y) 0 0 (s t) (vec z) y
  let r (t : ℝ) (z : X) (y : V) := error d χ a (s t) z y
  let I := Icc (0 : ℝ) (T : ℝ)
  let S := I ×ˢ (univ : Set ((X) × (V)))
  have sp (t) (ht : t ∈ I) : 0 < s t := sqrt_pos.mpr (sub_pos.mpr (ht.2.trans_lt hu))
  have cs : ContinuousOn (fun p : ℝ × (X) × (V) => s p.1) S := by unfold s; fun_prop
  have cp (p : ℝ × (X) × (V)) (hp : p ∈ S) : 0 < s p.1 := sp p.1 hp.1
  have cz : ContinuousOn (fun p : ℝ × (X) × (V) => vec p.2.1) S :=
    (continuous_vec.comp continuous_snd.fst).continuousOn
  have ca : ContinuousOn (fun p : ℝ × (X) × (V) => a p.2.2) S :=
    (l.cont.comp continuous_snd.snd).continuousOn
  have cd := continuous_density ca (fun _ _ => l.pos _) cs cp cz continuousOn_snd.snd
  have cχ := l.smooth.continuous.comp_continuousOn cz
  have cB : ContinuousOn (fun p : ℝ × (X) × (V) => cov d p.2.1) S :=
    ((continuous_cov hd).comp continuous_snd.fst).continuousOn
  have cr : ContinuousOn (fun p : ℝ × (X) × (V) => r p.1 p.2.1 p.2.2) S := by
    have c₀ : ContinuousOn (fun p : ℝ × (X) × (V) => tilted d χ p.2.1) S :=
      ((continuous_tilted hd l.smooth).comp continuous_snd.fst).continuousOn
    have cg : ContinuousOn (fun p : ℝ × (X) × (V) => d.generator (fun _ => χ) p.2.1) S :=
      ((l.cont_gen hd).comp continuous_snd.fst).continuousOn
    exact ((cg.mul cd).add (continuous_residual ca (fun _ _ => l.pos _) cs cp cz
      continuousOn_snd.snd cB c₀)).sub ((continuousOn_const.sub cχ).mul
        (continuous_residual ca (fun _ _ => l.pos _) cs cp cz continuousOn_snd.snd cB
          continuousOn_const))
  have cψ (y) : ContinuousOn (Function.uncurry (ψ y)) (I ×ˢ univ) := by
    have cv : ContinuousOn (fun p : ℝ × X => vec p.2) (I ×ˢ univ) :=
      (continuous_vec.comp continuous_snd).continuousOn
    have ct : ContinuousOn (fun p : ℝ × X => s p.1) (I ×ˢ univ) := by unfold s; fun_prop
    exact (l.smooth.continuous.comp_continuousOn cv).mul (continuous_residual continuousOn_const
      (fun _ _ => l.pos y) ct (fun p hp => sp p.1 hp.1) cv continuousOn_const
        continuousOn_const continuousOn_const)
  have hz (t) (_ : t ∈ I) (z : X) (hn : z ∉ vec ⁻¹' tsupport χ) (y : V) :
      φ y t (coords z.1) = 0 ∧ ψ y t z = 0 ∧ r t z y = 0 := by
    have e : χ (vec z) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hn).eq_of_nhds
    refine ⟨?_, ?_, zero_outside hd l.smooth a _ z hn y⟩
    · change χ (vec z) * _ = 0
      rw [e, zero_mul]
    · simp [ψ, e]
  have bound (t) (ht : t ∈ Ioo (0 : ℝ) T) (z : X) :
      -(D / √(u - t)) ≤ ∫ y, f y * r t z y := by
    have he : s t ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [ht.1]⟩
    exact (abs_le.mp (h _ (sp t (Ioo_subset_Icc_self ht)) he z f hf hk hb)).1
  have he := average_lower hd hK x hu hD (isCompact_states l.support) (φ := φ) (ψ := ψ) (r := r)
    (fun y t _ => ⟨l.smooth.mul (Frozen.smooth _ _ _), l.support.mul_right⟩)
    (fun y t ht z => (time_deriv (l.pos y) (vec z) y (ht.2.trans_lt hu)).const_mul _)
    (cχ.mul cd) cψ cr (fun y t _ z => combine hd l.smooth a (s t) z y) hz hf hk bound
  have e (t) (z : X) : (∫ y, f y * φ y t (coords z.1)) =
      χ (vec z) * Frozen.average a f (s t) (vec z) := by
    unfold Frozen.average
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => mul_left_comm _ _ _)
  simp only [e, hx, one_mul, s, sub_zero] at he
  exact he

end Localization

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic
