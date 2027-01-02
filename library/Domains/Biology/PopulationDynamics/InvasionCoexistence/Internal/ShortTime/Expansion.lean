/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.MetricSpace.Thickening

/- First-order expansion of the semigroup in short time, uniformly over a compact set of starting
densities, for tests translated to the starting density. -/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {M : Set (Fin n → ℝ≥0)} {F : (Fin n → ℝ) → ℝ}

theorem dist_eq_norm_coords (x y : Fin n → ℝ≥0) : ‖coords x - coords y‖ = dist x y := by
  rw [← dist_eq_norm]
  rfl

theorem gap_le (x y : Fin n → ℝ≥0) : gap x y ≤ n * dist x y ^ 2 := by
  have h (i : Fin n) : ((x i : ℝ) - y i) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs, ← Real.dist_eq]
    exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x y i) 2
  simpa [gap] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i

theorem dist_sq_le_gap (x y : Fin n → ℝ≥0) : dist x y ^ 2 ≤ gap x y := by
  have h₀ : 0 ≤ gap x y := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.le_sqrt dist_nonneg h₀, dist_pi_le_iff (Real.sqrt_nonneg _)]
  refine fun i => Real.le_sqrt_of_sq_le ?_
  rw [NNReal.dist_eq, sq_abs]
  exact Finset.single_le_sum (f := fun i => ((x i : ℝ) - y i) ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)

/- Small positive times together with starting densities in `M`. -/
def short (M : Set (Fin n → ℝ≥0)) : Filter (ℝ≥0 × (Fin n → ℝ≥0)) := 𝓝[>] 0 ×ˢ 𝓟 M

theorem eventually_short {P : ℝ≥0 × (Fin n → ℝ≥0) → Prop} : (∀ᶠ p in short M, P p) ↔
    ∃ h₀ : ℝ≥0, 0 < h₀ ∧ ∀ h : ℝ≥0, 0 < h → h < h₀ → ∀ x ∈ M, P (h, x) := by
  rw [short, eventually_prod_principal_iff, (nhdsGT_basis (0 : ℝ≥0)).eventually_iff]
  exact exists_congr fun h₀ => and_congr_right fun _ =>
    ⟨fun H h h₁ h₂ => H ⟨h₁, h₂⟩, fun H h h₁ => H h h₁.1 h₁.2⟩

/- A test translated to the start `x`, with a weight for each mode. -/
def moved (c : Fin m → ℝ) (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ≥0) : Fin m → (Fin n → ℝ) → ℝ :=
  fun l y => c l * F (y - coords x)

/- The weight that keeps only one mode. -/
def only (k l : Fin m) : ℝ := if l = k then 1 else 0

private theorem only_mem (k l : Fin m) : 0 ≤ only k l ∧ only k l ≤ 1 := by
  unfold only
  split_ifs <;> simp

private theorem partial_contDiff (hF : ContDiff ℝ 2 F) (v : Fin n → ℝ) :
    ContDiff ℝ 1 fun y => fderiv ℝ F y v :=
  (hF.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

private theorem moved_contDiff (hF : ContDiff ℝ 2 F) (c : Fin m → ℝ) (x : Fin n → ℝ≥0) (l : Fin m) :
    ContDiff ℝ 2 (moved c F x l) :=
  contDiff_const.mul (hF.comp (contDiff_id.sub contDiff_const))

private theorem moved_compact (hs : HasCompactSupport F) (c : Fin m → ℝ) (x : Fin n → ℝ≥0)
    (l : Fin m) : HasCompactSupport (moved c F x l) :=
  (hs.comp_homeomorph (Homeomorph.subRight (coords x))).mul_left

private theorem fderiv_moved (hF : Differentiable ℝ F) (c : ℝ) (a y v : Fin n → ℝ) :
    fderiv ℝ (fun y => c * F (y - a)) y v = c * fderiv ℝ F (y - a) v := by
  rw [fderiv_const_mul (by fun_prop), smul_apply, smul_eq_mul, fderiv_comp_sub]

theorem generator_moved (hF : ContDiff ℝ 2 F) (c : Fin m → ℝ) (x : Fin n → ℝ≥0) (z : State n m) :
    d.generator (moved c F x) z =
      c z.2 * ((∑ i, (z.1 i : ℝ) * d.f i z *
          fderiv ℝ F (coords z.1 - coords x) (Pi.single i 1)) +
        (∑ i, ∑ j, (z.1 i : ℝ) * (z.1 j : ℝ) * d.g i z * d.g j z * (d.Γ.transpose * d.Γ) i j *
          fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1)) (coords z.1 - coords x)
            (Pi.single j 1)) / 2) +
        (∑ l, d.q z.1 z.2 l * c l) * F (coords z.1 - coords x) := by
  have h₁ (y v : Fin n → ℝ) : fderiv ℝ (moved c F x z.2) y v =
      c z.2 * fderiv ℝ F (y - coords x) v :=
    fderiv_moved (hF.differentiable two_ne_zero) _ _ _ _
  have h₂ (y v w : Fin n → ℝ) :
      fderiv ℝ (fun y => c z.2 * fderiv ℝ F (y - coords x) v) y w =
        c z.2 * fderiv ℝ (fun y => fderiv ℝ F y v) (y - coords x) w :=
    fderiv_moved ((partial_contDiff hF v).differentiable one_ne_zero) _ _ _ _
  simp only [generator_eq, h₁, h₂, moved, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
    mul_div_assoc]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_generator_moved (hd : Regular d) (hF : ContDiff ℝ 2 F) (c : Fin m → ℝ)
    (l : Fin m) : Continuous fun p : (Fin n → ℝ≥0) × (Fin n → ℝ≥0) =>
      d.generator (moved c F p.1) (p.2, l) := by
  simp only [generator_moved hF]
  have h := continuous_coords (n := n)
  have h₁ (v : Fin n → ℝ) := (partial_contDiff hF v).continuous
  have h₂ (v w : Fin n → ℝ) : Continuous fun y => fderiv ℝ (fun y => fderiv ℝ F y v) y w :=
    ((partial_contDiff hF v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₀ := hF.continuous
  have f (i : Fin n) := (hd.drift i l).continuous
  have g (i : Fin n) := (hd.noise i l).continuous
  have q (k : Fin m) := hd.rate_continuous l k
  have s : Continuous fun p : (Fin n → ℝ≥0) × (Fin n → ℝ≥0) => coords p.2 - coords p.1 :=
    (h.comp continuous_snd).sub (h.comp continuous_fst)
  have f' (i : Fin n) := (f i).comp (continuous_snd (X := Fin n → ℝ≥0))
  have g' (i : Fin n) := (g i).comp (continuous_snd (X := Fin n → ℝ≥0))
  have q' (i : Fin m) := (q i).comp (continuous_snd (X := Fin n → ℝ≥0))
  have h₀' := h₀.comp s
  have h₁' (v : Fin n → ℝ) := (h₁ v).comp s
  have h₂' (v w : Fin n → ℝ) := (h₂ v w).comp s
  simp only [Function.comp_def] at f' g' q' h₀' h₁' h₂'
  fun_prop

private theorem moved_eventually_zero (c : Fin m → ℝ) {x y : Fin n → ℝ≥0}
    (h : coords y - coords x ∉ tsupport F) (l : Fin m) :
    moved c F x l =ᶠ[𝓝 (coords y)] fun _ => 0 := by
  have h₃ : Tendsto (fun y => y - coords x) (𝓝 (coords y)) (𝓝 (coords y - coords x)) :=
    (continuous_id.sub continuous_const).tendsto _
  filter_upwards [h₃.eventually ((isClosed_tsupport F).isOpen_compl.mem_nhds h)] with y hy
  simp [moved, image_eq_zero_of_notMem_tsupport hy]

theorem moved_admissible (hF : ContDiff ℝ 2 F) (hs : HasCompactSupport F) (c : Fin m → ℝ)
    (x : Fin n → ℝ≥0) : Admissible (moved c F x) :=
  admissible_of_compact fun l => ⟨moved_contDiff hF c x l, moved_compact hs c x l⟩

theorem exists_generator_bound (hd : Regular d) (hM : IsCompact M) (hF : ContDiff ℝ 2 F)
    (hs : HasCompactSupport F) (c : Fin m → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ M, ∀ z, |d.generator (moved c F x) z| ≤ B := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  have hc : Continuous fun q : ((Fin n → ℝ≥0) × (Fin n → ℝ≥0)) × Fin m =>
      d.generator (moved c F q.1.1) (q.1.2, q.2) :=
    continuous_prod_of_discrete_right.mpr fun l => continuous_generator_moved hd hF c l
  obtain ⟨B, hB⟩ := ((hM.prod (hM.cthickening (r := R))).prod
    (isCompact_univ (X := Fin m))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x hx z => ?_⟩
  by_cases h : z.1 ∈ Metric.cthickening R M
  · exact (hB ((x, z.1), z.2) ⟨⟨hx, h⟩, mem_univ _⟩).trans (le_max_left _ _)
  · have h₁ : coords z.1 - coords x ∉ tsupport F := fun h₂ => h <| by
      have := hR h₂
      rw [mem_closedBall_zero_iff, dist_eq_norm_coords] at this
      exact Metric.mem_cthickening_of_dist_le _ x _ _ hx this
    rw [generator_congr (moved_eventually_zero c h₁), generator_const hd, abs_zero]
    exact le_max_right _ _

private theorem integrable_moved (hF : ContDiff ℝ 2 F) (hs : HasCompactSupport F) (c : Fin m → ℝ)
    (x : Fin n → ℝ≥0) (μ : Measure (State n m)) [IsFiniteMeasure μ] :
    Integrable (fun y => c y.2 * F (coords y.1 - coords x)) μ := by
  have ha := moved_admissible hF hs c x
  obtain ⟨B, hB⟩ := ha.bounded
  exact .of_bound ha.continuous.aestronglyMeasurable B (ae_of_all _ hB)

theorem dynkin_moved (hK : Solves d K) (hF : ContDiff ℝ 2 F) (hs : HasCompactSupport F)
    (c : Fin m → ℝ) (x : Fin n → ℝ≥0) (t : ℝ≥0) (z : State n m) :
    (∫ y, c y.2 * F (coords y.1 - coords x) ∂K t z) = c z.2 * F (coords z.1 - coords x) +
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ y, d.generator (moved c F x) y ∂K s.toNNReal z :=
  hK.dynkin (moved c F x) (fun l => ⟨moved_contDiff hF c x l, moved_compact hs c x l⟩) t z

/- The states in mode `k` with density close to `x`. -/
def near (k : Fin m) (δ : ℝ) (x : Fin n → ℝ≥0) : Set (State n m) := {z | z.2 = k ∧ dist z.1 x < δ}

theorem measurableSet_near (k : Fin m) (δ : ℝ) (x : Fin n → ℝ≥0) : MeasurableSet (near k δ x) :=
  (measurable_snd (measurableSet_singleton k)).inter
    (measurableSet_lt (measurable_fst.dist measurable_const) measurable_const)

/- The laws at small times are concentrated near the start and in its mode. -/
theorem tendsto_near (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) (k : Fin m) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (K p.1 (p.2, k)).real (near k δ p.2)ᶜ) (short M) (𝓝 0) := by
  let F : ContDiffBump (0 : Fin n → ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  obtain ⟨B, hB₀, hB⟩ := exists_generator_bound hd hM F.contDiff F.hasCompactSupport (only k)
  have h₃ : ∀ᶠ p in short M, (K p.1 (p.2, k)).real (near k δ p.2)ᶜ ≤ B * p.1 := by
    refine eventually_short.mpr ⟨1, one_pos, fun h _ _ x hx => ?_⟩
    have := hK.markov h
    have h₄ := dynkin_moved hK F.contDiff F.hasCompactSupport (only k) x h (x, k)
    have h₅ : |∫ s in (0 : ℝ)..(h : ℝ), ∫ y, d.generator (moved (only k) F x) y
        ∂K s.toNNReal (x, k)| ≤ B * h := by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (h : ℝ))
        (C := B) (f := fun s => ∫ y, d.generator (moved (only k) F x) y ∂K s.toNNReal (x, k))
          fun s _ => by
            have := hK.markov s.toNNReal
            simpa using norm_integral_le_of_norm_le_const (μ := K s.toNNReal (x, k))
              (f := d.generator (moved (only k) F x)) (C := B) (ae_of_all _ (hB x hx))
    have h₆ : (∫ y, only k y.2 * F (coords y.1 - coords x) ∂K h (x, k)) ≤
        (K h (x, k)).real (near k δ x) := by
      refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (integral_le_measure
        (fun y _ => (mul_le_of_le_one_right (only_mem k _).1 F.le_one).trans (only_mem k _).2)
          fun y hy => ?_)
      by_cases hk : y.2 = k
      · have : δ ≤ dist y.1 x := not_lt.mp fun h => hy ⟨hk, h⟩
        rw [F.zero_of_le_dist (by rwa [dist_zero_right, dist_eq_norm_coords]), mul_zero]
      · simp [only, hk]
    have h₇ : only k k * F (coords x - coords x) = 1 := by
      rw [sub_self, F.eventuallyEq_one.eq_of_nhds]
      simp [only]
    rw [probReal_compl_eq_one_sub (measurableSet_near k δ x)]
    have := (abs_le.mp h₅).1
    linarith
  have h₄ : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) => B * (p.1 : ℝ)) (short M) (𝓝 0) := by
    have : Tendsto (fun h : ℝ≥0 => B * (h : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul NNReal.continuous_coe).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    exact this.comp tendsto_fst
  exact squeeze_zero' (.of_forall fun _ => measureReal_nonneg) h₃ h₄

/- Two integrals differ by the size of the difference on a set and by the mass left outside. -/
theorem abs_integral_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {S : Set α}
    (hS : MeasurableSet S) {e B : ℝ} (he : 0 ≤ e) (h₁ : ∀ z ∈ S, |f z - g z| ≤ e)
    (h₂ : ∀ z, |f z - g z| ≤ B) : |(∫ z, f z ∂μ) - ∫ z, g z ∂μ| ≤ e + B * μ.real Sᶜ := by
  rw [← integral_sub hf hg]
  have h₃ : Integrable (Sᶜ.indicator fun _ => B) μ := (integrable_const B).indicator hS.compl
  calc |∫ z, f z - g z ∂μ| ≤ ∫ z, |f z - g z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, e + Sᶜ.indicator (fun _ => B) z ∂μ := by
        refine integral_mono (hf.sub hg).abs ((integrable_const e).add h₃) fun z => ?_
        by_cases hz : z ∈ S
        · simpa [hz] using h₁ z hz
        · simpa [hz] using (h₂ z).trans (le_add_of_nonneg_left he)
    _ = e + B * μ.real Sᶜ := by
        rw [integral_add (integrable_const e) h₃, integral_indicator_const _ hS.compl]
        simp [mul_comm]

theorem continuous_of_modes {g : (Fin n → ℝ≥0) → State n m → ℝ}
    (hg : ∀ l, Continuous fun p : (Fin n → ℝ≥0) × (Fin n → ℝ≥0) => g p.1 (p.2, l))
    (x : Fin n → ℝ≥0) : Continuous (g x) :=
  continuous_prod_of_discrete_right.mpr fun l =>
    (hg l).comp (continuous_const.prodMk continuous_id)

/- Expectations of a bounded continuous function tend to its value at the start, uniformly over
starts in a compact set, also when the function depends continuously on the start. -/
theorem tendsto_average (hd : Regular d) (hK : Solves d K) (hM : IsCompact M)
    {g : (Fin n → ℝ≥0) → State n m → ℝ}
    (hg : ∀ l, Continuous fun p : (Fin n → ℝ≥0) × (Fin n → ℝ≥0) => g p.1 (p.2, l)) {B : ℝ}
    (hB : ∀ x ∈ M, ∀ z, |g x z| ≤ B) (k : Fin m) :
    Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) => (∫ z, g p.2 z ∂K p.1 (p.2, k)) - g p.2 (p.2, k))
      (short M) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hT : IsOpen {p : (Fin n → ℝ≥0) × (Fin n → ℝ≥0) |
      |g p.1 (p.2, k) - g p.1 (p.1, k)| < ε / 2} :=
    isOpen_lt ((hg k).sub ((hg k).comp (continuous_fst.prodMk continuous_fst))).abs
      continuous_const
  obtain ⟨δ, hδ, hs⟩ := (hM.image (f := fun x => (x, x))
    (continuous_id.prodMk continuous_id)).exists_thickening_subset_open hT (by
      rintro _ ⟨x, _, rfl⟩
      simpa using hε)
  have h₁ (x) (hx : x ∈ M) (y) (hy : dist y x < δ) : |g x (y, k) - g x (x, k)| < ε / 2 :=
    hs (a := (x, y)) (Metric.mem_thickening_iff.mpr ⟨(x, x), ⟨x, hx, rfl⟩, by
      simpa [Prod.dist_eq, hδ] using hy⟩)
  have h₂ := ((tendsto_near hd hK hM k hδ).const_mul (2 * B)).eventually_lt_const
    (u := ε / 2) (by simpa using hε)
  obtain ⟨h₀, h₀p, h₃⟩ := eventually_short.mp h₂
  refine eventually_short.mpr ⟨h₀, h₀p, fun h hp hh x hx => ?_⟩
  have := hK.markov h
  have hi : Integrable (g x) (K h (x, k)) :=
    .of_bound (continuous_of_modes hg x).aestronglyMeasurable B (ae_of_all _ (hB x hx))
  have h₄ := abs_integral_sub_le hi (integrable_const (g x (x, k)))
    (measurableSet_near k δ x) (half_pos hε).le (B := 2 * B)
    (fun z hz => by
      obtain ⟨y, l⟩ := z
      obtain ⟨rfl, hy⟩ : l = k ∧ dist y x < δ := hz
      exact (h₁ x hx y hy).le)
    (fun z => by
      have := abs_sub (g x z) (g x (x, k))
      linarith [hB x hx z, hB x hx (x, k)])
  have h₅ := h₃ h hp hh x hx
  rw [Real.dist_eq, sub_zero]
  simp only [integral_const, probReal_univ, one_smul] at h₄
  linarith

/- First-order expansion for a test translated to the start, uniform over the starts. -/
theorem tendsto_expansion (hd : Regular d) (hK : Solves d K) (hM : IsCompact M)
    (hF : ContDiff ℝ 2 F) (hs : HasCompactSupport F) (c : Fin m → ℝ) (k : Fin m) :
    Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      ((∫ z, c z.2 * F (coords z.1 - coords p.2) ∂K p.1 (p.2, k)) - c k * F 0) / p.1 -
        d.generator (moved c F p.2) (p.2, k)) (short M) (𝓝 0) := by
  obtain ⟨B, -, hB⟩ := exists_generator_bound hd hM hF hs c
  have h₁ := tendsto_average hd hK hM (g := fun x => d.generator (moved c F x))
    (continuous_generator_moved hd hF c) hB k
  rw [Metric.tendsto_nhds] at h₁ ⊢
  intro ε hε
  obtain ⟨h₀, h₀p, h₂⟩ := eventually_short.mp (h₁ (ε / 2) (half_pos hε))
  refine eventually_short.mpr ⟨h₀, h₀p, fun h hp hh x hx => ?_⟩
  have hp' : (0 : ℝ) < h := hp
  have ha := moved_admissible (m := m) hF hs c x
  have hi : IntervalIntegrable (fun s : ℝ => ∫ y, d.generator (moved c F x) y
      ∂K s.toNNReal (x, k)) volume 0 h :=
    ((continuous_integral_time hd hK (generator_continuous hd ha) (generator_compact hd ha)
      (x, k)).comp continuous_real_toNNReal).intervalIntegrable _ _
  have h₃ := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (h : ℝ))
    (C := ε / 2) (f := fun s : ℝ => (∫ y, d.generator (moved c F x) y ∂K s.toNNReal (x, k)) -
      d.generator (moved c F x) (x, k)) fun s hs => by
        rw [uIoc_of_le hp'.le] at hs
        have h₄ := h₂ s.toNNReal (Real.toNNReal_pos.mpr hs.1)
          (((Real.toNNReal_le_iff_le_coe).mpr hs.2).trans_lt hh) x hx
        rw [Real.dist_eq, sub_zero] at h₄
        exact h₄.le
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, abs_of_pos hp', smul_eq_mul, Real.norm_eq_abs] at h₃
  dsimp only
  rw [dynkin_moved hK hF hs c x h (x, k), Real.dist_eq, sub_zero]
  simp only [sub_self, add_sub_cancel_left]
  rw [div_sub' hp'.ne', abs_div, abs_of_pos hp', div_lt_iff₀ hp']
  nlinarith

private theorem generator_moved_of_const (hF : ContDiff ℝ 2 F) {a : ℝ} (h : F =ᶠ[𝓝 0] fun _ => a)
    (c : Fin m → ℝ) (x : Fin n → ℝ≥0) (k : Fin m) :
    d.generator (moved c F x) (x, k) = a * ∑ l, d.q x k l * c l := by
  have h₂ (v : Fin n → ℝ) : (fun y => fderiv ℝ F y v) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp [hy]
  simp [generator_moved hF, h.fderiv_eq (𝕜 := ℝ), (h₂ _).fderiv_eq (𝕜 := ℝ), h.eq_of_nhds, mul_comm]

/- The probability that the densities at time `h` are at distance at least `δ` from the start is of
smaller order than `h`, uniformly over starts in a compact set. -/
theorem tendsto_far (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) (k : Fin m) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (K p.1 (p.2, k)).real {z | δ ≤ dist z.1 p.2} / p.1) (short M) (𝓝 0) := by
  let F : ContDiffBump (0 : Fin n → ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have h₃ := (tendsto_expansion hd hK hM F.contDiff F.hasCompactSupport (fun _ => 1) k).neg
  have hg (x : Fin n → ℝ≥0) : d.generator (moved (fun _ : Fin m => 1) F x) (x, k) = 0 := by
    rw [generator_moved_of_const (a := 1) F.contDiff F.eventuallyEq_one]
    simp [hd.rows]
  simp only [hg, sub_zero, neg_zero, F.eventuallyEq_one.eq_of_nhds, Pi.one_apply, mul_one] at h₃
  refine squeeze_zero' (.of_forall fun _ => by positivity) (.of_forall fun p => ?_) h₃
  obtain ⟨h, x⟩ := p
  have := hK.markov h
  dsimp only
  rw [← neg_div]
  gcongr
  have hS : MeasurableSet {z : State n m | dist z.1 x < δ} :=
    measurableSet_lt (measurable_fst.dist measurable_const) measurable_const
  have he : {z : State n m | δ ≤ dist z.1 x} = {z : State n m | dist z.1 x < δ}ᶜ := by
    ext z
    simp
  have : (∫ z : State n m, 1 * F (coords z.1 - coords x) ∂K h (x, k)) ≤
      (K h (x, k)).real {z | dist z.1 x < δ} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (integral_le_measure
      (fun y _ => by simpa using F.le_one) fun y hy => by
        rw [F.zero_of_le_dist (by rwa [dist_zero_right, dist_eq_norm_coords, ← not_lt]), mul_zero])
  rw [he, probReal_compl_eq_one_sub hS]
  linarith

/- The probability of another mode, divided by the time, tends to the switching rate. -/
theorem tendsto_rate (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) {k l : Fin m}
    (hkl : k ≠ l) : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (K p.1 (p.2, k)).real {z | z.2 = l} / p.1 - d.q p.2 k l) (short M) (𝓝 0) := by
  let F : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h₃ := tendsto_expansion hd hK hM F.contDiff F.hasCompactSupport (only l) k
  have hg (x : Fin n → ℝ≥0) : d.generator (moved (only l) F x) (x, k) = d.q x k l := by
    rw [generator_moved_of_const (a := 1) F.contDiff F.eventuallyEq_one]
    simp [only]
  have hc : only l k = 0 := by simp [only, hkl]
  simp only [hg, hc, zero_mul, sub_zero] at h₃
  have h₄ := tendsto_far hd hK hM k one_pos
  rw [tendsto_zero_iff_abs_tendsto_zero] at h₃ ⊢
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ (by simpa using h₃.add h₄)
  refine eventually_short.mpr ⟨1, one_pos, fun h hp _ x _ => ?_⟩
  have hp' : (0 : ℝ) < h := hp
  have := hK.markov h
  have hS : MeasurableSet {z : State n m | dist z.1 x < 1} :=
    measurableSet_lt (measurable_fst.dist measurable_const) measurable_const
  have hl : MeasurableSet {z : State n m | z.2 = l} := measurable_snd (measurableSet_singleton l)
  have h₅ (z : State n m) : {z : State n m | z.2 = l}.indicator (fun _ => (1 : ℝ)) z =
      only l z.2 := by
    by_cases hz : z.2 = l <;> simp [only, hz]
  have h₇ := abs_integral_sub_le ((integrable_const (1 : ℝ)).indicator hl)
    (integrable_moved F.contDiff F.hasCompactSupport (only l) x (K h (x, k))) hS le_rfl (B := 1)
    (fun z hz => by
      rw [h₅, F.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, dist_eq_norm_coords]
        exact (hz : _ < _).le)]
      simp)
    (fun z => by
      have h₆ := only_mem l z.2
      have := mul_nonneg h₆.1 (F.nonneg (x := coords z.1 - coords x))
      have := mul_le_of_le_one_right h₆.1 (F.le_one (x := coords z.1 - coords x))
      rw [h₅, abs_le]
      constructor <;> linarith [h₆.2])
  have he : {z : State n m | dist z.1 x < 1}ᶜ = {z : State n m | 1 ≤ dist z.1 x} := by
    ext z
    simp
  rw [integral_indicator_const _ hl, he, smul_eq_mul, mul_one, zero_add, one_mul] at h₇
  calc |(K h (x, k)).real {z | z.2 = l} / h - d.q x k l|
      = |((∫ z, only l z.2 * F (coords z.1 - coords x) ∂K h (x, k)) / h - d.q x k l) +
          ((K h (x, k)).real {z | z.2 = l} -
            ∫ z, only l z.2 * F (coords z.1 - coords x) ∂K h (x, k)) / h| := by
        congr 1
        ring
    _ ≤ _ := (abs_add_le _ _).trans <| by
        rw [abs_div _ (h : ℝ), abs_of_pos hp']
        gcongr

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime
