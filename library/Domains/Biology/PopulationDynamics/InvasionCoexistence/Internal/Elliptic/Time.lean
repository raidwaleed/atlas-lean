/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic

open MeasureTheory ProbabilityTheory Filter Set Topology Metric Real
open scoped NNReal ENNReal

variable {n : ℕ} {d : EcologicalCoefficients n 1} {K : ℝ≥0 → Kernel (State n 1) (State n 1)}

local notation "V" => Fin n → ℝ
local notation "X" => State n 1

/- Uniform continuity on the common support controls the slopes even though the
   law at which they are evaluated varies with the time. -/
private theorem slope_limit {T t : ℝ} (ht : t ∈ Ioo 0 T) {F G : ℝ → X → ℝ}
    {B : Set (X)} (hk : IsCompact B) (cG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (h : ∀ s ∈ Icc 0 T, ∀ z, HasDerivAt (fun r => F r z) (G s z) s)
    (hz : ∀ s ∈ Icc 0 T, ∀ z, z ∉ B → G s z = 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[≠] t, ∀ z, |slope (fun r => F r z) t s - G t z| ≤ ε := by
  intro ε he
  have hk' : IsCompact (Icc (0 : ℝ) T ×ˢ B) := isCompact_Icc.prod hk
  let := TopologicalSpace.metrizableSpaceMetric (Fin 1)
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hk'.uniformContinuousOn_of_continuous
      (cG.mono (prod_mono_right (subset_univ B)))) ε he
  have htc := Ioo_subset_Icc_self ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hd)] with s hs hsc hst
  intro z
  have aux (a b : ℝ) (hab : a < b) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      ∃ c ∈ Ioo a b, G c z = slope (fun r => F r z) a b := by
    rw [slope_def_field]
    have e (c) (hc : c ∈ Icc a b) := h c (Icc_subset_Icc ha.1 hb.2 hc) z
    exact exists_hasDerivAt_eq_slope _ _ hab (fun c hc => (e c hc).continuousAt.continuousWithinAt)
      fun c hc => e c (Ioo_subset_Icc_self hc)
  have hdist := mem_ball.mp hst
  rw [Real.dist_eq, abs_lt] at hdist
  obtain ⟨c, hc, heq, hc'⟩ : ∃ c ∈ Icc 0 T, G c z = slope (fun r => F r z) t s ∧ dist c t ≤ δ := by
    rcases lt_or_gt_of_ne (show s ≠ t from hs) with hlt | hlt
    · obtain ⟨c, ⟨h₁, h₂⟩, e⟩ := aux s t hlt hsc htc
      exact ⟨c, ⟨hsc.1.trans h₁.le, h₂.le.trans htc.2⟩, e.trans (slope_comm _ _ _), by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩
    · obtain ⟨c, ⟨h₁, h₂⟩, e⟩ := aux t s hlt htc hsc
      exact ⟨c, ⟨htc.1.trans h₁.le, h₂.le.trans hsc.2⟩, e, by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩
  rw [← heq, ← Real.dist_eq]
  by_cases hm : z ∈ B
  · exact hδ (c, z) ⟨hc, hm⟩ (t, z) ⟨htc, hm⟩ (by simp [Prod.dist_eq, hc'])
  · rw [hz c hc z hm, hz t htc z hm, dist_self]
    exact he.le

private theorem continuous_mean (hd : Regular d) (hK : Solves d K) (x : X) {T : ℝ}
    {F : ℝ → X → ℝ} {B : Set (X)} (hk : IsCompact B)
    (cf : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hz : ∀ s ∈ Icc 0 T, ∀ z, z ∉ B → F s z = 0) :
    ContinuousOn (fun s : ℝ => ∫ z, F s z ∂K s.toNNReal x) (Icc 0 T) := by
  have := hK.markov
  have c (t) (ht : t ∈ Icc 0 T) : Continuous (F t) := continuousOn_univ.mp
    (cf.comp (f := fun z => (t, z)) (by fun_prop) (fun _ _ => ⟨ht, trivial⟩))
  have a (t) (ht : t ∈ Icc 0 T) : HasCompactSupport (F t) := HasCompactSupport.intro hk (hz t ht)
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let := TopologicalSpace.metrizableSpaceMetric (Fin 1)
  obtain ⟨δ, hδ, e⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc.prod hk).uniformContinuousOn_of_continuous
      (cf.mono (prod_mono_right (subset_univ B)))) _ (half_pos he)
  have ct := (continuous_integral_time hd hK (c t ht) (a t ht) x).comp continuous_real_toNNReal
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ),
    mem_nhdsWithin_of_mem_nhds ((ct.tendsto t).eventually (ball_mem_nhds _ (half_pos he)))]
    with s hs hst hs'
  refine (dist_triangle _ (∫ z, F t z ∂K s.toNNReal x) _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ (mem_ball.mp hs')).trans_eq (add_halves ε))
  rw [dist_eq_norm, ← integral_sub ((c s hs).integrable_of_hasCompactSupport (a s hs))
    ((c t ht).integrable_of_hasCompactSupport (a t ht))]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall fun z => ?_)).trans_eq
    (by simp)
  rw [← dist_eq_norm]
  by_cases hm : z ∈ B
  · exact e (s, z) ⟨hs, hm⟩ (t, z) ⟨ht, hm⟩ (by
      simp [Prod.dist_eq, (mem_ball.mp hst).le])
  · rw [hz s hs z hm, hz t ht z hm, dist_self]
    exact (half_pos he).le

/- With compactly supported tests, the time-dependent Dynkin formula follows by
   differentiating the expectation on the diagonal. -/
private theorem time_test (hd : Regular d) (hK : Solves d K) (x : X) {T : ℝ}
    {φ : ℝ → (V) → ℝ} {ψ : ℝ → X → ℝ} {B : Set (X)} (hk : IsCompact B)
    (hφ : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (φ t) ∧ HasCompactSupport (φ t))
    (hψ : ∀ t ∈ Icc 0 T, ∀ z : X, HasDerivAt (fun r => φ r (coords z.1)) (ψ t z) t)
    (cφ : ContinuousOn (fun p : ℝ × X => φ p.1 (coords p.2.1)) (Icc 0 T ×ˢ univ))
    (cψ : ContinuousOn (Function.uncurry ψ) (Icc 0 T ×ˢ univ))
    (hz : ∀ t ∈ Icc 0 T, ∀ z : X, z ∉ B → φ t (coords z.1) = 0 ∧ ψ t z = 0) :
    let F := fun t : ℝ => ∫ z, φ t (coords z.1) ∂K t.toNNReal x
    ContinuousOn F (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T, HasDerivAt F
      (∫ z, ψ t z + d.generator (fun _ => φ t) z ∂K t.toNNReal x) t := by
  let F := fun (r : ℝ) (z : X) => φ r (coords z.1)
  have := hK.markov
  have iF (s : ℝ) (hs : s ∈ Icc 0 T) (a : ℝ≥0) : Integrable (F s) (K a x) :=
    ((hφ s hs).1.continuous.comp (continuous_coords.comp continuous_fst))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro hk (fun z h => (hz s hs z h).1))
  have cG (s) (hs : s ∈ Icc 0 T) : Continuous (ψ s) := continuousOn_univ.mp
    (cψ.comp (f := fun z => (s, z)) (by fun_prop) (fun _ _ => ⟨hs, trivial⟩))
  have kG (s) (hs : s ∈ Icc 0 T) : HasCompactSupport (ψ s) :=
    HasCompactSupport.intro hk (fun z h => (hz s hs z h).2)
  refine ⟨continuous_mean hd hK x (F := F) hk cφ (fun s hs z h => (hz s hs z h).1), ?_⟩
  intro t ht
  have htc := Ioo_subset_Icc_self ht
  let A := d.generator (fun _ => φ t)
  have ha := admissible_of_compact (m := 1) (φ := fun _ => φ t) fun _ => hφ t htc
  have ca : Continuous A := generator_continuous hd ha
  have ka : HasCompactSupport A := generator_compact hd ha
  have hfix : HasDerivAt (fun s : ℝ => ∫ z, F t z ∂K s.toNNReal x)
      (∫ z, A z ∂K t.toNNReal x) t := by
    have c : Continuous fun s : ℝ => ∫ z, A z ∂K s.toNNReal x :=
      (continuous_integral_time hd hK ca ka x).comp continuous_real_toNNReal
    have e := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
    refine (e.const_add (F t x)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht.1] with s hs
    have h := hK.dynkin (fun _ => φ t) (fun _ => hφ t htc) s.toNNReal x
    rw [Real.coe_toNNReal _ (show 0 < s from hs).le] at h
    exact h
  let H (s : ℝ) := ∫ z, F s z ∂K s.toNNReal x
  let J (s : ℝ) := ∫ z, F t z ∂K s.toNNReal x
  let G (s : ℝ) := ∫ z, ψ t z ∂K s.toNNReal x
  have cg : Continuous G :=
    (continuous_integral_time hd hK (cG t htc) (kG t htc) x).comp continuous_real_toNNReal
  have e : Tendsto (fun s => slope H t s - slope J t s - G s) (𝓝[≠] t) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [slope_limit (F := F) ht hk cψ hψ (fun s hs z h => (hz s hs z h).2)
      _ (half_pos he), mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with s hs hsc
    have e : slope H t s - slope J t s =
        ∫ z, slope (fun r => F r z) t s ∂K s.toNNReal x := by
      simp only [slope_def_field, integral_div, integral_sub (iF s hsc _) (iF t htc _), H, J]
      ring
    have hi : Integrable (fun z => slope (fun r => F r z) t s) (K s.toNNReal x) := by
      simp only [slope_def_field]
      exact ((iF s hsc _).sub (iF t htc _)).div_const _
    unfold G
    rw [dist_zero_right, e,
      ← integral_sub hi ((cG t htc).integrable_of_hasCompactSupport (kG t htc))]
    exact (norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall hs)).trans_lt
      (by simpa using he)
  rw [integral_add ((cG t htc).integrable_of_hasCompactSupport (kG t htc))
    (ca.integrable_of_hasCompactSupport ka)]
  have h := (e.add (cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).add
    (hasDerivAt_iff_tendsto_slope.mp hfix)
  simp only [zero_add, sub_add_cancel, J, G] at h
  exact hasDerivAt_iff_tendsto_slope.mpr h

/- Integrate a family of differentiated scalar expectations. The square-root
   barrier absorbs the error at the singular terminal end of the interval. -/
private theorem integrated_lower {T u D : ℝ} (hT : 0 ≤ T) (hu : T < u) (hD : 0 ≤ D)
    {F G : ℝ → (V) → ℝ} {b : (V) → ℝ} (hi : Integrable b)
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (F t) ∧ AEStronglyMeasurable (G t))
    (hb : ∀ t ∈ Icc 0 T, ∀ y, ‖F t y‖ ≤ b y ∧ ‖G t y‖ ≤ b y)
    (hc : ∀ y, ContinuousOn (fun t => F t y) (Icc 0 T))
    (hd : ∀ y, ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => F r y) (G t y) t)
    (hl : ∀ t ∈ Ioo 0 T, -(D / √(u - t)) ≤ ∫ y, G t y) :
    (∫ y, F 0 y) - 2 * D * √u ≤ ∫ y, F T y := by
  let g (t : ℝ) := (∫ y, F t y) - 2 * D * √(u - t)
  have cg : ContinuousOn g (Icc 0 T) :=
    (continuousOn_of_dominated (fun s hs => (hm s hs).1)
      (fun s hs => .of_forall fun y => (hb s hs y).1) hi (.of_forall hc)).sub (by fun_prop)
  have dg (t) (ht : t ∈ Ioo 0 T) : HasDerivAt g
      ((∫ y, G t y) - 2 * D * (-1 / (2 * √(u - t)))) t := by
    have htc := Ioo_subset_Icc_self ht
    have e := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (Ioo_mem_nhds ht.1 ht.2) (by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using (hm s hs).1)
      (hi.mono' (hm t htc).1 (.of_forall fun y => (hb t htc y).1)) (hm t htc).2
      (.of_forall fun y s hs => (hb s (Ioo_subset_Icc_self hs) y).2) hi (.of_forall hd)
    have hs := ((hasDerivAt_id' t).const_sub u).sqrt (sub_pos.mpr (ht.2.trans hu)).ne'
    exact e.2.sub (hs.const_mul (2 * D))
  have hg : MonotoneOn g (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cg
    · rw [interior_Icc]
      exact fun t ht => (dg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(dg t ht).deriv]
      linarith only [hl t ht, show 2 * D * (-1 / (2 * √(u - t))) = -(D / √(u - t)) by ring]
  have he := hg (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  unfold g at he
  rw [sub_zero] at he
  exact he.trans (sub_le_self _ (by positivity))

private theorem weighted_mean {μ : Measure (X)} [IsProbabilityMeasure μ] {B : Set (X)}
    (hk : IsCompact B) {f : (V) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {F : X → (V) → ℝ} (cF : Continuous (Function.uncurry F))
    (hz : ∀ z, z ∉ B → ∀ y, F z y = 0) :
    AEStronglyMeasurable (fun y => f y * ∫ z, F z y ∂μ) ∧
      (∫ y, f y * ∫ z, F z y ∂μ) = ∫ z, (∫ y, f y * F z y) ∂μ ∧
      Integrable (fun z => ∫ y, f y * F z y) μ := by
  let H : X → (V) → ℝ := fun z y => f y * F z y
  have cH : Continuous (Function.uncurry H) := (hf.comp continuous_snd).mul cF
  have iH : Integrable (Function.uncurry H) (μ.prod volume) := by
    refine cH.integrable_of_hasCompactSupport (HasCompactSupport.intro (hk.prod hc) ?_)
    rintro ⟨z, y⟩ h
    by_cases he : f y = 0
    · exact show f y * F z y = 0 by rw [he, zero_mul]
    exact show f y * F z y = 0 by
      rw [hz z (fun h' => h ⟨h', subset_tsupport _ he⟩) y, mul_zero]
  have e : (fun y => f y * ∫ z, F z y ∂μ) = fun y => ∫ z, H z y ∂μ := by
    funext y
    rw [← integral_const_mul]
  rw [e]
  exact ⟨iH.integral_prod_right.aestronglyMeasurable, (integral_integral_swap iH).symm,
    iH.integral_prod_left⟩

/- Pointwise-in-destination tests, integrated against a compactly supported payoff. -/
theorem average_lower (hd : Regular d) (hK : Solves d K) (x : X) {T : ℝ≥0} {u D : ℝ}
    (hu : (T : ℝ) < u) (hD : 0 ≤ D) {B : Set (X)} (hk : IsCompact B)
    {φ : (V) → ℝ → (V) → ℝ} {ψ : (V) → ℝ → X → ℝ} {r : ℝ → X → (V) → ℝ}
    (hφ : ∀ y, ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (φ y t) ∧ HasCompactSupport (φ y t))
    (hψ : ∀ y, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : X,
      HasDerivAt (fun b => φ y b (coords z.1)) (ψ y t z) t)
    (cφ : ContinuousOn (fun p : ℝ × (X) × (V) => φ p.2.2 p.1 (coords p.2.1.1))
      (Icc (0 : ℝ) T ×ˢ univ))
    (cψ : ∀ y, ContinuousOn (Function.uncurry (ψ y)) (Icc (0 : ℝ) T ×ˢ univ))
    (cr : ContinuousOn (fun p : ℝ × (X) × (V) => r p.1 p.2.1 p.2.2) (Icc (0 : ℝ) T ×ˢ univ))
    (hr : ∀ y, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : X,
      ψ y t z + d.generator (fun _ => φ y t) z = r t z y)
    (hz : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : X, z ∉ B → ∀ y,
      φ y t (coords z.1) = 0 ∧ ψ y t z = 0 ∧ r t z y = 0)
    {f : (V) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hb : ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, -(D / √(u - t)) ≤ ∫ y, f y * r t z y) :
    (∫ y, f y * φ y 0 (coords x.1)) - 2 * D * √u ≤
      ∫ z, (∫ y, f y * φ y T (coords z.1)) ∂K T x := by
  have := hK.markov
  let I := Icc (0 : ℝ) T
  let P (t : ℝ) := K t.toNNReal x
  let Φ (t : ℝ) (z : X) (y : V) := φ y t (coords z.1)
  let F (t : ℝ) (y : V) := f y * ∫ z, Φ t z y ∂P t
  let G (t : ℝ) (y : V) := f y * ∫ z, r t z y ∂P t
  have step (y : V) := time_test hd hK x (φ := φ y) (ψ := ψ y) hk (hφ y) (hψ y)
    (cφ.comp (f := fun p : ℝ × X => (p.1, p.2, y)) (by fun_prop)
      fun _ h => ⟨h.1, trivial⟩) (cψ y) (fun t ht z h => ⟨(hz t ht z h y).1, (hz t ht z h y).2.1⟩)
  have data (t) (ht : t ∈ I) := weighted_mean (μ := P t) (F := Φ t) hk hf hc
    (continuousOn_univ.mp (cφ.comp (f := fun p => (t, p)) (by fun_prop) (fun _ _ => ⟨ht, trivial⟩)))
    fun z h y => (hz t ht z h y).1
  have err (t) (ht : t ∈ I) := weighted_mean (μ := P t) (F := r t) hk hf hc
    (continuousOn_univ.mp (cr.comp (f := fun p => (t, p)) (by fun_prop) (fun _ _ => ⟨ht, trivial⟩)))
    fun z h y => (hz t ht z h y).2.2
  have hcomp : IsCompact (I ×ˢ B ×ˢ tsupport f) := isCompact_Icc.prod (hk.prod hc)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    ((cφ.prodMk cr).mono (prod_mono_right (subset_univ _)))
  have hbound (t) (ht : t ∈ I) (y : V) :
      ‖F t y‖ ≤ |f y| * max 0 C ∧ ‖G t y‖ ≤ |f y| * max 0 C := by
    by_cases he : f y = 0
    · simp [F, G, he]
    have h (z : X) : ‖Φ t z y‖ ≤ max 0 C ∧ ‖r t z y‖ ≤ max 0 C := by
      by_cases hm : z ∈ B
      · exact max_le_iff.mp ((hC (t, z, y) ⟨ht, hm, subset_tsupport f he⟩).trans (le_max_right _ _))
      · simp [Φ, (hz t ht z hm y).1, (hz t ht z hm y).2.2]
    have a {g : X → ℝ} (hg : ∀ z, ‖g z‖ ≤ max 0 C) : ‖f y * ∫ z, g z ∂P t‖ ≤ |f y| * max 0 C := by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_integral_le_of_norm_le_const (.of_forall hg)).trans_eq (by simp)) (abs_nonneg _)
    exact ⟨a (fun z => (h z).1), a (fun z => (h z).2)⟩
  have hlo (t) (ht : t ∈ Ioo (0 : ℝ) T) : -(D / √(u - t)) ≤ ∫ y, G t y := by
    obtain ⟨_, e, hi⟩ := err t (Ioo_subset_Icc_self ht)
    unfold G
    rw [e]
    simpa using integral_mono (μ := P t) (integrable_const _) hi (hb t ht)
  have e := integrated_lower T.coe_nonneg hu hD (F := F) (G := G)
    ((hf.integrable_of_hasCompactSupport hc).abs.mul_const (max 0 C))
    (fun t ht => ⟨(data t ht).1, (err t ht).1⟩) hbound
    (fun y => continuousOn_const.mul (step y).1) (fun y t ht => by
      have h := ((step y).2 t ht).const_mul (f y)
      simp only [hr y t (Ioo_subset_Icc_self ht)] at h
      exact h) hlo
  unfold F at e
  rw [(data _ (right_mem_Icc.mpr T.coe_nonneg)).2.1] at e
  simpa [P, Φ, hK.zero, Kernel.id_apply] using e

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic
