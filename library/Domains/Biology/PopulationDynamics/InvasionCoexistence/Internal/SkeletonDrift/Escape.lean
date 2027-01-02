/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Invariant
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.SkeletonDrift.Limit
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.SkeletonDrift.Moments
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.UrysohnsLemma

/-!
# Time averages when the drift function decreases too little in expectation
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ} {β e : ℝ}

/- For a probability measure the first absolute moment is at most the root of the second moment. -/
private theorem integral_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (h₂ : Integrable (fun x => f x ^ 2) μ) : (∫ x, |f x| ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) := by
  have h := variance_nonneg |f| μ
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h₂).abs] at h
  simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at h
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp h)

theorem weight_pos {z : State n m} (hz : z ∈ inner n m) (θ : ℝ) : 0 < weight U p β θ z := by
  rw [weight_of_mem hz]
  exact Real.exp_pos _

private theorem weight_sq (θ : ℝ) (z : State n m) :
    weight U p β θ z ^ 2 = weight U p β (2 * θ) z := by
  by_cases hz : z ∈ inner n m
  · rw [weight_of_mem hz, weight_of_mem hz, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  · simp [weight, hz]

/- Suppose the expectation of the drift function at time `T` is at least `κ` times its initial
value. This bounds, at every time up to `T`, the mean distance from one of the ratio of the drift
function to its initial value. The bound is small when `κ` is close to one and `θ c T` close to
zero. -/
theorem weight_spread (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) {c C : ℝ}
    (h : Tuned d U p β c C) {θ : ℝ} (hθ : 0 < θ) (hθC : 2 * θ * C ≤ 1) (hθβ : 2 * θ * β ≤ 1)
    {T : ℝ≥0} (hT : 2 * θ * c * T < 1) {z : State n m} (hz : z ∈ inner n m) {κ : ℝ}
    (hκ : κ * weight U p β θ z ≤ ∫ y, weight U p β θ y ∂K T z) {s : ℝ≥0} (hs : s ≤ T) :
    (∫ y, |weight U p β θ y / weight U p β θ z - 1| ∂K s z) ≤
      √(1 / (1 - 2 * θ * c * T) - 2 * (κ * (1 - θ * c * T)) + 1) := by
  have hKs := hK.markov s
  have hV := weight_pos (U := U) (p := p) (β := β) hz θ
  have hx {a : ℝ} (ha : 0 ≤ a) (h₂ : 2 * θ * a ≤ 1) : θ * a ≤ 1 := by
    nlinarith [mul_nonneg hθ.le ha]
  have hT₁ : θ * c * T < 1 := by
    nlinarith [mul_nonneg (mul_nonneg hθ.le h.c_pos.le) T.coe_nonneg]
  have hT₂ : 0 < 1 - θ * c * T := sub_pos.mpr hT₁
  have hae (t : ℝ≥0) : ∀ᵐ y ∂K t z, y ∈ inner n m := by
    rw [ae_iff]
    exact inner_preserved hd hK hU t hz
  have m₁ {t : ℝ≥0} (ht : t ≤ T) {y : State n m} (hy : y ∈ inner n m) :=
    weight_moment hd hK hU h hθ (hx h.carre_pos.le hθC) (hx h.beta_pos.le hθβ) hT₁ ht hy
  have m₂ := weight_moment hd hK hU h (mul_pos two_pos hθ) hθC hθβ hT hs hz
  /- The first moment at `s` is almost as large as at `T`. -/
  have h₁ : κ * (1 - θ * c * T) * weight U p β θ z ≤ ∫ y, weight U p β θ y ∂K s z := by
    have hi := (m₁ (le_refl T) hz).1
    have e : K T z = (K (T - s) ∘ₖ K s) z := by rw [← hK.add, add_tsub_cancel_of_le hs]
    have h₂ : (∫ y, weight U p β θ y ∂K T z) ≤
        ∫ y, weight U p β θ y / (1 - θ * c * T) ∂K s z := by
      rw [e] at hi ⊢
      rw [Kernel.integral_comp hi]
      exact integral_mono_ae hi.integral_comp ((m₁ hs hz).1.div_const _)
        ((hae s).mono fun y hy => (m₁ tsub_le_self hy).2)
    rw [integral_div] at h₂
    have h₃ := (le_div_iff₀ hT₂).mp (hκ.trans h₂)
    linarith
  have hsq (y : State n m) : (weight U p β θ y / weight U p β θ z - 1) ^ 2 =
      weight U p β (2 * θ) y / weight U p β (2 * θ) z -
        2 * (weight U p β θ y / weight U p β θ z) + 1 := by
    rw [← weight_sq, ← weight_sq, sub_sq, div_pow]
    ring
  have i₁ := (m₁ hs hz).1.div_const (weight U p β θ z)
  have i₂ := m₂.1.div_const (weight U p β (2 * θ) z)
  have i₀ : Integrable (fun y => weight U p β θ y / weight U p β θ z - 1) (K s z) :=
    i₁.sub (integrable_const 1)
  have i₄ : Integrable (fun y => weight U p β (2 * θ) y / weight U p β (2 * θ) z -
      2 * (weight U p β θ y / weight U p β θ z)) (K s z) := i₂.sub (i₁.const_mul 2)
  have i₃ : Integrable (fun y => (weight U p β θ y / weight U p β θ z - 1) ^ 2) (K s z) := by
    simp only [hsq]
    exact i₄.add (integrable_const 1)
  refine (integral_abs_le_sqrt i₀ i₃).trans (Real.sqrt_le_sqrt ?_)
  simp only [hsq]
  rw [integral_add i₄ (integrable_const 1), integral_sub i₂ (i₁.const_mul 2),
    integral_const_mul, integral_div, integral_div]
  have h₂ : (∫ y, weight U p β (2 * θ) y ∂K s z) / weight U p β (2 * θ) z ≤
      1 / (1 - 2 * θ * c * T) := by
    rw [div_le_iff₀ (weight_pos hz _), one_div_mul_eq_div]
    exact m₂.2
  have h₃ : κ * (1 - θ * c * T) ≤ (∫ y, weight U p β θ y ∂K s z) / weight U p β θ z :=
    (le_div_iff₀ hV).mpr h₁
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/- If the initial values tend to infinity and the ratios stay close to one in mean, a limit of the
time averages gives no mass to the interior. -/
theorem limit_inner (hK : Solves d K) (hU : IsLyapunov d U) {θ : ℕ → ℝ} (hθ : ∀ j, 0 < θ j)
    (hθ₁ : ∀ j, θ j ≤ 1) {z : ℕ → State n m} (hz : ∀ j, z j ∈ inner n m)
    (hV : Tendsto (fun j => weight U p β (θ j) (z j)) atTop atTop) {T : ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ j, ∀ s ≤ T j, Integrable (weight U p β (θ j)) (K s (z j)) ∧
      (∫ y, |weight U p β (θ j) y / weight U p β (θ j) (z j) - 1| ∂K s (z j)) ≤ δ j)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {ν : Measure (State n m)} [IsFiniteMeasure ν]
    (hν : ∀ φ : State n m → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun j => average K (z j) (T j) φ) l (𝓝 (∫ y, φ y ∂ν))) :
    ν (inner n m) = 0 := by
  rw [isOpen_inner.measure_eq_iSup_isCompact]
  refine le_antisymm (iSup₂_le fun A hA => iSup_le fun hAc => ?_) bot_le
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hAc isOpen_inner hA
  obtain ⟨S, hS⟩ := h₂.exists_bound_of_continuousOn ((continuousOn_potential hU p β).mono h₃)
  have h₅ : ∀ᶠ j in atTop, |average K (z j) (T j) φ| ≤ 2 * δ j := by
    filter_upwards [hV.eventually_ge_atTop (2 * Real.exp |S|)] with j hj
    have hVj := weight_pos (U := U) (p := p) (β := β) (hz j) (θ j)
    have hδ₀ : 0 ≤ δ j := (integral_nonneg fun y => abs_nonneg _).trans (hs j 0 bot_le).2
    have h₆ (y : State n m) :
        |φ y| ≤ 2 * |weight U p β (θ j) y / weight U p β (θ j) (z j) - 1| := by
      by_cases hy : y ∈ tsupport φ
      · have h₇ : weight U p β (θ j) y ≤ Real.exp |S| := by
          rw [weight_of_mem (h₃ hy)]
          refine Real.exp_le_exp.mpr ?_
          have h₈ : |potential U p β 0 (coords y.1)| ≤ |S| := (hS y hy).trans (le_abs_self S)
          calc θ j * potential U p β 0 (coords y.1) ≤ θ j * |S| :=
                mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₈) (hθ j).le
            _ ≤ |S| := mul_le_of_le_one_left (abs_nonneg _) (hθ₁ j)
        have h₈ : weight U p β (θ j) y / weight U p β (θ j) (z j) ≤ 1 / 2 := by
          rw [div_le_iff₀ hVj]
          linarith
        rw [abs_of_nonneg (h₄ y).1, abs_of_nonpos (by linarith)]
        linarith [(h₄ y).2]
      · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
        positivity
    refine abs_average_le_of_forall (by positivity) _ fun s hsT => ?_
    have h₇ := hs j s hsT
    have hKs := hK.markov s
    calc |∫ y, φ y ∂K s (z j)| ≤ ∫ y, |φ y| ∂K s (z j) := abs_integral_le_integral_abs
      _ ≤ ∫ y, 2 * |weight U p β (θ j) y / weight U p β (θ j) (z j) - 1| ∂K s (z j) := by
          refine integral_mono_of_nonneg (.of_forall fun y => abs_nonneg _) ?_ (.of_forall h₆)
          exact (((h₇.1.div_const _).sub (integrable_const 1)).abs).const_mul 2
      _ ≤ 2 * δ j := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left h₇.2 two_pos.le
  have h₆ : (∫ y, φ y ∂ν) ≤ 0 := by
    have l₁ := hν φ φ.continuous h₂
    have l₂ : Tendsto (fun j => 2 * δ j) l (𝓝 0) := by
      simpa using (hδ.const_mul 2).mono_left hl
    exact le_of_tendsto_of_tendsto l₁ l₂ ((h₅.filter_mono hl).mono fun j hj =>
      (le_abs_self _).trans hj)
  have h₇ : ν A ≤ ∫⁻ y, ENNReal.ofReal (φ y) ∂ν :=
    meas_le_lintegral₀ φ.continuous.measurable.ennreal_ofReal.aemeasurable fun y hy => by
      simp [show φ y = 1 from h₁ hy]
  rw [← ofReal_integral_eq_lintegral_ofReal (φ.continuous.integrable_of_hasCompactSupport h₂)
    (.of_forall fun y => (h₄ y).1), ENNReal.ofReal_of_nonpos h₆] at h₇
  exact h₇

/- Under an invariant measure carried by the boundary the mean rate is at most minus the mass. -/
theorem boundary_rate (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    (hb : ∀ μ, IsBoundaryLaw K μ →
      (∫ z, -(∑ i, p i * logGrowth d.f d.g (d.Γ.transpose * d.Γ) i z) ∂μ) ≤ -1)
    {ν : Measure (State n m)} [IsFiniteMeasure ν] (hi : ∀ t, (K t).Invariant ν)
    (h₀ : ν (inner n m) = 0) :
    Integrable (control d) ν ∧ Integrable (rate d U p β fun _ => 1) ν ∧
      (∫ z, (rate d U p β (fun _ => 1) z + 1) ∂ν) ≤ 0 := by
  by_cases hν : ν = 0
  · subst hν
    simp
  have : NeZero ν := ⟨hν⟩
  let μ : Measure (State n m) := (ν univ)⁻¹ • ν
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasureSMul
  have hμi (t : ℝ≥0) : (K t).Invariant μ := by
    change (K t) ∘ₘ ((ν univ)⁻¹ • ν) = _
    rw [Measure.comp_smul, (hi t).def]
  have hμ₀ : μ {z | ∀ i, 0 < z.1 i} = 0 := by
    change ((ν univ)⁻¹ • ν) (inner n m) = 0
    rw [smul_apply, h₀, smul_zero]
  obtain ⟨h₁, h₂, h₃⟩ := invariant_control hd hK hU hμi
  have h₄ : Integrable (control d) μ := by
    refine h₁.mono' (continuous_control hd).aestronglyMeasurable (.of_forall fun z => ?_)
    have hc : 0 ≤ control d z := zero_le_one.trans (one_le_control d z)
    rw [Real.norm_of_nonneg hc]
    exact le_mul_of_one_le_left hc (hU.one_le z.1)
  let σ := d.Γ.transpose * d.Γ
  have h₅ (i : Fin n) : Integrable (logGrowth d.f d.g σ i) μ :=
    (h₄.const_mul (1 + |σ i i|)).mono' (continuous_logGrowth hd i).aestronglyMeasurable
      (.of_forall (abs_logGrowth_le d i))
  have h₆ : Integrable (fun z => -(∑ i, p i * logGrowth d.f d.g σ i z)) μ :=
    (integrable_finsetSum _ fun i _ => (h₅ i).const_mul (p i)).neg
  have hr (z : State n m) : rate d U p β (fun _ => 1) z =
      β * d.generator (fun _ x => Real.log (U x)) z +
        -(∑ i, p i * logGrowth d.f d.g σ i z) := by
    simp [rate, logGrowth, sub_eq_add_neg, σ]
  have h₇ : Integrable (rate d U p β fun _ => 1) μ :=
    ((h₂.const_mul β).add h₆).congr (.of_forall fun z => (hr z).symm)
  have h₈ : (∫ z, (rate d U p β (fun _ => 1) z + 1) ∂μ) ≤ 0 := by
    rw [integral_add h₇ (integrable_const 1)]
    simp only [hr]
    rw [integral_add (h₂.const_mul β) h₆, integral_const_mul, h₃]
    have := hb μ ⟨hμ, hμi, hμ₀⟩
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have hm₁ : (ν univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top ν _)
  have hm₂ : (ν univ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr fun h => hν (Measure.measure_univ_eq_zero.mp h)
  refine ⟨(integrable_smul_measure hm₁ hm₂).mp h₄, (integrable_smul_measure hm₁ hm₂).mp h₇, ?_⟩
  rw [integral_smul_measure, smul_eq_mul] at h₈
  exact nonpos_of_mul_nonpos_right h₈ (ENNReal.toReal_pos hm₁ hm₂)

private theorem isCompact_sublevel (hU : IsLyapunov d U) (r : ℝ) :
    IsCompact {z : State n m | U (coords z.1) ≤ r} := by
  obtain ⟨s, hs⟩ := hU.proper r
  exact (isCompact_box s).of_isClosed_subset (isClosed_le (continuous_lyapunov hU)
    continuous_const) fun z hz => not_lt.mp fun h => (hs z.1 h.le).not_ge hz

private theorem abs_max_neg_le {a M : ℝ} (hM : 0 ≤ M) : |max a (-M)| ≤ |a| := by
  rcases le_total (-M) a with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, abs_neg, abs_of_nonneg hM, abs_of_nonpos (h.trans (neg_nonpos.mpr hM))]
    linarith

/- A bounded continuous majorant of the rate, and a cutoff, that together nearly realize the
mean rate. -/
theorem exists_majorant (hd : Regular d) (hU : IsLyapunov d U) {c C : ℝ}
    (h : Tuned d U p β c C) {ν : Measure (State n m)} [IsFiniteMeasure ν]
    (h₁ : Integrable (control d) ν) (h₂ : Integrable (rate d U p β fun _ => 1) ν)
    (h₃ : (∫ z, (rate d U p β (fun _ => 1) z + 1) ∂ν) ≤ 0) :
    ∃ (ε M : ℝ) (χ : State n m → ℝ), 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ M ∧ Continuous χ ∧ HasCompactSupport χ ∧
      (∀ y, cutRate d U p β ε M (fun _ => 1) y + 1 ≤
        χ y * (cutRate d U p β ε M (fun _ => 1) y + 1) + 1 / 4) ∧
      (∫ y, χ y * (cutRate d U p β ε M (fun _ => 1) y + 1) ∂ν) ≤ 1 / 4 := by
  choose χ e₁ e₂ e₃ e₄ using fun N : ℕ => exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_sublevel (n := n) (m := m) hU (N + 1)) isOpen_univ (subset_univ _)
  let ε (N : ℕ) : ℝ := 1 / (N + 1)
  have hε (N : ℕ) : 0 < ε N := by positivity
  have hε₁ (N : ℕ) : ε N ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [N.cast_nonneg (α := ℝ)]
  have hεl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hM (N : ℕ) : (1 : ℝ) ≤ N + 1 := by linarith [N.cast_nonneg (α := ℝ)]
  let F (N : ℕ) : State n m → ℝ := cutRate d U p β (ε N) (N + 1) fun _ => 1
  have hF (N : ℕ) : Continuous (F N) := continuous_cutRate hd hU p β _ _ continuous_const
  have hone : ∀ i : Fin n, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have k₁ (N : ℕ) (y : State n m) : F N y + 1 ≤ χ N y * (F N y + 1) + c * ε N := by
    have hcε : 0 ≤ c * ε N := mul_nonneg h.c_pos.le (hε N).le
    by_cases hy : U (coords y.1) ≤ N + 1
    · rw [show χ N y = 1 from e₁ N hy]
      linarith
    · have h₄ : F N y + 1 ≤ c * ε N := by
        refine (cutRate_add_one_le h hU (hε₁ N) (hM N) hone y).trans ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left h.c_pos.le (by positivity) (not_le.mp hy).le
      have h₅ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr (e₄ N y).2)
      have h₆ := mul_le_mul_of_nonneg_right (sub_le_self 1 (e₄ N y).1) hcε
      linarith
  have k₂ : Tendsto (fun N => ∫ y, χ N y * (F N y + 1) ∂ν) atTop
      (𝓝 (∫ y, (rate d U p β (fun _ => 1) y + 1) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => |rate d U p β (fun _ => 1) y| + control d y + 1)
      (fun N => ((χ N).continuous.mul ((hF N).add continuous_const)).aestronglyMeasurable)
      ((h₂.abs.add h₁).add (integrable_const 1)) (fun N => .of_forall fun y => ?_)
      (.of_forall fun y => ?_)
    · have hc := one_le_control d y
      have h₄ : |F N y| ≤ |rate d U p β (fun _ => 1) y| + control d y := by
        refine (abs_max_neg_le (zero_le_one.trans (hM N))).trans ((abs_add_le _ _).trans ?_)
        rw [abs_of_nonneg (mul_nonneg (hε N).le (zero_le_one.trans hc))]
        exact add_le_add_right (mul_le_of_le_one_left (zero_le_one.trans hc) (hε₁ N)) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (e₄ N y).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (e₄ N y).2).trans ((abs_add_le _ _).trans ?_)
      rw [abs_one]
      linarith
    · have h₄ : Tendsto (fun N => rate d U p β (fun _ => 1) y + ε N * control d y + 1) atTop
          (𝓝 (rate d U p β (fun _ => 1) y + 0 * control d y + 1)) :=
        (tendsto_const_nhds.add (hεl.mul_const _)).add_const 1
      rw [zero_mul, add_zero] at h₄
      refine h₄.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (U (coords y.1)),
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (|rate d U p β (fun _ => 1) y|)]
        with N hN₁ hN₂
      have h₅ : U (coords y.1) ≤ N + 1 := by linarith
      have h₆ := mul_nonneg (hε N).le (zero_le_one.trans (one_le_control d y))
      have h₇ : F N y = rate d U p β (fun _ => 1) y + ε N * control d y :=
        max_eq_left (by linarith [neg_abs_le (rate d U p β (fun _ => 1) y)])
      rw [show χ N y = 1 from e₁ N h₅, one_mul, h₇]
  have k₃ : Tendsto (fun N => c * ε N) atTop (𝓝 0) := by simpa using hεl.const_mul c
  obtain ⟨N, hN₁, hN₂⟩ := ((k₂.eventually (Iic_mem_nhds (h₃.trans_lt (by norm_num : (0 : ℝ) <
    1 / 4)))).and (k₃.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  exact ⟨ε N, N + 1, χ N, hε N, hε₁ N, hM N, (χ N).continuous, e₂ N,
    fun y => (k₁ N y).trans (add_le_add_right hN₂ _), hN₁⟩

/- If the expectation of the drift function at time `T` is at least `1 - θ T / 4` times its initial
value, then the time average of `cutRate` is at least `-1 / 4`, up to the error `max c M * δ`.
Here `δ` bounds the mean distance from one of the ratio of the drift function to its start. -/
theorem average_rate_ge (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) {c C : ℝ}
    (h : Tuned d U p β c C) {θ ε M : ℝ} (hθ : 0 < θ) (hθε : θ * C ≤ ε) (hε : ε ≤ 1)
    (hθβ : θ * β ≤ 1) (hM : 1 ≤ M) {T : ℝ≥0} (hT₀ : 0 < T) (hT : θ * c * T < 1) {z : State n m}
    (hz : z ∈ inner n m)
    (hκ : (1 - θ * T / 4) * weight U p β θ z ≤ ∫ y, weight U p β θ y ∂K T z) {δ : ℝ}
    (hδ : ∀ s ≤ T, (∫ y, |weight U p β θ y / weight U p β θ z - 1| ∂K s z) ≤ δ) :
    -(1 / 4) ≤ average K z T (cutRate d U p β ε M fun _ => 1) + max c M * δ := by
  let F : State n m → ℝ := cutRate d U p β ε M fun _ => 1
  have hone : ∀ i : Fin n, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hF : Measurable F := (continuous_cutRate hd hU p β ε M continuous_const).measurable
  have hFb (y : State n m) : |F y| ≤ max c M := abs_cutRate_le h hU hε hM hone y
  have hB : 0 ≤ max c M := h.c_pos.le.trans (le_max_left _ _)
  have hV := weight_pos (U := U) (p := p) (β := β) hz θ
  have hT' : (0 : ℝ) < T := hT₀
  have hm (s : ℝ≥0) (hs : s ≤ T) :=
    weight_moment hd hK hU h hθ (hθε.trans hε) hθβ hT hs hz
  have hi (s : ℝ≥0) (hs : s ≤ T) : Integrable (fun y => weight U p β θ y * F y) (K s z) := by
    refine ((hm s hs).1.mul_const (max c M)).mono'
      ((measurable_weight hU p β θ).mul hF).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg θ y)]
    exact mul_le_mul_of_nonneg_left (hFb y) (weight_nonneg θ y)
  have h₁ := weight_dynkin hd hK hU h hθ hθε hε hθβ hM hT hz
  have h₂ : (∫ s in (0 : ℝ)..(T : ℝ), ∫ y, weight U p β θ y * F y ∂K s.toNNReal z) ≤
      ∫ s in (0 : ℝ)..(T : ℝ), weight U p β θ z * ((∫ y, F y ∂K s.toNNReal z) + max c M * δ) := by
    have hs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : s.toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.mpr hs.2
    refine intervalIntegral.integral_mono_on T.coe_nonneg ?_ ?_ fun s hs₀ => ?_
    · refine intervalIntegrable_time hd hK z ((measurable_weight hU p β θ).mul hF)
        (C := weight U p β θ z / (1 - θ * c * T) * max c M) fun s hs₀ => ?_
      rw [uIoc_of_le T.coe_nonneg] at hs₀
      have h₃ := hm s.toNNReal (hs (Ioc_subset_Icc_self hs₀))
      calc |∫ y, weight U p β θ y * F y ∂K s.toNNReal z|
          ≤ ∫ y, |weight U p β θ y * F y| ∂K s.toNNReal z := abs_integral_le_integral_abs
        _ ≤ ∫ y, weight U p β θ y * max c M ∂K s.toNNReal z := by
            refine integral_mono (hi _ (hs (Ioc_subset_Icc_self hs₀))).abs (h₃.1.mul_const _)
              fun y => ?_
            simp only [abs_mul, abs_of_nonneg (weight_nonneg θ y)]
            exact mul_le_mul_of_nonneg_left (hFb y) (weight_nonneg θ y)
        _ ≤ weight U p β θ z / (1 - θ * c * T) * max c M := by
            rw [integral_mul_const]
            exact mul_le_mul_of_nonneg_right h₃.2 hB
    · exact ((intervalIntegrable_bounded hd hK hF hFb z _ _).add (by simp)).const_mul _
    · have hKs := hK.markov s.toNNReal
      have h₃ := (hm s.toNNReal (hs hs₀)).1
      have h₄ : Integrable (fun y => weight U p β θ y / weight U p β θ z - 1) (K s.toNNReal z) :=
        (h₃.div_const _).sub (integrable_const 1)
      have h₅ := integrable_bounded hK hF hFb s.toNNReal z
      calc (∫ y, weight U p β θ y * F y ∂K s.toNNReal z)
          ≤ ∫ y, weight U p β θ z * (F y + max c M *
              |weight U p β θ y / weight U p β θ z - 1|) ∂K s.toNNReal z := by
            refine integral_mono (hi _ (hs hs₀)) ((h₅.add (h₄.abs.const_mul _)).const_mul _)
              fun y => ?_
            have h₆ : weight U p β θ y * F y = weight U p β θ z *
                (F y + (weight U p β θ y / weight U p β θ z - 1) * F y) := by
              field_simp
              ring
            simp only [h₆]
            refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hV.le
            refine (le_abs_self _).trans ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hFb y) (abs_nonneg _)
        _ = weight U p β θ z * ((∫ y, F y ∂K s.toNNReal z) + max c M *
              ∫ y, |weight U p β θ y / weight U p β θ z - 1| ∂K s.toNNReal z) := by
            rw [integral_const_mul, integral_add h₅ (h₄.abs.const_mul _), integral_const_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left (hδ _ (hs hs₀)) hB) _) hV.le
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (intervalIntegrable_bounded hd hK hF hFb z _ _) (by simp),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hθ.le
  have h₄ : 0 ≤ weight U p β θ z * θ * (T / 4 + ((∫ s in (0 : ℝ)..(T : ℝ),
      ∫ y, F y ∂K s.toNNReal z) + T * (max c M * δ))) := by
    linarith
  have h₅ := nonneg_of_mul_nonneg_right h₄ (mul_pos hV hθ)
  have h₆ : (∫ s in (0 : ℝ)..(T : ℝ), ∫ y, F y ∂K s.toNNReal z) = T * average K z T F := by
    unfold average
    field_simp
  rw [h₆] at h₅
  have h₇ : 0 ≤ (T : ℝ) * (1 / 4 + (average K z T F + max c M * δ)) := by linarith
  linarith [nonneg_of_mul_nonneg_right h₇ hT']

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
