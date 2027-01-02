/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.ShortTime.Law

/- Couplings of the short-time laws from two densities in one mode, lifted from couplings of the
displacements. -/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped NNReal ENNReal RealInnerProductSpace

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {M : Set (Fin n → ℝ≥0)}

/- A coupling of two image laws comes from a coupling of the laws themselves. -/
private theorem exists_lift {S E : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace E] [StandardBorelSpace E] {μ ν : Measure S} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T U : S → E} (hT : Measurable T) (hU : Measurable U)
    {π : Measure (E × E)}
    (h₁ : π.map Prod.fst = μ.map T) (h₂ : π.map Prod.snd = ν.map U) :
    ∃ ρ : Measure (S × S), IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν ∧
      ρ.map (fun w => (T w.1, U w.2)) = π := by
  have hf : Measurable fun s : S => (s, T s) := measurable_id.prodMk hT
  have hg : Measurable fun s : S => (U s, s) := hU.prodMk measurable_id
  have hj : Measurable fun z : (S × E) × E => (z.1.2, z.2) := by fun_prop
  have hj' : Measurable fun z : ((S × E) × E) × S => (z.1.2, z.2) := by fun_prop
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ := exists_gluing (μ.map fun s => (s, T s)) π (by
    rw [h₁, Measure.map_map measurable_snd hf]
    rfl)
  obtain ⟨ω, hω, hω₁, hω₂⟩ := exists_gluing τ (ν.map fun s => (U s, s)) (by
    rw [Measure.map_map measurable_fst hg]
    change _ = ν.map U
    rw [← h₂, ← hτ₂, Measure.map_map measurable_snd hj]
    rfl)
  have hi : Measurable fun w : ((S × E) × E) × S => (w.1.1.1, w.2) := by fun_prop
  refine ⟨ω.map fun w => (w.1.1.1, w.2), inferInstance, ?_, ?_, ?_⟩
  · have h : μ = ((ω.map Prod.fst).map Prod.fst).map Prod.fst := by
      rw [hω₁, hτ₁, Measure.map_map measurable_fst hf]
      exact Measure.map_id.symm
    rw [h, Measure.map_map measurable_fst hi, Measure.map_map measurable_fst measurable_fst,
      Measure.map_map (measurable_fst.comp measurable_fst) measurable_fst]
    rfl
  · have h : ν = (ω.map fun z => (z.1.2, z.2)).map Prod.snd := by
      rw [hω₂, Measure.map_map measurable_snd hg]
      exact Measure.map_id.symm
    rw [h, Measure.map_map measurable_snd hi, Measure.map_map measurable_snd hj']
    rfl
  · have ha : ∀ᵐ w ∂ω, T w.1.1.1 = w.1.1.2 := by
      have h : ∀ᵐ z ∂(ω.map Prod.fst).map Prod.fst, T z.1 = z.2 := by
        rw [hω₁, hτ₁]
        exact (ae_map_iff hf.aemeasurable (measurableSet_eq_fun (hT.comp measurable_fst)
          measurable_snd)).mpr (ae_of_all _ fun _ => rfl)
      exact ae_of_ae_map measurable_fst.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h)
    have hb : ∀ᵐ w ∂ω, U w.2 = w.1.2 := by
      have h : ∀ᵐ z ∂ω.map fun z => (z.1.2, z.2), U z.2 = z.1 := by
        rw [hω₂]
        exact (ae_map_iff hg.aemeasurable (measurableSet_eq_fun (hU.comp measurable_snd)
          measurable_fst)).mpr (ae_of_all _ fun _ => rfl)
      exact ae_of_ae_map hj'.aemeasurable h
    rw [Measure.map_map (by fun_prop) hi, ← hτ₂, ← hω₁, Measure.map_map hj measurable_fst]
    refine Measure.map_congr ?_
    filter_upwards [ha, hb] with w h₃ h₄
    simp [h₃, h₄]

/- Close laws of the scaled displacements give a coupling with close clipped displacements. -/
private theorem exists_coupling (k : Fin m) {x y : Fin n → ℝ≥0} {h : ℝ≥0} (hp : 0 < h)
    [IsProbabilityMeasure (stay K k (h, x))] [IsProbabilityMeasure (stay K k (h, y))] {W : ℝ}
    (hW : 0 ≤ W) (hxy : wasserstein 2 (law K k (h, x)) (law K k (h, y)) < ENNReal.ofReal W) :
    ∃ ρ : Measure (State n m × State n m), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = stay K k (h, x) ∧ ρ.map Prod.snd = stay K k (h, y) ∧
      ∫ w, ∑ i, (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y)) ^ 2 ∂ρ ≤
        h * W ^ 2 := by
  have hp' : (0 : ℝ) < h := hp
  rw [wasserstein_eq_iInf two_pos] at hxy
  obtain ⟨π, hxy⟩ := iInf_lt_iff.mp hxy
  obtain ⟨hπ, hxy⟩ := iInf_lt_iff.mp hxy
  obtain ⟨ρ, hρ, h₁, h₂, h₃⟩ := exists_lift (continuous_scaled (m := m) (h, x)).measurable
    (continuous_scaled (m := m) (h, y)).measurable (hπ.1.symm.trans (law_eq k (h, x)))
      (hπ.2.symm.trans (law_eq k (h, y)))
  refine ⟨ρ, hρ, h₁, h₂, ?_⟩
  have h₄ (w : State n m × State n m) :
      edist (scaled (h, x) w.1) (scaled (h, y) w.2) ^ (2 : ℝ) = ENNReal.ofReal
        ((∑ i, (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y)) ^ 2) / h) := by
    rw [eDist_eq_eNorm_sub, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    simp [EuclideanSpace.real_norm_sq_eq, scaled, ← sub_div, div_pow, Finset.sum_div]
  have hc : Continuous fun w : State n m × State n m =>
      (∑ i, (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y)) ^ 2) / h :=
    (continuous_finsetSum _ fun i _ => (((continuous_clip_sub i x).comp continuous_fst).sub
      ((continuous_clip_sub i y).comp continuous_snd)).pow 2).div_const _
  have h₅ : ∫⁻ w, ENNReal.ofReal ((∑ i, (clip i (coords w.1.1 - coords x) -
      clip i (coords w.2.1 - coords y)) ^ 2) / h) ∂ρ ≤ ENNReal.ofReal (W ^ 2) := by
    simp only [← h₄]
    have h₆ : ∫⁻ w, edist (scaled (h, x) w.1) (scaled (h, y) w.2) ^ (2 : ℝ) ∂ρ =
        ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
          ∂(π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) := by
      have hs : Measurable fun w : State n m × State n m =>
          (scaled (h, x) w.1, scaled (h, y) w.2) :=
        (((continuous_scaled (h, x)).comp continuous_fst).prodMk
          ((continuous_scaled (h, y)).comp continuous_snd)).measurable
      rw [← h₃, lintegral_map (measurable_edist.pow_const _) hs]
    rw [h₆]
    have h₇ := ENNReal.rpow_le_rpow hxy.le zero_le_two
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hW zero_le_two, Real.rpow_two] at h₇
  have h₆ : ∫ w, (∑ i, (clip i (coords w.1.1 - coords x) -
      clip i (coords w.2.1 - coords y)) ^ 2) / h ∂ρ ≤ W ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => by positivity)
      hc.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg W) h₅
  rwa [integral_div, div_le_iff₀ hp', mul_comm] at h₆

/- Mean square distance of coupled displacements, through the means of the two laws. -/
private theorem integral_shifted_sq {μ ν : Measure (State n m)}
    {ρ : Measure (State n m × State n m)} [IsProbabilityMeasure ρ] (h₁ : ρ.map Prod.fst = μ)
    (h₂ : ρ.map Prod.snd = ν)
    (x y : Fin n → ℝ≥0) :
    Integrable (fun w : State n m × State n m => ∑ i, ((x i : ℝ) - y i +
      (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y))) ^ 2) ρ ∧
    ∫ w, ∑ i, ((x i : ℝ) - y i +
      (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y))) ^ 2 ∂ρ =
        gap x y + 2 * ∑ i, ((x i : ℝ) - y i) * ((∫ z, clip i (coords z.1 - coords x) ∂μ) -
          ∫ z, clip i (coords z.1 - coords y) ∂ν) +
            ∫ w, ∑ i, (clip i (coords w.1.1 - coords x) -
              clip i (coords w.2.1 - coords y)) ^ 2 ∂ρ := by
  have hu (i : Fin n) : Integrable (fun w : State n m × State n m =>
      clip i (coords w.1.1 - coords x)) ρ :=
    .of_bound ((continuous_clip_sub i x).comp continuous_fst).aestronglyMeasurable 2
      (ae_of_all _ fun w => abs_clip_le i _)
  have hv (i : Fin n) : Integrable (fun w : State n m × State n m =>
      clip i (coords w.2.1 - coords y)) ρ :=
    .of_bound ((continuous_clip_sub i y).comp continuous_snd).aestronglyMeasurable 2
      (ae_of_all _ fun w => abs_clip_le i _)
  have hq : Integrable (fun w : State n m × State n m => ∑ i,
      (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y)) ^ 2) ρ := by
    refine integrable_finsetSum _ fun i _ => .of_bound
      (((continuous_clip_sub i x).comp continuous_fst).sub
        ((continuous_clip_sub i y).comp continuous_snd) |>.pow 2).aestronglyMeasurable 16
          (ae_of_all _ fun w => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    have h₃ := abs_sub (clip i (coords w.1.1 - coords x)) (clip i (coords w.2.1 - coords y))
    have h₄ := abs_clip_le i (coords w.1.1 - coords x)
    have h₅ := abs_clip_le i (coords w.2.1 - coords y)
    nlinarith [abs_nonneg (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y))]
  have hw (i : Fin n) : Integrable (fun w : State n m × State n m => ((x i : ℝ) - y i) *
      (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y))) ρ :=
    ((hu i).sub (hv i)).const_mul _
  have hl : Integrable (fun w : State n m × State n m => ∑ i, ((x i : ℝ) - y i) *
      (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y))) ρ :=
    integrable_finsetSum _ fun i _ => hw i
  have he (w : State n m × State n m) : ∑ i, ((x i : ℝ) - y i +
      (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y))) ^ 2 =
        gap x y + 2 * ∑ i, ((x i : ℝ) - y i) *
          (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y)) +
            ∑ i, (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y)) ^ 2 := by
    rw [gap, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [he]
  have h₃ : Integrable (fun w : State n m × State n m => gap x y + 2 * ∑ i, ((x i : ℝ) - y i) *
      (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y))) ρ :=
    (integrable_const _).add (hl.const_mul 2)
  refine ⟨h₃.add hq, ?_⟩
  rw [integral_add h₃ hq, integral_add (integrable_const _) (hl.const_mul 2), integral_const_mul,
    integral_finsetSum _ fun i _ => hw i]
  simp only [integral_const, probReal_univ, one_smul]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_sub (hu i) (hv i), ← h₁, ← h₂,
    integral_map measurable_fst.aemeasurable (continuous_clip_sub i x).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (continuous_clip_sub i y).aestronglyMeasurable]

/- A density times a locally Lipschitz function is Lipschitz on compact sets. -/
private theorem exists_lipschitz_bound (hM : IsCompact M) {f : (Fin n → ℝ≥0) → ℝ}
    (hf : LocallyLipschitz f) (i : Fin n) :
    ∃ L : ℝ, ∀ x ∈ M, ∀ y ∈ M, |(x i : ℝ) * f x - y i * f y| ≤ L * dist x y := by
  obtain ⟨L, hL⟩ := (hf.locallyLipschitzOn (s := M)).exists_lipschitzOnWith_of_compact hM
  obtain ⟨B, hB⟩ := hM.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨R, hR⟩ := hM.exists_bound_of_continuousOn
    (f := fun x : Fin n → ℝ≥0 => (x i : ℝ)) (by fun_prop)
  refine ⟨B + R * L, fun x hx y hy => ?_⟩
  have h₁ : |(x i : ℝ) - y i| ≤ dist x y := dist_le_pi_dist x y i
  have h₂ : |f x - f y| ≤ L * dist x y := hL.dist_le_mul x hx y hy
  have h₃ := hB x hx
  have h₄ := hR y hy
  rw [Real.norm_eq_abs] at h₃ h₄
  calc |(x i : ℝ) * f x - y i * f y| = |((x i : ℝ) - y i) * f x + y i * (f x - f y)| := by
        congr 1
        ring
    _ ≤ |(x i : ℝ) - y i| * |f x| + |(y i : ℝ)| * |f x - f y| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ dist x y * B + R * (L * dist x y) := by
        have := (abs_nonneg _).trans h₄
        gcongr
    _ = _ := by ring

/- Given that the mode at time `h` is the starting mode, the probability that the densities at that
time are at distance at least one from the start is of smaller order than `h`. -/
theorem tendsto_stay_far (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) (k : Fin m) :
    Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (stay K k p).real {z | 1 ≤ dist z.1 p.2} / p.1) (short M) (𝓝 0) := by
  have h₁ := (tendsto_far hd hK hM k one_pos).div (tendsto_stay_mass hd hK hM k) one_ne_zero
  rw [zero_div] at h₁
  refine squeeze_zero (fun _ => by positivity) (fun p => ?_) h₁
  have := hK.markov p.1
  have hS : MeasurableSet {z : State n m | 1 ≤ dist z.1 p.2} :=
    measurableSet_le measurable_const (measurable_fst.dist measurable_const)
  rw [← integral_indicator_one hS, integral_stay, div_right_comm]
  have h₂ : ∫ z, only k z.2 * {z : State n m | 1 ≤ dist z.1 p.2}.indicator 1 z ∂K p.1 (p.2, k) ≤
      (K p.1 (p.2, k)).real {z | 1 ≤ dist z.1 p.2} := by
    rw [← integral_indicator_one hS]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_)
      ((integrable_const (1 : ℝ)).indicator hS) (ae_of_all _ fun z => ?_)
    · dsimp only [only, Pi.zero_apply]
      split_ifs
      · exact mul_nonneg zero_le_one (indicator_nonneg (fun _ _ => zero_le_one) _)
      · simp
    · dsimp only [only]
      split_ifs
      · exact (one_mul _).le
      · rw [zero_mul]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
  simp only [Pi.div_apply]
  gcongr

/- One Lipschitz constant for the drifts and the amplitudes in all modes. -/
theorem exists_lipschitz_const (hd : Regular d) (hM : IsCompact M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ M, ∀ y ∈ M, ∀ (i : Fin n) (k : Fin m),
      |(x i : ℝ) * d.f i (x, k) - y i * d.f i (y, k)| ≤ L * dist x y ∧
        |amplitude d k x i - amplitude d k y i| ≤ L * dist x y := by
  choose A hA using fun q : Fin n × Fin m => exists_lipschitz_bound hM (hd.drift q.1 q.2) q.1
  choose B hB using fun q : Fin n × Fin m => exists_lipschitz_bound hM (hd.noise q.1 q.2) q.1
  obtain ⟨A', hA'⟩ := Finite.exists_le A
  obtain ⟨B', hB'⟩ := Finite.exists_le B
  refine ⟨max 0 (max A' B'), le_max_left _ _, fun x hx y hy i k => ⟨?_, ?_⟩⟩
  · refine (hA (i, k) x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact (hA' _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine (hB (i, k) x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact (hB' _).trans ((le_max_right _ _).trans (le_max_right _ _))

/- The estimate for one pair of starts, given closeness of the two laws to their Gaussian limits,
their means and their tails. -/
theorem coupling_of_bounds (k : Fin m) {x y : Fin n → ℝ≥0} {h : ℝ≥0} (hp : 0 < h)
    [IsProbabilityMeasure (stay K k (h, x))] [IsProbabilityMeasure (stay K k (h, y))]
    {δ e L S r : ℝ} (hδ : 0 < δ) (hL₀ : 0 ≤ L) (hS₀ : 0 ≤ S)
    (hS : ∑ i, (d.Γ.transpose * d.Γ) i i = S)
    (hL : ∀ i, |(x i : ℝ) * d.f i (x, k) - y i * d.f i (y, k)| ≤ L * dist x y ∧
      |amplitude d k x i - amplitude d k y i| ≤ L * dist x y)
    (hx : wasserstein 2 (law K k (h, x)) (gauss d.Γ (amplitude d k x)) < ENNReal.ofReal δ)
    (hy : wasserstein 2 (law K k (h, y)) (gauss d.Γ (amplitude d k y)) < ENNReal.ofReal δ)
    (mx : ∀ i, |(∫ z, clip i (coords z.1 - coords x) ∂stay K k (h, x)) / h -
      x i * d.f i (x, k)| ≤ e)
    (my : ∀ i, |(∫ z, clip i (coords z.1 - coords y) ∂stay K k (h, y)) / h -
      y i * d.f i (y, k)| ≤ e)
    (tx : (stay K k (h, x)).real {z | 1 ≤ dist z.1 x} ≤ r)
    (ty : (stay K k (h, y)).real {z | 1 ≤ dist z.1 y} ≤ r) :
    ∃ (ρ : Measure (State n m × State n m)) (G : Set (State n m × State n m)),
      IsProbabilityMeasure ρ ∧ MeasurableSet G ∧
      ρ.map Prod.fst = stay K k (h, x) ∧ ρ.map Prod.snd = stay K k (h, y) ∧
      ρ.real Gᶜ ≤ 2 * r ∧ IntegrableOn (fun w => gap w.1.1 w.2.1) G ρ ∧
      (∫ w in G, gap w.1.1 w.2.1 ∂ρ) ≤ (1 + (2 * n * L + 2 * L ^ 2 * S) * h) * gap x y +
        (4 * n * dist x y * e + 18 * δ ^ 2) * h := by
  have hp' : (0 : ℝ) < h := hp
  let q : ℝ := ∑ i, (amplitude d k x i - amplitude d k y i) ^ 2 * (d.Γ.transpose * d.Γ) i i
  have hσ (i : Fin n) : 0 ≤ (d.Γ.transpose * d.Γ) i i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hq₀ : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hσ i)
  have hq : q ≤ L ^ 2 * S * gap x y := by
    calc q ≤ ∑ i, (L * dist x y) ^ 2 * (d.Γ.transpose * d.Γ) i i := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hσ i)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hL i).2 2
      _ = L ^ 2 * S * dist x y ^ 2 := by rw [← Finset.mul_sum, hS]; ring
      _ ≤ _ := by
          gcongr
          exact dist_sq_le_gap x y
  have hW : wasserstein 2 (law K k (h, x)) (law K k (h, y)) < ENNReal.ofReal (3 * δ + √q) := by
    have h₁ := (wasserstein_triangle one_le_two (law K k (h, x)) (gauss d.Γ (amplitude d k x))
      (law K k (h, y))).trans (add_le_add_right (wasserstein_triangle one_le_two
        (gauss d.Γ (amplitude d k x)) (gauss d.Γ (amplitude d k y)) (law K k (h, y))) _)
    have h₂ : wasserstein 2 (gauss d.Γ (amplitude d k x)) (gauss d.Γ (amplitude d k y)) ≤
        ENNReal.ofReal √q := wasserstein_gauss _ _ _
    rw [wasserstein_comm 2 (gauss d.Γ (amplitude d k y))] at h₁
    refine h₁.trans_lt ?_
    calc _ ≤ ENNReal.ofReal δ + (ENNReal.ofReal √q + ENNReal.ofReal δ) := by gcongr
      _ = ENNReal.ofReal (2 * δ + √q) := by
          rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) hδ.le, ← ENNReal.ofReal_add hδ.le
            (by positivity)]
          congr 1
          ring
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨ρ, hρ, h₁, h₂, h₃⟩ := exists_coupling k hp (by positivity) hW
  obtain ⟨hi, h₄⟩ := integral_shifted_sq h₁ h₂ x y
  have m₁ : MeasurableSet {z : State n m | dist z.1 x < 1} :=
    measurableSet_lt (measurable_fst.dist measurable_const) measurable_const
  have m₂ : MeasurableSet {z : State n m | dist z.1 y < 1} :=
    measurableSet_lt (measurable_fst.dist measurable_const) measurable_const
  have hG : MeasurableSet ({z : State n m | dist z.1 x < 1} ×ˢ {z : State n m | dist z.1 y < 1}) :=
    m₁.prod m₂
  have he' : EqOn (fun w : State n m × State n m => gap w.1.1 w.2.1) (fun w => ∑ i, ((x i : ℝ) -
      y i + (clip i (coords w.1.1 - coords x) - clip i (coords w.2.1 - coords y))) ^ 2)
        ({z : State n m | dist z.1 x < 1} ×ˢ {z : State n m | dist z.1 y < 1}) := by
    rintro w ⟨hw₁, hw₂⟩
    have c₁ (i : Fin n) : clip i (coords w.1.1 - coords x) = (w.1.1 i : ℝ) - x i :=
      clip_eq (by rw [dist_eq_norm_coords]; exact (hw₁ : _ < _).le)
    have c₂ (i : Fin n) : clip i (coords w.2.1 - coords y) = (w.2.1 i : ℝ) - y i :=
      clip_eq (by rw [dist_eq_norm_coords]; exact (hw₂ : _ < _).le)
    simp only [gap, c₁, c₂]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨ρ, _, hρ, hG, h₁, h₂, ?_, ?_, ?_⟩
  · have hsub : ({z : State n m | dist z.1 x < 1} ×ˢ {z : State n m | dist z.1 y < 1})ᶜ ⊆
        Prod.fst ⁻¹' {z : State n m | 1 ≤ dist z.1 x} ∪
          Prod.snd ⁻¹' {z : State n m | 1 ≤ dist z.1 y} := by
      intro w hw
      by_contra hc
      simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_le] at hc
      exact hw ⟨hc.1, hc.2⟩
    have n₁ : MeasurableSet {z : State n m | 1 ≤ dist z.1 x} :=
      measurableSet_le measurable_const (measurable_fst.dist measurable_const)
    have n₂ : MeasurableSet {z : State n m | 1 ≤ dist z.1 y} :=
      measurableSet_le measurable_const (measurable_fst.dist measurable_const)
    rw [← h₁, map_measureReal_apply measurable_fst n₁] at tx
    rw [← h₂, map_measureReal_apply measurable_snd n₂] at ty
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 2 * r := by linarith
  · exact (hi.integrableOn).congr_fun he'.symm hG
  · rw [setIntegral_congr_fun hG he']
    refine (setIntegral_le_integral hi (ae_of_all _ fun w =>
      Finset.sum_nonneg fun i _ => sq_nonneg _)).trans ?_
    rw [h₄]
    have g₀ : 0 ≤ gap x y := (sq_nonneg _).trans (dist_sq_le_gap x y)
    have a₁ : (3 * δ + √q) ^ 2 ≤ 18 * δ ^ 2 + 2 * (L ^ 2 * S * gap x y) := by
      nlinarith [sq_nonneg (3 * δ - √q), Real.sq_sqrt hq₀]
    have a₂ (i : Fin n) : ((x i : ℝ) - y i) * ((∫ z, clip i (coords z.1 - coords x)
        ∂stay K k (h, x)) - ∫ z, clip i (coords z.1 - coords y) ∂stay K k (h, y)) ≤
          h * (2 * dist x y * e + L * gap x y) := by
      have b₁ := mx i
      have b₂ := my i
      have b₃ := (hL i).1
      have b₄ : |(x i : ℝ) - y i| ≤ dist x y := dist_le_pi_dist x y i
      set u := ∫ z, clip i (coords z.1 - coords x) ∂stay K k (h, x)
      set v := ∫ z, clip i (coords z.1 - coords y) ∂stay K k (h, y)
      have b₅ : |u - v| ≤ h * (2 * e + L * dist x y) := by
        have : u - v = h * ((u / h - x i * d.f i (x, k)) - (v / h - y i * d.f i (y, k)) +
            (x i * d.f i (x, k) - y i * d.f i (y, k))) := by
          field_simp
          ring
        rw [this, abs_mul, abs_of_pos hp']
        gcongr
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) b₃)
        linarith
      calc _ ≤ |((x i : ℝ) - y i) * (u - v)| := le_abs_self _
        _ = |(x i : ℝ) - y i| * |u - v| := abs_mul _ _
        _ ≤ dist x y * (h * (2 * e + L * dist x y)) := by gcongr
        _ = h * (2 * dist x y * e + L * dist x y ^ 2) := by ring
        _ ≤ _ := by
            gcongr
            exact dist_sq_le_gap x y
    have a₃ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => a₂ i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a₃
    have a₄ := h₃.trans (mul_le_mul_of_nonneg_left a₁ hp'.le)
    calc _ ≤ gap x y + 2 * (n * (h * (2 * dist x y * e + L * gap x y))) +
          h * (18 * δ ^ 2 + 2 * (L ^ 2 * S * gap x y)) := by gcongr
      _ = _ := by ring

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime
