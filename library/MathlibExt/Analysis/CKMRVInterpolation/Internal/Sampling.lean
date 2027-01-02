/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.GaussianSamples
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import MathlibExt.Analysis.CKMRVInterpolation.Internal.RadialDensity

/-!
# The sampling map on radial Schwartz functions

Let `(k, n₀)` be `(4, 1)` or `(12, 2)`. A radial Schwartz function in dimension `2 k` whose samples
at the radii `√(2n)`, `n ≥ n₀`, vanish is zero, and every rapidly decreasing family is the family of
samples of a radial Schwartz function. The first statement follows from the bounds of the seminorms
of Gaussian sums by their samples, since these sums are dense in the radial Schwartz functions. For
the second one, the samples of Gaussian sums approximate the family with every polynomial weight,
and the successive differences of suitable approximations form a convergent series of Schwartz
functions.
-/

open UpperHalfPlane Filter Topology
open scoped Real SchwartzMap ContDiff ComplexConjugate

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

/-! ### Convergent series of Schwartz functions -/

section Series

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma exists_schwartz_tsum {h : ℕ → 𝓢(V, ℂ)}
    (hs : ∀ a b, Summable fun l ↦ SchwartzMap.seminorm ℝ a b (h l)) :
    ∃ f : 𝓢(V, ℂ), (∀ x, f x = ∑' l, h l x) ∧ ∀ a b,
      SchwartzMap.seminorm ℝ a b f ≤ ∑' l, SchwartzMap.seminorm ℝ a b (h l) := by
  have hb : ∀ (b l : ℕ) (x : V), ‖iteratedFDeriv ℝ b (h l) x‖ ≤
      SchwartzMap.seminorm ℝ 0 b (h l) := fun b l x ↦ (h l).norm_iteratedFDeriv_le_seminorm ℝ b x
  have hc : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (h l) := fun l ↦ (h l).smooth ⊤
  have hder : ∀ (b : ℕ) (x : V), iteratedFDeriv ℝ b (fun x ↦ ∑' l, h l x) x =
      ∑' l, iteratedFDeriv ℝ b (h l) x := fun b x ↦
    iteratedFDeriv_tsum_apply hc (fun b _ ↦ hs 0 b) (fun b l x _ ↦ hb b l x) (mod_cast le_top) x
  have hsum : ∀ (b : ℕ) (x : V), Summable fun l ↦ ‖iteratedFDeriv ℝ b (h l) x‖ := fun b x ↦
    Summable.of_nonneg_of_le (fun l ↦ norm_nonneg _) (fun l ↦ hb b l x) (hs 0 b)
  have hdec : ∀ a b (x : V), ‖x‖ ^ a * ‖iteratedFDeriv ℝ b (fun x ↦ ∑' l, h l x) x‖ ≤
      ∑' l, SchwartzMap.seminorm ℝ a b (h l) := by
    intro a b x
    rw [hder]
    calc _ ≤ ‖x‖ ^ a * ∑' l, ‖iteratedFDeriv ℝ b (h l) x‖ := by
          gcongr
          exact norm_tsum_le_tsum_norm (hsum b x)
      _ = ∑' l, ‖x‖ ^ a * ‖iteratedFDeriv ℝ b (h l) x‖ := tsum_mul_left.symm
      _ ≤ _ := Summable.tsum_le_tsum (fun l ↦ (h l).le_seminorm ℝ a b x)
          ((hsum b x).mul_left _) (hs a b)
  let f : 𝓢(V, ℂ) :=
    { toFun := fun x ↦ ∑' l, h l x
      smooth' := contDiff_tsum hc (fun b _ ↦ hs 0 b) fun b l x _ ↦ hb b l x
      decay' := fun a b ↦ ⟨_, hdec a b⟩ }
  exact ⟨f, fun x ↦ rfl, fun a b ↦ f.seminorm_le_bound ℝ a b
    (tsum_nonneg fun l ↦ apply_nonneg _ _) (hdec a b)⟩

private lemma exists_tendsto_of_summable {h : ℕ → 𝓢(V, ℂ)}
    (hs : ∀ a b, Summable fun l ↦ SchwartzMap.seminorm ℝ a b (h l)) :
    ∃ f : 𝓢(V, ℂ), Tendsto (fun N ↦ ∑ l ∈ Finset.range N, h l) atTop (𝓝 f) := by
  obtain ⟨f, hf, -⟩ := exists_schwartz_tsum hs
  refine ⟨f, ?_⟩
  rw [(schwartz_withSeminorms ℝ V ℂ).tendsto_nhds]
  rintro ⟨a, b⟩ η hη
  have h1 := tendsto_sum_nat_add fun l ↦ SchwartzMap.seminorm ℝ a b (h l)
  filter_upwards [h1.eventually_lt_const hη] with N hN
  refine lt_of_le_of_lt ?_ hN
  obtain ⟨g, hg, hgb⟩ := exists_schwartz_tsum (h := fun l ↦ h (l + N))
    fun a b ↦ (summable_nat_add_iff N).mpr (hs a b)
  have h2 : f - ∑ l ∈ Finset.range N, h l = g := by
    ext x
    have h3 : Summable fun l ↦ h l x :=
      Summable.of_norm_bounded (hs 0 0) fun l ↦ (h l).norm_le_seminorm ℝ x
    rw [sub_apply, sum_apply, hf, hg, ← h3.sum_add_tsum_nat_add N,
      add_sub_cancel_left]
  rw [map_sub_rev, h2]
  exact hgb a b

end Series

/-! ### Density of the samples of Gaussian sums -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k n₀ : ℕ}

private lemma one_le_of_isPair (hk : IsPair k n₀) : 1 ≤ n₀ := by
  rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num

private lemma four_dvd_of_isPair (hk : IsPair k n₀) : 4 ∣ k := by
  rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

-- The samples of a Schwartz function along a unit vector `e` decrease rapidly.
public theorem exists_samp_bound (hk : IsPair k n₀) {e : V} (he : ‖e‖ = 1) (f : 𝓢(V, ℂ)) (m : ℕ) :
    ∃ C : ℝ, ∀ j : Set.Ici n₀ × Fin 4, (((j.1 : ℕ) : ℝ) + 1) ^ m * ‖samp e f j‖ ≤ C := by
  refine ⟨∑ i, SchwartzMap.seminorm ℝ (2 * m) 0 (smpMap e i f), fun j ↦ ?_⟩
  refine (samp_le (one_le_of_isPair hk) he m f j).trans ?_
  exact Finset.single_le_sum (f := fun i ↦ SchwartzMap.seminorm ℝ (2 * m) 0 (smpMap e i f))
    (fun i _ ↦ apply_nonneg _ _) (Finset.mem_univ j.2)

private lemma smp_add (c c' : ℍ →₀ ℂ) (j : Set.Ici n₀ × Fin 4) :
    smp k (c + c') j = smp k c j + smp k c' j :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

private lemma smp_sub (c c' : ℍ →₀ ℂ) (j : Set.Ici n₀ × Fin 4) :
    smp k (c - c') j = smp k c j - smp k c' j :=
  Finsupp.sum_sub_index fun _ _ _ ↦ sub_mul _ _ _

private lemma smp_smul (a : ℂ) (c : ℍ →₀ ℂ) (j : Set.Ici n₀ × Fin 4) :
    smp k (a • c) j = a * smp k c j := by
  rw [smp, smp, Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [smul_eq_mul, mul_assoc]

private lemma memℓp_of_bound {M : ℕ} {x : Set.Ici n₀ × Fin 4 → ℂ} {C : ℝ}
    (h : ∀ j, (((j.1 : ℕ) : ℝ) + 1) ^ (M + 1) * ‖x j‖ ≤ C) :
    Memℓp (fun j ↦ ((((j.1 : ℕ) : ℝ) + 1) ^ M : ℝ) * x j : Set.Ici n₀ × Fin 4 → ℂ) 2 := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    ((summable_index n₀).mul_left (C ^ 2))
  have hn : 0 < ((j.1 : ℕ) : ℝ) + 1 := by positivity
  have h1 : (((j.1 : ℕ) : ℝ) + 1) ^ M * ‖x j‖ ≤ C * (((j.1 : ℕ) : ℝ) + 1)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hn]
    calc _ = (((j.1 : ℕ) : ℝ) + 1) ^ (M + 1) * ‖x j‖ := by ring
      _ ≤ C := h j
  rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (C * (((j.1 : ℕ) : ℝ) + 1)⁻¹) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, inv_pow]

private lemma exists_smp_near (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hk : IsPair k n₀)
    (hV : Module.finrank ℝ V = 2 * k) {e : V} (he : ‖e‖ = 1) {s : Set.Ici n₀ × Fin 4 → ℂ}
    (hs : ∀ m : ℕ, ∃ C : ℝ, ∀ j, (((j.1 : ℕ) : ℝ) + 1) ^ m * ‖s j‖ ≤ C) (M : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ c : ℍ →₀ ℂ, ∀ j, (((j.1 : ℕ) : ℝ) + 1) ^ M * ‖smp k c j - s j‖ ≤ δ := by
  have hmem : ∀ c : ℍ →₀ ℂ,
      Memℓp (fun j ↦ ((((j.1 : ℕ) : ℝ) + 1) ^ M : ℝ) * smp k c j : Set.Ici n₀ × Fin 4 → ℂ) 2 := by
    intro c
    obtain ⟨C, hC⟩ := exists_samp_bound hk he (gsum V c) (M + 1)
    exact memℓp_of_bound (C := C) fun j ↦ by
      rw [← samp_gsum hV (four_dvd_of_isPair hk) he]; exact hC j
  let Φ : (ℍ →₀ ℂ) →ₗ[ℂ] lp (fun _ : Set.Ici n₀ × Fin 4 ↦ ℂ) 2 :=
    { toFun := fun c ↦ ⟨_, hmem c⟩
      map_add' := fun c c' ↦ by
        ext j
        change _ * smp k (c + c') j = _ * smp k c j + _ * smp k c' j
        rw [smp_add, mul_add]
      map_smul' := fun a c ↦ by
        ext j
        change _ * smp k (a • c) j = a * (_ * smp k c j)
        rw [smp_smul]; ring }
  have hΦ : ∀ c j, Φ c j = ((((j.1 : ℕ) : ℝ) + 1) ^ M : ℝ) * smp k c j := fun _ _ ↦ rfl
  have hw : ∀ j : Set.Ici n₀ × Fin 4, 0 < (((j.1 : ℕ) : ℝ) + 1) ^ M := fun j ↦ by positivity
  have hdense : (LinearMap.range Φ).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    have h1 : ∀ z, HasSum (fun j ↦ ((((j.1 : ℕ) : ℝ) + 1) ^ M : ℝ) * conj (y j) * gs k z j) 0 := by
      intro z
      have h2 := lp.hasSum_inner (𝕜 := ℂ) (Φ (Finsupp.single z 1)) y
      rw [hy _ ⟨_, rfl⟩] at h2
      have h3 := h2.star
      rw [star_zero] at h3
      refine h3.congr_fun fun j ↦ ?_
      have h4 : smp k (Finsupp.single z 1) j = gs k z j := by
        rw [smp, Finsupp.sum_single_index (zero_mul _), one_mul]
      rw [hΦ, h4, RCLike.inner_apply]
      simp only [star_mul', RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      ring
    have h2 := eq_zero_of_interpolation hk (C := ‖y‖) (m := M) (fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j).le, RCLike.norm_conj, mul_comm]
      gcongr
      exact lp.norm_apply_le_norm two_ne_zero y j) h1
    ext j
    have h3 := (mul_eq_zero.mp (h2 j)).resolve_left (Complex.ofReal_ne_zero.mpr (hw j).ne')
    exact (map_eq_zero _).mp h3
  obtain ⟨C, hC⟩ := hs (M + 1)
  let x : lp (fun _ : Set.Ici n₀ × Fin 4 ↦ ℂ) 2 := ⟨_, memℓp_of_bound (M := M) hC⟩
  have hx : x ∈ closure (LinearMap.range Φ : Set (lp (fun _ : Set.Ici n₀ × Fin 4 ↦ ℂ) 2)) := by
    rw [← Submodule.topologicalClosure_coe, hdense]; trivial
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp hx δ hδ
  refine ⟨c, fun j ↦ ?_⟩
  have h1 := lp.norm_apply_le_norm two_ne_zero (Φ c - x) j
  rw [← dist_eq_norm, dist_comm] at h1
  have h2 : (Φ c - x) j = ((((j.1 : ℕ) : ℝ) + 1) ^ M : ℝ) * (smp k c j - s j) := by
    rw [mul_sub]; rfl
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j).le] at h1
  exact h1.trans hc.le

/-! ### The sampling map -/

-- Let `(k, n₀)` be `(4, 1)` or `(12, 2)`. A radial Schwartz function in dimension `2 k` whose
-- samples vanish is zero.
public theorem eq_zero_of_samp_eq_zero (hk : IsPair k n₀) (hV : Module.finrank ℝ V = 2 * k) {e : V}
    (he : ‖e‖ = 1) {f : 𝓢(V, ℂ)} (hf : ∀ x y : V, ‖x‖ = ‖y‖ → f x = f y)
    (h : ∀ j : Set.Ici n₀ × Fin 4, samp e f j = 0) : f = 0 := by
  obtain ⟨C, hC, M, hCM⟩ := exists_seminorm_le V hk 0 0
  ext x
  set Z : Set 𝓢(V, ℂ) := {g | SchwartzMap.seminorm ℝ 0 0 g ≤
    C * ∑ i, SchwartzMap.seminorm ℝ (2 * M) 0 (smpMap e i (g - f))} with hZ
  have hZc : IsClosed Z := by
    refine isClosed_le ((schwartz_withSeminorms ℝ V ℂ).continuous_seminorm (0, 0)) ?_
    refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
    exact (continuous_seminorm_smpMap e i (2 * M) 0).comp (continuous_id.sub continuous_const)
  have hsub : Set.range (gsum V) ⊆ Z := by
    rintro _ ⟨c, rfl⟩
    refine hCM c _ fun j ↦ ?_
    have h1 : smp k c j = samp e (gsum V c - f) j := by
      rw [samp_sub, h, sub_zero, samp_gsum hV (four_dvd_of_isPair hk) he]
    rw [h1]
    refine (samp_le (one_le_of_isPair hk) he M _ j).trans ?_
    exact Finset.single_le_sum
      (f := fun i ↦ SchwartzMap.seminorm ℝ (2 * M) 0 (smpMap e i (gsum V c - f)))
      (fun i _ ↦ apply_nonneg _ _) (Finset.mem_univ j.2)
  have h1 : f ∈ Z :=
    closure_minimal ((Set.image_subset_range _ _).trans hsub) hZc (mem_closure_gsum he hf)
  have h2 : SchwartzMap.seminorm ℝ 0 0 f ≤ 0 := by
    have h3 : f ∈ Z := h1
    rw [hZ, Set.mem_ofPred_eq, sub_self] at h3
    simpa using h3
  have h3 := (f.norm_le_seminorm ℝ x).trans h2
  simpa using h3

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma continuous_apply_schwartz (x : V) : Continuous fun f : 𝓢(V, ℂ) ↦ f x :=
  ((BoundedContinuousFunction.evalCLM ℂ x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ)).continuous

-- Let `(k, n₀)` be `(4, 1)` or `(12, 2)`. Every rapidly decreasing family is the family of samples
-- of a radial Schwartz function in dimension `2 k`.
public theorem exists_samp_eq (hk : IsPair k n₀) (hV : Module.finrank ℝ V = 2 * k) {e : V}
    (he : ‖e‖ = 1) {s : Set.Ici n₀ × Fin 4 → ℂ}
    (hs : ∀ m : ℕ, ∃ C : ℝ, ∀ j, (((j.1 : ℕ) : ℝ) + 1) ^ m * ‖s j‖ ≤ C) :
    ∃ f : 𝓢(V, ℂ), (∀ x y : V, ‖x‖ = ‖y‖ → f x = f y) ∧ ∀ j, samp e f j = s j := by
  choose c hc using fun l : ℕ ↦ exists_smp_near V hk hV he hs l (δ := (1 / 2) ^ l) (by positivity)
  have hsumm : ∀ a b, Summable fun l ↦
      SchwartzMap.seminorm ℝ a b (gsum V (c (l + 1)) - gsum V (c l)) := by
    intro a b
    obtain ⟨C, hC, M, hCM⟩ := exists_seminorm_le V hk a b
    rw [← summable_nat_add_iff M]
    have hg : Summable fun l : ℕ ↦ C * (2 * (1 / 2 : ℝ) ^ (l + M)) :=
      (((summable_nat_add_iff M).mpr summable_geometric_two).mul_left 2).mul_left C
    refine Summable.of_nonneg_of_le (fun l ↦ apply_nonneg _ _) (fun l ↦ ?_) hg
    rw [← gsum_sub]
    refine hCM _ _ fun j ↦ ?_
    have hj : (1 : ℝ) ≤ ((j.1 : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ ((j.1 : ℕ) : ℝ) := by positivity
      linarith
    have h1 := hc (l + M + 1) j
    have h2 := hc (l + M) j
    have h3 : (((j.1 : ℕ) : ℝ) + 1) ^ M ≤ (((j.1 : ℕ) : ℝ) + 1) ^ (l + M + 1) :=
      pow_le_pow_right₀ hj (by omega)
    have h4 : (((j.1 : ℕ) : ℝ) + 1) ^ M ≤ (((j.1 : ℕ) : ℝ) + 1) ^ (l + M) :=
      pow_le_pow_right₀ hj (by omega)
    have h5 : smp k (c (l + M + 1) - c (l + M)) j =
        (smp k (c (l + M + 1)) j - s j) - (smp k (c (l + M)) j - s j) := by rw [smp_sub]; ring
    rw [h5]
    calc _ ≤ (((j.1 : ℕ) : ℝ) + 1) ^ M * ‖smp k (c (l + M + 1)) j - s j‖ +
          (((j.1 : ℕ) : ℝ) + 1) ^ M * ‖smp k (c (l + M)) j - s j‖ := by
          rw [← mul_add]
          gcongr
          exact norm_sub_le _ _
      _ ≤ (1 / 2 : ℝ) ^ (l + M + 1) + (1 / 2 : ℝ) ^ (l + M) := by
          refine add_le_add (le_trans ?_ h1) (le_trans ?_ h2) <;> gcongr
      _ ≤ _ := by
          rw [pow_succ]
          have : 0 < (1 / 2 : ℝ) ^ (l + M) := by positivity
          linarith
  obtain ⟨f, hf⟩ := exists_tendsto_of_summable hsumm
  have hlim : Tendsto (fun N ↦ gsum V (c N)) atTop (𝓝 (f + gsum V (c 0))) := by
    refine (hf.add_const (gsum V (c 0))).congr fun N ↦ ?_
    rw [Finset.sum_range_sub fun l ↦ gsum V (c l), sub_add_cancel]
  refine ⟨f + gsum V (c 0), fun x y hxy ↦ ?_, fun j ↦ ?_⟩
  · have h1 := ((continuous_apply_schwartz x).tendsto _).comp hlim
    have h2 := ((continuous_apply_schwartz y).tendsto _).comp hlim
    refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
    simp only [Function.comp_apply, gsum_apply, hxy]
  · have h1 : Tendsto (fun N ↦ samp e (gsum V (c N)) j) atTop (𝓝 (samp e (f + gsum V (c 0)) j)) :=
      (((continuous_apply_schwartz _).comp (smpMap e j.2).continuous).tendsto _).comp hlim
    refine tendsto_nhds_unique h1 ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [samp_gsum hV (four_dvd_of_isPair hk) he]
    have hj : (1 : ℝ) ≤ (((j.1 : ℕ) : ℝ) + 1) ^ N := one_le_pow₀ (by
      have : (0 : ℝ) ≤ ((j.1 : ℕ) : ℝ) := by positivity
      linarith)
    exact (le_mul_of_one_le_left (norm_nonneg _) hj).trans (hc N j)

end MathlibExt.Analysis.CKMRVInterpolation.Internal
