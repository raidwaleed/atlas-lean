/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.Holomorphic
public import MathlibExt.NumberTheory.ModularForms.CuspFormConj
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.ModularForms.CuspTiles
import MathlibExt.NumberTheory.ModularForms.QCoeffExt

/-!
# Fourier expansions at the cusp

Uniform estimates for moderate families of one-periodic holomorphic functions: the coefficients of
the expansions in `q` grow at most polynomially, and the vanishing of the first coefficients gives
exponential decay at the cusp.
-/

open UpperHalfPlane ModularGroup Filter Topology
open scoped Real

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- One-periodic holomorphic functions which are bounded at the cusp.
structure PerHol (f : ℍ → ℂ) : Prop where
  per : ∀ z, f (T • z) = f z
  hol : Hol f
  bdd : IsBoundedAtImInfty f

-- The coefficients of the expansion in `q` of a one-periodic function: another notation for
-- `ModularFormClass.qCoeff`, with the arguments in the opposite order.
noncomputable abbrev qc (n : ℕ) (f : ℍ → ℂ) : ℂ := ModularFormClass.qCoeff f n

-- The variable `q`: another notation for `Function.Periodic.qParam 1` on the upper half-plane.
noncomputable abbrev qq (z : ℍ) : ℂ := Function.Periodic.qParam 1 z

end

public section

-- The variable `q` is `exp(2 π i z)`.
lemma qq_eq (z : ℍ) : qq z = Complex.exp (2 * π * Complex.I * z) := by
  simp [qq, Function.Periodic.qParam]

-- The absolute value of `q` is `exp(-2 π Im z)`.
lemma norm_qq (z : ℍ) : ‖qq z‖ = Real.exp (-2 * π * z.im) := by
  rw [qq, Function.Periodic.norm_qParam, div_one]; rfl

section

variable {f g : ℍ → ℂ}

private lemma periodic_of_T (h : ∀ z, f (T • z) = f z) :
    Function.Periodic (f ∘ ofComplex) (1 : ℝ) :=
  UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by rw [← modular_T_smul]; exact h z

-- A one-periodic holomorphic function which is `O(q^(-1/2))` is bounded at the cusp.
private lemma perHol_of_exp_bound (hper : ∀ z, f (T • z) = f z) (hf : Hol f) {C : ℝ}
    (hb : ∀ z : ℍ, 1 ≤ z.im → ‖f z‖ ≤ C * Real.exp (π * z.im)) : PerHol f := by
  have hP := periodic_of_T hper
  set F := cuspFunction 1 f with hF
  have hd : ∀ᶠ q in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F q := by
    refine Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero one_pos hP ?_
    have h1 : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
      tendsto_comap.eventually (eventually_gt_atTop 0)
    filter_upwards [h1] with z hz
    exact (hf z hz).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hC : 0 ≤ C := by
    by_contra h
    push Not at h
    have h1 := hb ⟨Complex.I, by simp⟩ (by change (1 : ℝ) ≤ Complex.I.im; simp)
    have h2 := mul_neg_of_neg_of_pos h (Real.exp_pos (π * (⟨Complex.I, by simp⟩ : ℍ).im))
    linarith [norm_nonneg (f ⟨Complex.I, by simp⟩)]
  -- the bound in terms of `q`
  have hq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < Real.exp (-2 * π) → ‖F q‖ ≤ C * (√‖q‖)⁻¹ := by
    intro q hq0 hq1
    have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have him : 1 < (Function.Periodic.invQParam 1 q).im := by
      have := (Function.Periodic.norm_qParam_lt_iff one_pos 1 (Function.Periodic.invQParam 1 q)).mp
        (by rw [Function.Periodic.qParam_right_inv one_ne_zero hq0]; simpa using hq1)
      exact this
    have h1 : F q = f ⟨Function.Periodic.invQParam 1 q, by linarith⟩ := by
      rw [hF, cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
        Function.comp_apply, ofComplex_apply_of_im_pos (by linarith)]
    rw [h1]
    refine (hb ⟨Function.Periodic.invQParam 1 q, by linarith⟩ him.le).trans ?_
    gcongr
    change Real.exp (π * (Function.Periodic.invQParam 1 q).im) ≤ _
    rw [Function.Periodic.im_invQParam]
    have h2 : π * (-1 / (2 * π) * Real.log ‖q‖) = -(Real.log ‖q‖ / 2) := by field_simp
    rw [h2, Real.exp_neg]
    have h3 : Real.exp (Real.log ‖q‖ / 2) = √‖q‖ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; ring_nf
    rw [h3]
  have ho : (fun q ↦ F q - F 0) =o[𝓝[≠] (0 : ℂ)] fun q ↦ (q - 0)⁻¹ := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Tendsto (fun q : ℂ ↦ √‖q‖ * C + ‖q‖ * ‖F 0‖) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun q : ℂ ↦ √‖q‖ * C + ‖q‖ * ‖F 0‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖q‖ < Real.exp (-2 * π) :=
      nhdsWithin_le_nhds (by
        have := Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * π))
        filter_upwards [this] with q hq
        simpa using hq)
    filter_upwards [h1, ht.eventually_lt_const hc, self_mem_nhdsWithin] with q h2 h3 h4
    have hpos : 0 < ‖q‖ := norm_pos_iff.mpr h4
    rw [sub_zero, norm_inv]
    calc ‖F q - F 0‖ ≤ ‖F q‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ C * (√‖q‖)⁻¹ + ‖F 0‖ := by gcongr; exact hq q h4 h2
      _ = (√‖q‖ * C + ‖q‖ * ‖F 0‖) * ‖q‖⁻¹ := by
          have h5 : √‖q‖ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          have h6 : ‖q‖ = √‖q‖ * √‖q‖ := (Real.mul_self_sqrt hpos.le).symm
          obtain ⟨s, hs⟩ : ∃ s, s = √‖q‖ := ⟨_, rfl⟩
          rw [← hs] at h5 h6 ⊢
          rw [h6]
          field_simp
      _ ≤ c * ‖q‖⁻¹ := by gcongr
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO hd ho
  refine ⟨hper, hf, ?_⟩
  have h2 : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 z) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
      Eventually.of_forall fun z ↦ Function.Periodic.qParam_ne_zero _⟩
  have h3 : Tendsto f atImInfty (𝓝 (limUnder (𝓝[≠] 0) F)) :=
    (hlim.comp h2).congr fun z ↦ eq_cuspFunction z one_ne_zero hP
  exact h3.isBigO_one ℝ

namespace PerHol

-- A function in `PerHol`, as a function of `q`, is analytic at `0`.
lemma analyticAt (hf : PerHol f) : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  analyticAt_cuspFunction_zero one_pos (periodic_of_T hf.per) (Hol.iff_mdifferentiable.mp hf.hol)
    hf.bdd

-- A function in `PerHol` is the sum of its expansion in `q`.
lemma hasSum (hf : PerHol f) (z : ℍ) : HasSum (fun n ↦ qc n f * qq z ^ n) (f z) := by
  have := hasSum_qExpansion one_pos (periodic_of_T hf.per) (Hol.iff_mdifferentiable.mp hf.hol)
    hf.bdd z
  simp only [smul_eq_mul] at this
  exact this

-- The sum of two functions in `PerHol` is in `PerHol`.
lemma add (hf : PerHol f) (hg : PerHol g) : PerHol fun z ↦ f z + g z :=
  ⟨fun z ↦ by rw [hf.per, hg.per], hf.hol.add hg.hol, hf.bdd.add hg.bdd⟩

private lemma const_mul (hf : PerHol f) (c : ℂ) : PerHol fun z ↦ c * f z :=
  ⟨fun z ↦ by rw [hf.per], hf.hol.const_mul c, hf.bdd.const_mul_left c⟩

private lemma neg (hf : PerHol f) : PerHol fun z ↦ -f z := by simpa using hf.const_mul (-1)

-- The difference of two functions in `PerHol` is in `PerHol`.
lemma sub (hf : PerHol f) (hg : PerHol g) : PerHol fun z ↦ f z - g z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

-- The coefficients of a sum are the sums of the coefficients.
lemma qc_add (hf : PerHol f) (hg : PerHol g) (n : ℕ) :
    qc n (fun z ↦ f z + g z) = qc n f + qc n g :=
  ModularFormClass.qCoeff_add hf.analyticAt hg.analyticAt n

-- The coefficients of a constant multiple are the multiples of the coefficients.
lemma qc_const_mul (hf : PerHol f) (c : ℂ) (n : ℕ) : qc n (fun z ↦ c * f z) = c * qc n f := by
  have := qExpansion_smul hf.analyticAt c
  exact (congrArg (PowerSeries.coeff n) this).trans (by simp [qc])

-- The coefficients of a difference are the differences of the coefficients.
lemma qc_sub (hf : PerHol f) (hg : PerHol g) (n : ℕ) :
    qc n (fun z ↦ f z - g z) = qc n f - qc n g :=
  ModularFormClass.qCoeff_sub hf.analyticAt hg.analyticAt n

end PerHol

end

section Families

variable {ι : Type*} {f : ι → ℍ → ℂ}

-- For `y ≥ 0`, the power `yᵐ` is at most `m! exp(π y)`.
lemma im_pow_le_exp (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : y ^ m ≤ m.factorial * Real.exp (π * y) := by
  have h1 : (π * y) ^ m / m.factorial ≤ Real.exp (π * y) :=
    Real.pow_div_factorial_le_exp _ (by positivity) m
  have h2 : y ^ m ≤ (π * y) ^ m := by
    gcongr
    nlinarith [Real.pi_gt_three]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

-- Every point has an integer translate in the strip `|Re z| ≤ 1 / 2`.
lemma exists_T_zpow_abs_re_le (z : ℍ) : ∃ n : ℤ, |(T ^ n • z).re| ≤ 1 / 2 := by
  refine ⟨-round z.re, ?_⟩
  rw [re_T_zpow_smul]
  push_cast
  simpa [sub_eq_add_neg] using abs_sub_round z.re

-- The members of a moderate family of one-periodic holomorphic functions are in `PerHol`.
lemma UMod.perHol (hf : UMod f) (hh : ∀ i, Hol (f i)) (hp : ∀ i z, f i (T • z) = f i z) (i : ι) :
    PerHol (f i) := by
  obtain ⟨C, hC, m, h⟩ := hf.exists_nonneg
  refine perHol_of_exp_bound (C := C * 3 ^ m * m.factorial) (hp i) (hh i) fun z hz ↦ ?_
  obtain ⟨n, hn⟩ := exists_T_zpow_abs_re_le z
  rw [← T_zpow_smul_of_periodic (hp i) n z]
  refine (h i _).trans ?_
  have h1 : size (T ^ n • z) ≤ 3 * z.im := by
    refine (size_le_of_re hn).trans ?_
    rw [im_T_zpow_smul]
    have : z.im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
    linarith
  calc C * size (T ^ n • z) ^ m ≤ C * (3 * z.im) ^ m := by
        gcongr
        exact size_nonneg _
    _ = C * 3 ^ m * z.im ^ m := by rw [mul_pow]; ring
    _ ≤ C * 3 ^ m * (m.factorial * Real.exp (π * z.im)) := by
        gcongr
        exact im_pow_le_exp m z.im_pos.le
    _ = _ := by ring

-- The coefficients of the functions of a moderate family of one-periodic holomorphic functions are
-- bounded by one polynomial.
theorem UMod.exists_qc_bound (hf : UMod f) (hh : ∀ i, Hol (f i))
    (hp : ∀ i z, f i (T • z) = f i z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ i n, ‖qc n (f i)‖ ≤ C * (n + 1) ^ m := by
  obtain ⟨C, hC, m, h⟩ := hf.exists_nonneg
  refine ⟨Real.exp (2 * π) * (C * 3 ^ m), by positivity, m, fun i n ↦ ?_⟩
  have hf' := hf.perHol hh hp i
  set t : ℝ := 1 / (n + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have key := qExpansion_coeff_eq_intervalIntegral one_pos (periodic_of_T hf'.per)
    (Hol.iff_mdifferentiable.mp hf'.hol) hf'.bdd n ht0
  rw [qc, ModularFormClass.qCoeff_eq, key]
  have h1 : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ‖1 / Function.Periodic.qParam 1 (u + t * Complex.I) ^ n *
      f i ⟨u + t * Complex.I, by simpa using ht0⟩‖ ≤
      Real.exp (2 * π) * (C * 3 ^ m) * (n + 1) ^ m := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    set w : ℍ := ⟨u + t * Complex.I, by simpa using ht0⟩ with hw
    have hre : w.re = u := by change ((u : ℂ) + t * Complex.I).re = u; simp
    have him : w.im = t := by change ((u : ℂ) + t * Complex.I).im = t; simp
    rw [norm_mul, norm_div, norm_one, norm_pow, Function.Periodic.norm_qParam]
    have h2 : (1 : ℝ) / Real.exp (-2 * π * ((u : ℂ) + t * Complex.I).im / 1) ^ n ≤
        Real.exp (2 * π) := by
      rw [one_div, ← Real.exp_nat_mul, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have h3 : ((u : ℂ) + t * Complex.I).im = t := by simp
      rw [h3]
      have h4 : (n : ℝ) * t ≤ 1 := by
        rw [ht, mul_one_div, div_le_one (by positivity)]; linarith
      nlinarith [Real.pi_pos]
    have h3 : size w ≤ 3 * (n + 1) := by
      rw [size_eq, normSq_eq, hre, him, div_le_iff₀ ht0, ht]
      have h4 : (3 * ((n : ℝ) + 1)) * (1 / (n + 1)) = 3 := by field_simp
      rw [h4]
      have h5 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
        rw [← ht]; exact pow_le_one₀ ht0.le ht1
      nlinarith [hu.1, hu.2]
    calc _ ≤ Real.exp (2 * π) * (C * size w ^ m) := by
          gcongr
          exact h i w
      _ ≤ Real.exp (2 * π) * (C * (3 * (n + 1)) ^ m) := by
          gcongr
          exact size_nonneg _
      _ = _ := by rw [mul_pow]; ring
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [norm_mul]
  simpa using h2

-- For `0 < r < 1`, the series with terms `(n + 1)ᵐ rⁿ` converges.
lemma summable_pow_mul_geometric (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ m * r ^ n := by
  have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ m * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_of_nonneg hr0.le])
  have h1 := ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ m * r ^ n) 1).mpr h0).mul_right r⁻¹
  refine h1.congr fun n ↦ ?_
  push_cast
  rw [pow_succ]
  field_simp

-- If the first `p` coefficients of all functions of a moderate family of one-periodic holomorphic
-- functions vanish, then for `Im z ≥ 1 / 2` these functions are bounded by one multiple of
-- `|q| ^ p`.
theorem UMod.exists_exp_decay (hf : UMod f) (hh : ∀ i, Hol (f i))
    (hp : ∀ i z, f i (T • z) = f i z) {p : ℕ} (h0 : ∀ i, ∀ n < p, qc n (f i) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, 1 / 2 ≤ z.im → ‖f i z‖ ≤ C * Real.exp (-2 * π * p * z.im) := by
  obtain ⟨C, hC, m, h⟩ := hf.exists_qc_bound hh hp
  set r := Real.exp (-π) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hs := summable_pow_mul_geometric m hr0 hr1
  refine ⟨(r ^ p)⁻¹ * (C * ∑' n : ℕ, ((n : ℝ) + 1) ^ m * r ^ n), by positivity, fun i z hz ↦ ?_⟩
  have hf' := hf.perHol hh hp i
  have hq : ‖qq z‖ ≤ r := by
    rw [norm_qq, hr]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have hqp : Real.exp (-2 * π * p * z.im) = ‖qq z‖ ^ p := by
    rw [norm_qq, ← Real.exp_nat_mul]; congr 1; ring
  have h1 : ∀ n, ‖qc n (f i) * qq z ^ n‖ ≤
      ‖qq z‖ ^ p * (r ^ p)⁻¹ * C * (((n : ℝ) + 1) ^ m * r ^ n) := by
    intro n
    rcases lt_or_ge n p with h2 | h2
    · rw [h0 i n h2, zero_mul, norm_zero]; positivity
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [norm_mul, norm_pow, pow_add, pow_add]
      calc ‖qc (p + j) (f i)‖ * (‖qq z‖ ^ p * ‖qq z‖ ^ j)
          ≤ C * ((p + j : ℕ) + 1) ^ m * (‖qq z‖ ^ p * r ^ j) := by
            gcongr
            exact h i (p + j)
        _ = _ := by
            field_simp
  have h2 : ‖f i z‖ ≤ ∑' n : ℕ, ‖qq z‖ ^ p * (r ^ p)⁻¹ * C * (((n : ℝ) + 1) ^ m * r ^ n) := by
    rw [← (hf'.hasSum z).tsum_eq]
    exact tsum_of_norm_bounded (hs.mul_left _).hasSum h1
  refine h2.trans (le_of_eq ?_)
  rw [tsum_mul_left, hqp]
  ring

end Families

-- If a function in `PerHol` is bounded, for `|Re z| ≤ 1 / 2` and `Im z ≥ 1`, by a power of the size
-- times `|q| ^ p`, then its coefficients below `p` vanish.
lemma PerHol.qc_eq_zero_of_decay {f : ℍ → ℂ} (hf : PerHol f) {A : ℝ} {m p : ℕ}
    (h : ∀ z : ℍ, 1 ≤ z.im → |z.re| ≤ 1 / 2 →
      ‖f z‖ ≤ A * size z ^ m * Real.exp (-2 * π * p * z.im)) {n : ℕ} (hn : n < p) :
    qc n f = 0 := by
  have h1 : Tendsto (fun y : ℝ ↦ |A| * 3 ^ m * (y ^ m * Real.exp (-y))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul (|A| * 3 ^ m)
    rwa [mul_zero] at this
  have h2 : ∀ᶠ y : ℝ in atTop, ‖qc n f‖ ≤ |A| * 3 ^ m * (y ^ m * Real.exp (-y)) := by
    filter_upwards [eventually_ge_atTop 1] with y hy
    have hy0 : 0 < y := by linarith
    have key := qExpansion_coeff_eq_intervalIntegral one_pos (periodic_of_T hf.per)
      (Hol.iff_mdifferentiable.mp hf.hol) hf.bdd n hy0
    rw [qc, ModularFormClass.qCoeff_eq, key]
    have h3 : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ‖1 / Function.Periodic.qParam 1 (u + y * Complex.I) ^ n *
        f ⟨u + y * Complex.I, by simpa using hy0⟩‖ ≤ |A| * 3 ^ m * (y ^ m * Real.exp (-y)) := by
      intro u _
      set w : ℍ := ⟨u + y * Complex.I, by simpa using hy0⟩ with hw
      have him : w.im = y := by change ((u : ℂ) + y * Complex.I).im = y; simp
      obtain ⟨l, hl⟩ := exists_T_zpow_abs_re_le w
      have h4 := h (T ^ l • w) (by rw [im_T_zpow_smul, him]; exact hy) hl
      rw [T_zpow_smul_of_periodic hf.per, im_T_zpow_smul, him] at h4
      have h5 : size (T ^ l • w) ≤ 3 * y := by
        refine (size_le_of_re hl).trans ?_
        rw [im_T_zpow_smul, him]
        have : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
        linarith
      have h6 : ((u : ℂ) + y * Complex.I).im = y := by simp
      rw [norm_mul, norm_div, norm_one, norm_pow, Function.Periodic.norm_qParam, h6, one_div,
        ← Real.exp_nat_mul, ← Real.exp_neg]
      have h7 : Real.exp (-(n * (-2 * π * y / 1))) * Real.exp (-2 * π * p * y) ≤ Real.exp (-y) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h8 : (n : ℝ) + 1 ≤ p := by exact_mod_cast hn
        have h9 : 0 ≤ 2 * π * y := by positivity
        nlinarith [Real.pi_gt_three]
      calc _ ≤ Real.exp (-(n * (-2 * π * y / 1))) *
            (A * size (T ^ l • w) ^ m * Real.exp (-2 * π * p * y)) := by gcongr
        _ ≤ Real.exp (-(n * (-2 * π * y / 1))) *
            (|A| * (3 * y) ^ m * Real.exp (-2 * π * p * y)) := by
            gcongr
            · exact pow_nonneg (size_nonneg _) m
            · exact le_abs_self A
            · exact size_nonneg _
        _ = |A| * 3 ^ m * (y ^ m * (Real.exp (-(n * (-2 * π * y / 1))) *
            Real.exp (-2 * π * p * y))) := by rw [mul_pow]; ring
        _ ≤ _ := by gcongr
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const h3
    rw [norm_mul]
    simpa using h4
  exact norm_le_zero_iff.mp (ge_of_tendsto h1 h2)

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
