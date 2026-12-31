/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.CuspData
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import MathlibExt.Analysis.Calculus.AnalyticWronskianPair
import MathlibExt.NumberTheory.ModularForms.CuspTiles

/-!
# Uniqueness

Let `(k, n₀)` be `(4, 1)` or `(12, 2)`. A holomorphic solution of weight `k` of the homogeneous
functional equations vanishes if, for `Im z ≥ 1`, it is bounded by a power of the size times
`|q| ^ n₀`, and its third function by a power of the size. The square of the Wronskian of the
solution and its two companions, formed with Serre derivatives, transforms like a modular form of
level one. The decay forces it to vanish, so the three functions are linearly dependent, and the
functional equations leave only a function which transforms like a modular form of level one and
vanishes for the same reason.
-/

open UpperHalfPlane ModularGroup Filter Topology
open scoped Real Manifold MatrixGroups ModularForm

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

section Decay

-- Decay like `exp(-c Im z)`, up to powers of the size, on the strip `|Re z| ≤ R` near the cusp.
private def Dec (c R : ℝ) (f : ℍ → ℂ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∃ m : ℕ, ∃ h : ℝ, ∀ z : ℍ, |z.re| ≤ R → h ≤ z.im →
    ‖f z‖ ≤ A * size z ^ m * Real.exp (-c * z.im)

variable {c c' R R' : ℝ} {f g : ℍ → ℂ}

private lemma Dec.mono_strip (hf : Dec c R f) (h : R' ≤ R) : Dec c R' f := by
  obtain ⟨A, hA, m, b, hb⟩ := hf
  exact ⟨A, hA, m, b, fun z hz hy ↦ hb z (hz.trans h) hy⟩

private lemma Dec.add (hf : Dec c R f) (hg : Dec c R g) : Dec c R fun z ↦ f z + g z := by
  obtain ⟨A, hA, m, a, ha⟩ := hf
  obtain ⟨B, hB, n, b, hb⟩ := hg
  refine ⟨A + B, by positivity, m + n, max a b, fun z hz hy ↦ ?_⟩
  have e1 : size z ^ m ≤ size z ^ (m + n) := size_pow_le_size_pow z (by omega)
  have e2 : size z ^ n ≤ size z ^ (m + n) := size_pow_le_size_pow z (by omega)
  calc _ ≤ A * size z ^ m * Real.exp (-c * z.im) + B * size z ^ n * Real.exp (-c * z.im) :=
        (norm_add_le _ _).trans (add_le_add (ha z hz ((le_max_left _ _).trans hy))
          (hb z hz ((le_max_right _ _).trans hy)))
    _ ≤ A * size z ^ (m + n) * Real.exp (-c * z.im) +
        B * size z ^ (m + n) * Real.exp (-c * z.im) := by gcongr
    _ = _ := by ring

private lemma Dec.mul (hf : Dec c R f) (hg : Dec c' R g) :
    Dec (c + c') R fun z ↦ f z * g z := by
  obtain ⟨A, hA, m, a, ha⟩ := hf
  obtain ⟨B, hB, n, b, hb⟩ := hg
  refine ⟨A * B, by positivity, m + n, max a b, fun z hz hy ↦ ?_⟩
  have hs := size_nonneg z
  rw [norm_mul]
  calc _ ≤ (A * size z ^ m * Real.exp (-c * z.im)) * (B * size z ^ n * Real.exp (-c' * z.im)) :=
        mul_le_mul (ha z hz ((le_max_left _ _).trans hy)) (hb z hz ((le_max_right _ _).trans hy))
          (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [show -(c + c') * z.im = -c * z.im + -c' * z.im by ring, Real.exp_add, pow_add]; ring

private lemma Dec.const (a : ℂ) (R : ℝ) : Dec 0 R fun _ ↦ a :=
  ⟨‖a‖, norm_nonneg a, 0, 0, fun z _ _ ↦ by simp⟩

private lemma Dec.const_mul (hf : Dec c R f) (a : ℂ) : Dec c R fun z ↦ a * f z := by
  have := (Dec.const a R).mul hf
  rwa [zero_add] at this

private lemma Dec.sub (hf : Dec c R f) (hg : Dec c R g) : Dec c R fun z ↦ f z - g z := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

private lemma Dec.E2 (R : ℝ) : Dec 0 R EisensteinSeries.E2 := by
  obtain ⟨M, A, h⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
    EisensteinSeries.isBoundedAtImInfty_E2
  exact ⟨|M|, abs_nonneg M, 0, A, fun z _ hy ↦ by simpa using (h z hy).trans (le_abs_self M)⟩

private lemma Dec.inv_discriminant (p : ℕ) (R : ℝ) :
    Dec (-(2 * π * p)) R fun z ↦ (ModularForm.discriminant z ^ p)⁻¹ := by
  obtain ⟨D, hD, h⟩ := exists_inv_discriminant_bound
  refine ⟨D ^ p, by positivity, 0, 1 / 2, fun z _ hy ↦ ?_⟩
  change ‖(ModularForm.discriminant z ^ p)⁻¹‖ ≤ _
  rw [← inv_pow, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h z hy) p).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul, pow_zero, mul_one]
  congr 2; ring

-- The derivative of a decaying function decays on a smaller strip.
private lemma Dec.deriv (hf : Dec c R f) (hh : Hol f) (hc : 0 ≤ c) :
    Dec c (R - 1 / 2) (Derivative.normalizedDerivOfComplex f) := by
  obtain ⟨A, hA, m, a, ha⟩ := hf
  refine ⟨2 * (A * 4 ^ m * Real.exp (c / 2)), by positivity, m, max (a + 1 / 2) 1,
    fun z hz hy ↦ ?_⟩
  have hy1 : 1 ≤ z.im := (le_max_right _ _).trans hy
  have hy2 : a + 1 / 2 ≤ z.im := (le_max_left _ _).trans hy
  set B := A * 4 ^ m * Real.exp (c / 2) * size z ^ m * Real.exp (-c * z.im) with hB
  have hs := size_nonneg z
  have hB0 : 0 ≤ B := by positivity
  -- the values on the circle of radius `1 / 2`
  have him : ∀ ζ ∈ Metric.closedBall (z : ℂ) (1 / 2), z.im - 1 / 2 ≤ ζ.im := by
    intro ζ hζ
    have h1 : |ζ.im - (z : ℂ).im| ≤ 1 / 2 := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (by rwa [← dist_eq_norm, ← Metric.mem_closedBall])
    rw [coe_im] at h1
    linarith [(abs_le.mp h1).1]
  have hval : ∀ ζ ∈ Metric.sphere (z : ℂ) (1 / 2), ‖(f ∘ ofComplex) ζ‖ ≤ B := by
    intro ζ hζ
    have h1 := him ζ (Metric.sphere_subset_closedBall hζ)
    have h2 : 0 < ζ.im := by linarith
    rw [Function.comp_apply, ofComplex_apply_of_im_pos h2]
    set w : ℍ := ⟨ζ, h2⟩ with hw
    have hd : dist (w : ℂ) z = 1 / 2 := hζ
    have hre : |w.re| ≤ R := by
      have h3 : |ζ.re - (z : ℂ).re| ≤ 1 / 2 := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (le_of_eq (by rwa [← dist_eq_norm]))
      rw [coe_re] at h3
      have h4 : |ζ.re| ≤ |z.re| + |ζ.re - z.re| := by
        calc |ζ.re| = |z.re + (ζ.re - z.re)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      change |ζ.re| ≤ R
      linarith
    have hwim : z.im - 1 / 2 ≤ w.im := h1
    refine (ha w hre (by linarith)).trans ?_
    have hsize : size w ≤ 4 * size z := by
      refine (size_le_mul_size w z).trans ?_
      gcongr
      rw [cosh_dist, hd]
      have h5 : (1 / 2 : ℝ) ^ 2 / (2 * w.im * z.im) ≤ 1 := by
        rw [div_le_one (by have := w.im_pos; have := z.im_pos; positivity)]
        nlinarith
      linarith
    have hexp : Real.exp (-c * w.im) ≤ Real.exp (c / 2) * Real.exp (-c * z.im) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc A * size w ^ m * Real.exp (-c * w.im)
        ≤ A * (4 * size z) ^ m * (Real.exp (c / 2) * Real.exp (-c * z.im)) := by
          gcongr
          exact size_nonneg w
      _ = B := by rw [hB, mul_pow]; ring
  have hdiff : DiffContOnCl ℂ (f ∘ ofComplex) (Metric.ball (z : ℂ) (1 / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    refine hh.mono fun ζ hζ ↦ ?_
    have := him ζ hζ
    change 0 < ζ.im
    linarith
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdiff hval
  rw [Derivative.normalizedDerivOfComplex, norm_mul]
  have h2 : ‖(2 * π * Complex.I : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  calc _ ≤ 1 * (B / (1 / 2)) := by gcongr
    _ = _ := by rw [hB]; ring

private lemma Dec.serre (hf : Dec c R f) (hh : Hol f) (hc : 0 ≤ c) (k : ℂ) :
    Dec c (R - 1 / 2) (Derivative.serreDerivative k f) := by
  have h1 := (((Dec.E2 (R - 1 / 2)).const_mul (k * 12⁻¹)).mul
    (hf.mono_strip (R' := R - 1 / 2) (by linarith)))
  rw [zero_add] at h1
  exact (hf.deriv hh hc).sub h1

-- A holomorphic function which transforms like a modular form of level one and weight less than
-- twelve and decays at the cusp vanishes.
private lemma eq_zero_of_levelOne {j : ℕ} (hj : j < 12) (hf : Hol f) (hT : ∀ z, f (T • z) = f z)
    (hS : ∀ z, f (S • z) = (z : ℂ) ^ j * f z) (hc : 0 < c) (hd : Dec c (1 / 2) f) : f = 0 := by
  have h0 : Tendsto f atImInfty (𝓝 0) := by
    obtain ⟨A, hA, m, h, hb⟩ := hd
    have h1 : Tendsto (fun y : ℝ ↦ A * 3 ^ m * (y ^ m * Real.exp (-c * y))) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
        (tendsto_id.const_mul_atTop hc)
      have h3 := h2.const_mul (A * 3 ^ m * (c ^ m)⁻¹)
      rw [mul_zero] at h3
      refine h3.congr fun y ↦ ?_
      simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
      field_simp
    refine squeeze_zero_norm' ?_ (h1.comp tendsto_comap)
    have h2 : ∀ᶠ z in atImInfty, max h 1 ≤ z.im :=
      (tendsto_comap (f := UpperHalfPlane.im)).eventually (eventually_ge_atTop _)
    filter_upwards [h2] with z hz
    obtain ⟨n, hn⟩ := exists_T_zpow_abs_re_le z
    have hz1 : 1 ≤ z.im := (le_max_right _ _).trans hz
    have h3 := hb (T ^ n • z) hn (by rw [im_T_zpow_smul]; exact (le_max_left _ _).trans hz)
    rw [T_zpow_smul_of_periodic hT, im_T_zpow_smul] at h3
    have h4 : size (T ^ n • z) ≤ 3 * z.im := by
      refine (size_le_of_re hn).trans ?_
      rw [im_T_zpow_smul]
      have : z.im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
      linarith
    simp only [Function.comp_apply]
    calc ‖f z‖ ≤ A * size (T ^ n • z) ^ m * Real.exp (-c * z.im) := h3
      _ ≤ A * (3 * z.im) ^ m * Real.exp (-c * z.im) := by
          gcongr
          exact size_nonneg _
      _ = _ := by rw [mul_pow]; ring
  have hsS : f ∣[(j : ℤ)] S = f := by
    ext z
    have hz : (z : ℂ) ^ j ≠ 0 := pow_ne_zero j (ne_zero z)
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, hS, zpow_neg, zpow_natCast,
      mul_comm, inv_mul_cancel_left₀ hz]
  have hsT : f ∣[(j : ℤ)] T = f := by
    ext z
    rw [ModularForm.SL_slash_apply, hT, ModularGroup.denom_apply]
    simp [ModularGroup.T]
  have hγ := SlashInvariantForm.slash_action_generators_SL2Z hsS hsT
  have hcusp : ∀ {c : OnePoint ℝ}, IsCusp c 𝒮ℒ → c.IsZeroAt f (j : ℤ) := fun h ↦
    (OnePoint.isZeroAt_iff_forall_SL2Z ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp h)).mpr
      fun γ _ ↦ (hγ γ).symm ▸ h0
  let G : CuspForm 𝒮ℒ (j : ℤ) :=
    ⟨⟨f, by rintro _ ⟨γ, rfl⟩; exact hγ γ⟩, Hol.iff_mdifferentiable.mp hf, hcusp⟩
  exact congrArg (fun H : CuspForm 𝒮ℒ (j : ℤ) ↦ (H : ℍ → ℂ))
    (rank_zero_iff_forall_zero.mp
      (CuspForm.rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hj)) G)

end Decay

/-! ### Serre derivatives of the three functions -/

section Serre

open Derivative (serreDerivative normalizedDerivOfComplex)

variable {f g : ℍ → ℂ}

private lemma hol_serre (hf : Hol f) (k : ℂ) : Hol (serreDerivative k f) :=
  Hol.iff_mdifferentiable.mpr
    (Derivative.serreDerivative_mdifferentiable k (Hol.iff_mdifferentiable.mp hf))

private lemma serre_T {k : ℕ} (hf : Hol f) (h : ∀ z, f (T • z) = g z) (z : ℍ) :
    serreDerivative k f (T • z) = serreDerivative k g z := by
  have hd : denom T z = 1 := by rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
  have h1 : f ∣[(k : ℤ)] T = g := by
    ext w
    have hw : denom T w = 1 := by rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
    rw [ModularForm.SL_slash_apply, h, hw]; simp
  have h2 := congrFun (Derivative.serreDerivative_slash_equivariant (k := (k : ℤ)) (γ := T)
    (Hol.iff_mdifferentiable.mp hf)) z
  rw [h1, ModularForm.SL_slash_apply, hd] at h2
  simpa using h2

private lemma serre_S {k : ℕ} (hf : Hol f) (h : ∀ z, f (S • z) = (z : ℂ) ^ k * g z) (z : ℍ) :
    serreDerivative k f (S • z) = (z : ℂ) ^ (k + 2) * serreDerivative k g z := by
  have h1 : f ∣[(k : ℤ)] S = g := by
    ext w
    have hw : (w : ℂ) ^ k ≠ 0 := pow_ne_zero k (ne_zero w)
    rw [ModularForm.SL_slash_apply, h, ModularGroup.denom_S, zpow_neg, zpow_natCast, mul_comm,
      inv_mul_cancel_left₀ hw]
  have h2 := congrFun (Derivative.serreDerivative_slash_equivariant (k := (k : ℤ)) (γ := S)
    (Hol.iff_mdifferentiable.mp hf)) z
  have hz : (z : ℂ) ^ (k + 2) ≠ 0 := pow_ne_zero _ (ne_zero z)
  rw [h1, ModularForm.SL_slash_apply, ModularGroup.denom_S,
    show -((k : ℤ) + 2) = -((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast] at h2
  simp only [Int.cast_natCast] at h2
  rw [← h2, mul_comm (_ ^ (k + 2)), inv_mul_cancel_right₀ hz]

private lemma serre_lin (k a b : ℂ) (hf : Hol f) (hg : Hol g) :
    serreDerivative k (fun z ↦ a * f z + b * g z) =
      fun z ↦ a * serreDerivative k f z + b * serreDerivative k g z := by
  have h1 := Derivative.serreDerivative_add k
    (Hol.iff_mdifferentiable.mp (hf.const_mul a)) (Hol.iff_mdifferentiable.mp (hg.const_mul b))
  have h2 := Derivative.serreDerivative_smul k a (Hol.iff_mdifferentiable.mp hf)
  have h3 := Derivative.serreDerivative_smul k b (Hol.iff_mdifferentiable.mp hg)
  exact h1.trans (congrArg₂ (· + ·) h2 h3)

-- The determinant of three functions and their first two Serre derivatives.
private noncomputable def wr (k : ℕ) (v w u : ℍ → ℂ) (z : ℍ) : ℂ :=
  let d (f : ℍ → ℂ) := serreDerivative k f
  let e (f : ℍ → ℂ) := serreDerivative (k + 2 : ℕ) (serreDerivative k f)
  v z * (d w z * e u z - e w z * d u z) - w z * (d v z * e u z - e v z * d u z) +
    u z * (d v z * e w z - e v z * d w z)

private lemma hol_wr {k : ℕ} {v w u : ℍ → ℂ} (hv : Hol v) (hw : Hol w) (hu : Hol u) :
    Hol (wr k v w u) := by
  have h1 := fun {f : ℍ → ℂ} (hf : Hol f) ↦ hol_serre hf (k : ℂ)
  have h2 := fun {f : ℍ → ℂ} (hf : Hol f) ↦ hol_serre (h1 hf) ((k + 2 : ℕ) : ℂ)
  exact ((hv.mul (((h1 hw).mul (h2 hu)).sub ((h2 hw).mul (h1 hu)))).sub
    (hw.mul (((h1 hv).mul (h2 hu)).sub ((h2 hv).mul (h1 hu))))).add
    (hu.mul (((h1 hv).mul (h2 hw)).sub ((h2 hv).mul (h1 hw))))

private lemma dec_wr {k : ℕ} {v w u : ℍ → ℂ} {c : ℝ} (hc : 0 ≤ c) (hv : Hol v) (hw : Hol w)
    (hu : Hol u) (dv : Dec c (3 / 2) v) (dw : Dec c (3 / 2) w) (du : Dec 0 (3 / 2) u) :
    Dec (2 * c) (1 / 2) (wr k v w u) := by
  have e1 : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
  have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h1 := fun {f : ℍ → ℂ} {c : ℝ} (hc : 0 ≤ c) (hf : Hol f) (df : Dec c (3 / 2) f) ↦
    e1 ▸ df.serre hf hc (k : ℂ)
  have h2 := fun {f : ℍ → ℂ} {c : ℝ} (hc : 0 ≤ c) (hf : Hol f) (df : Dec c (3 / 2) f) ↦
    e2 ▸ (h1 hc hf df).serre (hol_serre hf (k : ℂ)) hc ((k + 2 : ℕ) : ℂ)
  have s0 := fun {f : ℍ → ℂ} {c : ℝ} (df : Dec c (3 / 2) f) ↦
    df.mono_strip (R' := 1 / 2) (by norm_num)
  have s1 := fun {f : ℍ → ℂ} {c : ℝ} (hc : 0 ≤ c) (hf : Hol f) (df : Dec c (3 / 2) f) ↦
    (h1 hc hf df).mono_strip (R' := 1 / 2) (by norm_num)
  have t1 := (s0 dv).mul (((s1 hc hw dw).mul (h2 le_rfl hu du)).sub
    ((h2 hc hw dw).mul (s1 le_rfl hu du)))
  have t2 := (s0 dw).mul (((s1 hc hv dv).mul (h2 le_rfl hu du)).sub
    ((h2 hc hv dv).mul (s1 le_rfl hu du)))
  have t3 := (s0 du).mul (((s1 hc hv dv).mul (h2 hc hw dw)).sub
    ((h2 hc hv dv).mul (s1 hc hw dw)))
  rw [show c + (c + 0) = 2 * c by ring] at t1 t2
  rw [show 0 + (c + c) = 2 * c by ring] at t3
  exact (t1.sub t2).add t3

end Serre

/-! ### Linear dependence -/

section Dependence

open Derivative (serreDerivative normalizedDerivOfComplex)

private lemma wronskian_pair (f g : ℂ → ℂ) (z : ℂ) :
    MetaMathlibExt.wronskian ![f, g] z = f z * deriv g z - deriv f z * g z := by
  simp [MetaMathlibExt.wronskian, Matrix.det_fin_two, iteratedDeriv_one]

-- On a connected open set which contains a point `a`, three analytic functions whose Wronskian
-- vanishes on the whole set are linearly dependent.
private lemma exists_relation_of_wronskian {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {a : ℂ} (ha : a ∈ U) {f g h : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hh : AnalyticOnNhd ℂ h U)
    (hW : ∀ z ∈ U, f z * (deriv g z * deriv (deriv h) z - deriv (deriv g) z * deriv h z) -
      g z * (deriv f z * deriv (deriv h) z - deriv (deriv f) z * deriv h z) +
      h z * (deriv f z * deriv (deriv g) z - deriv (deriv f) z * deriv g z) = 0) :
    ∃ α β γ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧ ∀ z ∈ U, α * f z + β * g z + γ * h z = 0 := by
  have hfreq : ∀ {p : ℂ → Prop}, (∀ z ∈ U, p z) → ∃ᶠ z in 𝓝[≠] a, p z := by
    intro p hp
    apply Filter.Eventually.frequently
    exact nhdsWithin_le_nhds ((ho.mem_nhds ha) |> fun hU ↦ Filter.mem_of_superset hU hp)
  set P : ℂ → ℂ := fun z ↦ f z * deriv g z - deriv f z * g z with hP
  set Q : ℂ → ℂ := fun z ↦ f z * deriv h z - deriv f z * h z with hQ
  have hPa : AnalyticOnNhd ℂ P U := (hf.mul hg.deriv).sub (hf.deriv.mul hg)
  have hQa : AnalyticOnNhd ℂ Q U := (hf.mul hh.deriv).sub (hf.deriv.mul hh)
  have hder : ∀ {φ : ℂ → ℂ}, AnalyticOnNhd ℂ φ U → ∀ z ∈ U, deriv (fun z ↦ f z * deriv φ z -
      deriv f z * φ z) z = f z * deriv (deriv φ) z - deriv (deriv f) z * φ z := by
    intro φ hφ z hz
    have h1 := (hf z hz).differentiableAt.hasDerivAt
    have h2 := (hφ z hz).differentiableAt.hasDerivAt
    have h3 := (hf.deriv z hz).differentiableAt.hasDerivAt
    have h4 := (hφ.deriv z hz).differentiableAt.hasDerivAt
    refine ((h1.mul h4).sub (h3.mul h2)).deriv.trans ?_
    ring
  obtain ⟨A, B, hAB, h1⟩ := (MetaMathlibExt.frequently_wronskian_pair_zero_iff ho hc ha hPa hQa).mp
    (hfreq fun z hz ↦ by
      rw [wronskian_pair, hder hg z hz, hder hh z hz]
      linear_combination f z * hW z hz)
  have hGa : AnalyticOnNhd ℂ (fun z ↦ A * g z + B * h z) U :=
    (analyticOnNhd_const.mul hg).add (analyticOnNhd_const.mul hh)
  obtain ⟨C, D', hCD, h2⟩ := (MetaMathlibExt.frequently_wronskian_pair_zero_iff ho hc ha hf hGa).mp
    (hfreq fun z hz ↦ by
      have h3 := (hg z hz).differentiableAt.hasDerivAt
      have h4 := (hh z hz).differentiableAt.hasDerivAt
      have h5 : deriv (fun z ↦ A * g z + B * h z) z = A * deriv g z + B * deriv h z :=
        ((h3.const_mul A).add (h4.const_mul B)).deriv
      rw [wronskian_pair, h5]
      have := h1 z hz
      simp only [hP, hQ] at this
      linear_combination this)
  refine ⟨C, D' * A, D' * B, ?_, fun z hz ↦ by linear_combination h2 z hz⟩
  by_cases hD : D' = 0
  · exact Or.inl (hCD.resolve_right (not_not.mpr hD))
  · rcases hAB with h3 | h3
    · exact Or.inr (Or.inl (mul_ne_zero hD h3))
    · exact Or.inr (Or.inr (mul_ne_zero hD h3))

private lemma exists_relation {k : ℕ} {v w u : ℍ → ℂ} (hv : Hol v) (hw : Hol w) (hu : Hol u)
    (hW : ∀ z, wr k v w u z = 0) :
    ∃ α β γ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧ ∀ z, α * v z + β * w z + γ * u z = 0 := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
  have hUc : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have han : ∀ {f : ℍ → ℂ}, Hol f → AnalyticOnNhd ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    fun hf ↦ DifferentiableOn.analyticOnNhd hf hU
  have hE : Hol EisensteinSeries.E2 :=
    Hol.iff_mdifferentiable.mpr E2_mdifferentiable
  set κ : ℂ := (2 * π * Complex.I)⁻¹ with hκ
  have hκ0 : κ ≠ 0 := inv_ne_zero (by simp [Real.pi_ne_zero])
  -- the derivatives in terms of ordinary derivatives
  have hD1 : ∀ (f : ℍ → ℂ) (z : ℍ), normalizedDerivOfComplex f z = κ * deriv (f ∘ ofComplex) z :=
    fun _ _ ↦ rfl
  have hD2 : ∀ {f : ℍ → ℂ}, Hol f → ∀ z : ℍ,
      normalizedDerivOfComplex (normalizedDerivOfComplex f) z =
        κ ^ 2 * deriv (deriv (f ∘ ofComplex)) z := by
    intro f hf z
    have h1 : (normalizedDerivOfComplex f) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
        fun ζ ↦ κ * deriv (f ∘ ofComplex) ζ := by
      filter_upwards [hU.mem_nhds z.im_pos] with ζ hζ
      rw [Function.comp_apply, hD1, ofComplex_apply_of_im_pos hζ]
    rw [hD1, h1.deriv_eq, deriv_const_mul _ ((han hf).deriv z z.im_pos).differentiableAt]
    ring
  have hser : ∀ {f : ℍ → ℂ}, Hol f → ∀ z : ℍ,
      serreDerivative (k + 2 : ℕ) (serreDerivative k f) z =
        normalizedDerivOfComplex (normalizedDerivOfComplex f) z -
          (k * 12⁻¹ + (k + 2 : ℕ) * 12⁻¹) * EisensteinSeries.E2 z * normalizedDerivOfComplex f z +
          ((k + 2 : ℕ) * 12⁻¹ * EisensteinSeries.E2 z * (k * 12⁻¹ * EisensteinSeries.E2 z) -
            k * 12⁻¹ * normalizedDerivOfComplex EisensteinSeries.E2 z) * f z := by
    intro f hf z
    have m1 := Hol.iff_mdifferentiable.mp hf
    have m2 := Derivative.normalizedDerivOfComplex_mdifferentiable m1
    have m3 := Hol.iff_mdifferentiable.mp (hE.const_mul ((k : ℂ) * 12⁻¹))
    have h1 : serreDerivative (k : ℂ) f = normalizedDerivOfComplex f -
        (fun z ↦ (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 z) * f := by
      funext w; rfl
    have h2 : normalizedDerivOfComplex (fun z ↦ (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 z) =
        fun z ↦ (k : ℂ) * 12⁻¹ * normalizedDerivOfComplex EisensteinSeries.E2 z :=
      Derivative.normalizedDerivOfComplex_smul ((k : ℂ) * 12⁻¹) _ (Hol.iff_mdifferentiable.mp hE)
    rw [Derivative.serreDerivative_apply, h1,
      Derivative.normalizedDerivOfComplex_sub _ _ m2 (m3.mul m1),
      Derivative.normalizedDerivOfComplex_mul _ _ m3 m1, h2]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    ring
  obtain ⟨α, β, γ, hne, hrel⟩ := exists_relation_of_wronskian hU hUc
    (a := Complex.I) (by simp) (han hv) (han hw) (han hu) (by
      intro ζ hζ
      rw [Set.mem_ofPred_eq] at hζ
      have h1 := hW ⟨ζ, hζ⟩
      simp only [wr, hser hv, hser hw, hser hu, Derivative.serreDerivative_apply, hD2 hv, hD2 hw,
        hD2 hu, hD1] at h1
      have h2 : ∀ f : ℍ → ℂ, (f ∘ ofComplex) ζ = f ⟨ζ, hζ⟩ := fun f ↦ by
        rw [Function.comp_apply, ofComplex_apply_of_im_pos hζ]
      rw [h2 v, h2 w, h2 u]
      have h3 : κ ^ 3 ≠ 0 := pow_ne_zero 3 hκ0
      apply mul_left_cancel₀ h3
      rw [mul_zero]
      linear_combination h1)
  refine ⟨α, β, γ, hne, fun z ↦ ?_⟩
  have := hrel z z.im_pos
  simpa only [comp_ofComplex] using this

end Dependence

public section

-- Let `(k, n₀)` be `(4, 1)` or `(12, 2)` and `ε ^ 2 = 1`. A holomorphic solution `F` of the
-- homogeneous functional equations is zero if, for `Im z ≥ 1`, the functions `F(z)` and `F(z + 1)`
-- are bounded by a power of the size times `|q| ^ n₀` and, for `|Re z| ≤ 1 / 2`, the third function
-- is bounded by a power of the size.
theorem eq_zero_of_decay {k n₀ : ℕ} (hk : IsPair k n₀) {ε : ℂ} (hε : ε ^ 2 = 1) {F : ℍ → ℂ}
    (hF : Hol F) (hs : ∀ z, SolAt k ε (fun _ ↦ 0) F z) {A : ℝ} {m : ℕ}
    (h : ∀ z : ℍ, 1 ≤ z.im →
      ‖F z‖ ≤ A * size z ^ m * Real.exp (-2 * π * n₀ * z.im) ∧
      ‖F (T • z)‖ ≤ A * size z ^ m * Real.exp (-2 * π * n₀ * z.im) ∧
      (|z.re| ≤ 1 / 2 → ‖third k F z‖ ≤ A * size z ^ m)) : ∀ z, F z = 0 := by
  have hke : Even k := hk.even
  set v : ℍ → ℂ := F with hv
  set w : ℍ → ℂ := fun z ↦ F (T • z) with hw
  set u : ℍ → ℂ := third k F with hu
  have hvh : Hol v := hF
  have hwh : Hol w := hF.comp_T
  have huh : Hol u := hF.third k
  have hA : 0 ≤ A := by
    have h1 := (h ⟨Complex.I, by simp⟩ (by change (1 : ℝ) ≤ Complex.I.im; simp)).1
    have h2 := (norm_nonneg _).trans h1
    have h3 := pow_pos (size_pos ⟨Complex.I, by simp⟩) m
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)) h3
  -- the transformation rules
  have vT : ∀ z, v (T • z) = w z := fun z ↦ rfl
  have wT : ∀ z, w (T • z) = 2 * w z + -1 * v z := fun z ↦ by
    have := (hs z).shift
    simp only [hw, hv]; linear_combination this
  have uT : ∀ z, u (T • z) = 2 * v z + ε * u z := fun z ↦ by
    have := third_T_smul hke hε z (hs _) (hs z)
    rw [hu, this]; simp [thirdDefect, hv]
  have vS : ∀ z, v (S • z) = (z : ℂ) ^ k * (-ε * v z) := fun z ↦ by
    have h1 : v (S • z) = (z : ℂ) ^ k * (0 - ε * v z) := (hs z).inv
    rw [h1]; ring
  have wS : ∀ z, w (S • z) = (z : ℂ) ^ k * u z := fun z ↦ apply_T_smul_S_smul z
  have uS : ∀ z, u (S • z) = (z : ℂ) ^ k * w z := fun z ↦ third_S_smul hke z
  -- decay
  set c : ℝ := 2 * π * n₀ with hc
  have hc0 : 0 ≤ c := by positivity
  have hcexp : ∀ z : ℍ, Real.exp (-c * z.im) = Real.exp (-2 * π * n₀ * z.im) := fun z ↦ by
    congr 1; rw [hc]; ring
  have dv : Dec c (3 / 2) v := ⟨A, hA, m, 1, fun z _ hz ↦ by rw [hcexp]; exact (h z hz).1⟩
  have dw : Dec c (3 / 2) w := ⟨A, hA, m, 1, fun z _ hz ↦ by rw [hcexp]; exact (h z hz).2.1⟩
  have hvb : ∀ z : ℍ, 1 ≤ z.im → ‖v z‖ ≤ A * size z ^ m := fun z hz ↦ (h z hz).1.trans (by
    have h1 : Real.exp (-2 * π * n₀ * z.im) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ 2 * π * n₀ * z.im := by have := z.im_pos; positivity
      linarith
    have h2 : 0 ≤ A * size z ^ m := by have := size_nonneg z; positivity
    calc _ ≤ A * size z ^ m * 1 := by gcongr
      _ = _ := mul_one _)
  have hε1 : ‖ε‖ = 1 := by
    have h : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ε) two_ne_zero).mp h
  have du : Dec 0 (3 / 2) u := by
    refine ⟨3 * (A * 4 ^ m), by positivity, m, 1, fun z hz hy ↦ ?_⟩
    have hs0 := size_nonneg z
    have h0 : 0 ≤ A * 4 ^ m * size z ^ m := by positivity
    have h40 : A * size z ^ m ≤ A * 4 ^ m * size z ^ m := by
      have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have h1 : 0 ≤ size z ^ m := pow_nonneg hs0 m
      calc A * size z ^ m = A * 1 * size z ^ m := by ring
        _ ≤ _ := by gcongr
    have hsh : ∀ z' : ℍ, size z' ≤ size z * 4 → 1 ≤ z'.im → |z'.re| ≤ 1 / 2 →
        ‖u z'‖ ≤ A * 4 ^ m * size z ^ m ∧ ‖v z'‖ ≤ A * 4 ^ m * size z ^ m := by
      intro z' h1 h2 h3
      have h4 : A * size z' ^ m ≤ A * 4 ^ m * size z ^ m := by
        calc A * size z' ^ m ≤ A * (size z * 4) ^ m := by
              gcongr
              exact size_nonneg _
          _ = _ := by rw [mul_pow]; ring
      exact ⟨((h z' h2).2.2 h3).trans h4, (hvb z' h2).trans h4⟩
    have hgoal : ‖u z‖ ≤ 3 * (A * 4 ^ m) * size z ^ m := by
      obtain ⟨hz1, hz2⟩ := abs_le.mp hz
      rcases le_or_gt |z.re| (1 / 2) with h1 | h1
      · have := (h z hy).2.2 h1
        linarith
      · rcases lt_abs.mp h1 with h2 | h2
        · -- to the right of the strip
          have h3 : T • T⁻¹ • z = z := smul_inv_smul _ _
          have h4 : (T⁻¹ • z).im = z.im := im_T_inv_smul z
          have h5 : (T⁻¹ • z).re = z.re - 1 := re_T_inv_smul z
          have h6 : size (T⁻¹ • z) ≤ size z * 4 := by
            have := size_T_zpow_smul_le z (-1)
            norm_num at this ⊢
            exact this
          obtain ⟨e1, e2⟩ := hsh (T⁻¹ • z) h6 (by rw [h4]; exact hy)
            (by rw [h5, abs_le]; constructor <;> linarith)
          rw [← h3, uT]
          calc _ ≤ 2 * ‖v (T⁻¹ • z)‖ + ‖u (T⁻¹ • z)‖ := by
                refine (norm_add_le _ _).trans (le_of_eq ?_)
                rw [norm_mul, norm_mul, hε1, one_mul, Complex.norm_ofNat]
            _ ≤ _ := by rw [h3]; linarith
        · -- to the left of the strip
          have h4 : (T • z).im = z.im := im_T_smul z
          have h5 : (T • z).re = z.re + 1 := re_T_smul z
          obtain ⟨e1, -⟩ := hsh (T • z) (size_T_smul_le z) (by rw [h4]; exact hy)
            (by rw [h5, abs_le]; constructor <;> linarith)
          have e2 := (hvb z hy).trans h40
          have h6 : u z = ε * (u (T • z) - 2 * v z) := by
            rw [uT]; linear_combination -(u z) * hε
          rw [h6, norm_mul, hε1, one_mul]
          calc _ ≤ ‖u (T • z)‖ + 2 * ‖v z‖ := by
                refine (norm_sub_le _ _).trans (le_of_eq ?_)
                rw [norm_mul, Complex.norm_ofNat]
            _ ≤ _ := by linarith
    simpa using hgoal
  -- the Wronskian
  set W := wr k v w u with hWdef
  have hWh : Hol W := hol_wr hvh hwh huh
  have dW : Dec (2 * c) (1 / 2) W := dec_wr hc0 hvh hwh huh dv dw du
  have sv := hol_serre hvh (k : ℂ)
  have sw := hol_serre hwh (k : ℂ)
  have su := hol_serre huh (k : ℂ)
  -- first Serre derivatives
  have v1T := serre_T (k := k) hvh vT
  have w1T : ∀ z, Derivative.serreDerivative k w (T • z) =
      2 * Derivative.serreDerivative k w z + -1 * Derivative.serreDerivative k v z := fun z ↦ by
    rw [serre_T (k := k) hwh wT, serre_lin _ _ _ hwh hvh]
  have u1T : ∀ z, Derivative.serreDerivative k u (T • z) =
      2 * Derivative.serreDerivative k v z + ε * Derivative.serreDerivative k u z := fun z ↦ by
    rw [serre_T (k := k) huh uT, serre_lin _ _ _ hvh huh]
  have v1S : ∀ z, Derivative.serreDerivative k v (S • z) =
      (z : ℂ) ^ (k + 2) * (-ε * Derivative.serreDerivative k v z) := fun z ↦ by
    have h1 := serre_S (k := k) hvh vS z
    have h2 := congrFun (serre_lin (k : ℂ) (-ε) 0 hvh hvh) z
    simp only [zero_mul, add_zero] at h2
    rw [h1, h2]
  have w1S := serre_S (k := k) hwh wS
  have u1S := serre_S (k := k) huh uS
  -- second Serre derivatives
  have v2T := serre_T (k := k + 2) sv v1T
  have w2T : ∀ z, Derivative.serreDerivative (k + 2 : ℕ) (Derivative.serreDerivative k w) (T • z) =
      2 * Derivative.serreDerivative (k + 2 : ℕ) (Derivative.serreDerivative k w) z +
        -1 * Derivative.serreDerivative (k + 2 : ℕ) (Derivative.serreDerivative k v) z := fun z ↦ by
    rw [serre_T (k := k + 2) sw w1T, serre_lin _ _ _ sw sv]
  have u2T : ∀ z, Derivative.serreDerivative (k + 2 : ℕ) (Derivative.serreDerivative k u) (T • z) =
      2 * Derivative.serreDerivative (k + 2 : ℕ) (Derivative.serreDerivative k v) z +
        ε * Derivative.serreDerivative (k + 2 : ℕ) (Derivative.serreDerivative k u) z := fun z ↦ by
    rw [serre_T (k := k + 2) su u1T, serre_lin _ _ _ sv su]
  have v2S : ∀ z, Derivative.serreDerivative (k + 2 : ℕ) (Derivative.serreDerivative k v) (S • z) =
      (z : ℂ) ^ (k + 2 + 2) *
        (-ε * Derivative.serreDerivative (k + 2 : ℕ) (Derivative.serreDerivative k v) z) :=
      fun z ↦ by
    have h1 := serre_S (k := k + 2) sv v1S z
    have h2 := congrFun (serre_lin ((k + 2 : ℕ) : ℂ) (-ε) 0 sv sv) z
    simp only [zero_mul, add_zero] at h2
    rw [h1, h2]
  have w2S := serre_S (k := k + 2) sw w1S
  have u2S := serre_S (k := k + 2) su u1S
  have WT : ∀ z, W (T • z) = ε * W z := by
    intro z
    simp only [hWdef, wr, vT, wT, uT, v1T, w1T, u1T, v2T, w2T, u2T]
    ring
  have WS : ∀ z, W (S • z) = (z : ℂ) ^ (3 * k + 6) * (ε * W z) := by
    intro z
    simp only [hWdef, wr, vS, wS, uS, v1S, w1S, u1S, v2S, w2S, u2S]
    ring
  have hε' : ε = 1 ∨ ε = -1 := by
    have h1 : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
    exact (mul_eq_zero.mp h1).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hWz : ∀ z, W z = 0 := by
    obtain ⟨p, hp1, hp2⟩ : ∃ p : ℕ, 6 * k + 12 = 12 * p ∧ p < 4 * n₀ := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨3, by norm_num, by norm_num⟩
      · exact ⟨7, by norm_num, by norm_num⟩
    have hp3 : (p : ℝ) + 1 ≤ 4 * n₀ := by exact_mod_cast hp2
    have hd := (dW.mul dW).mul (Dec.inv_discriminant p (1 / 2))
    have hzero := eq_zero_of_levelOne (j := 0)
      (f := fun z ↦ W z * W z * (ModularForm.discriminant z ^ p)⁻¹) (by norm_num)
      ((hWh.mul hWh).mul ((hol_discriminant.pow p).inv fun z ↦
        pow_ne_zero p (ModularForm.discriminant_ne_zero z)))
      (fun z ↦ by
        simp only [WT, discriminant_T_smul]
        linear_combination (W z * W z * (ModularForm.discriminant z ^ p)⁻¹) * hε)
      (fun z ↦ by
        have hz : (z : ℂ) ≠ 0 := ne_zero z
        have hΔ := ModularForm.discriminant_ne_zero z
        simp only [WS, discriminant_S_smul]
        have h1 : (z : ℂ) ^ (3 * k + 6) * (ε * W z) * ((z : ℂ) ^ (3 * k + 6) * (ε * W z)) =
            (z : ℂ) ^ (12 * p) * (W z * W z) := by
          rw [← hp1, show 6 * k + 12 = (3 * k + 6) + (3 * k + 6) by ring, pow_add]
          linear_combination ((z : ℂ) ^ (3 * k + 6) * (z : ℂ) ^ (3 * k + 6) * (W z * W z)) * hε
        rw [h1, mul_pow, ← pow_mul]
        field_simp)
      (by
        have h1 : 0 < 2 * π * (4 * n₀ - p) := mul_pos (by positivity) (by linarith)
        rw [hc]; linarith) hd
    intro z
    have h1 := congrFun hzero z
    simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero, or_self] at h1
    exact h1.resolve_right (pow_ne_zero p (ModularForm.discriminant_ne_zero z))
  obtain ⟨α, β, γ, hne, hrel⟩ := exists_relation hvh hwh huh hWz
  -- a relation between `v` and `w` alone makes them equal
  have two : ∀ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) → (∀ z, x * v z + y * w z = 0) → ∀ z, w z = v z := by
    intro x y hxy h1 z
    have h2 := h1 (T • z)
    rw [vT, wT] at h2
    have h3 : (x + y) * (w z - v z) = 0 := by linear_combination h2 - h1 z
    rcases mul_eq_zero.mp h3 with h4 | h4
    · have h5 : x = -y := by linear_combination h4
      have h6 : y ≠ 0 := by
        rcases hxy with h7 | h7
        · intro h8; apply h7; rw [h5, h8, neg_zero]
        · exact h7
      have h7 : y * (w z - v z) = 0 := by linear_combination h1 z - v z * h4
      exact sub_eq_zero.mp ((mul_eq_zero.mp h7).resolve_left h6)
    · exact sub_eq_zero.mp h4
  have elim : ∀ a b d : ℂ, (∀ z, a * v z + b * w z + d * u z = 0) →
      ∀ z, (-b + 2 * d - ε * a) * v z + (a + 2 * b - ε * b) * w z = 0 := by
    intro a b d h1 z
    have h2 := h1 (T • z)
    rw [vT, wT, uT] at h2
    linear_combination h2 - ε * h1 z
  have hrelS : ∀ z, (-ε * α) * v z + γ * w z + β * u z = 0 := by
    intro z
    have h1 := hrel (S • z)
    rw [vS, wS, uS] at h1
    have h2 : (z : ℂ) ^ k ≠ 0 := pow_ne_zero k (ne_zero z)
    apply mul_left_cancel₀ h2
    linear_combination h1
  have hwv : ∀ z, w z = v z := by
    by_cases h1 : (-β + 2 * γ - ε * α ≠ 0 ∨ α + 2 * β - ε * β ≠ 0)
    · exact two _ _ h1 (elim α β γ hrel)
    by_cases h2 : (-γ + 2 * β - ε * (-ε * α) ≠ 0 ∨ -ε * α + 2 * γ - ε * γ ≠ 0)
    · exact two _ _ h2 (elim (-ε * α) γ β hrelS)
    exfalso
    push Not at h1 h2
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨a3, a4⟩ := h2
    rcases hε' with rfl | rfl
    · have hα : α = 0 := by linear_combination (1 / 2 : ℂ) * a1 + (1 / 2 : ℂ) * a2 - a4
      have hβ : β = 0 := by linear_combination a2 - hα
      have hγ : γ = 0 := by linear_combination a4 + hα
      simp [hα, hβ, hγ] at hne
    · have hα : α = 0 := by linear_combination (3 / 2 : ℂ) * a3 - a2 + (1 / 2 : ℂ) * a4
      have hβ : β = 0 := by linear_combination (1 / 3 : ℂ) * a2 - (1 / 3 : ℂ) * hα
      have hγ : γ = 0 := by linear_combination (1 / 3 : ℂ) * a4 - (1 / 3 : ℂ) * hα
      simp [hα, hβ, hγ] at hne
  have huv : ∀ z, u z = -ε * v z := by
    intro z
    have h1 := wS z
    rw [hwv, vS] at h1
    exact (mul_left_cancel₀ (pow_ne_zero k (ne_zero z)) h1).symm
  have hfin : ∀ z, (1 + ε) * v z = 0 := by
    intro z
    have h1 := huv (T • z)
    rw [uT, vT, hwv, huv] at h1
    linear_combination h1 + v z * hε
  rcases hε' with rfl | rfl
  · intro z
    have h1 := hfin z
    have h2 : (2 : ℂ) * v z = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · -- a modular form of level one
    obtain ⟨p, j, hp1, hj, hp2⟩ : ∃ p j : ℕ, k = 12 * p + j ∧ j < 12 ∧ p < n₀ := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, 4, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    have hp3 : (p : ℝ) + 1 ≤ n₀ := by exact_mod_cast hp2
    have hd := (dv.mono_strip (R' := 1 / 2) (by norm_num)).mul (Dec.inv_discriminant p (1 / 2))
    have hzero := eq_zero_of_levelOne (j := j)
      (f := fun z ↦ v z * (ModularForm.discriminant z ^ p)⁻¹) hj
      (hvh.mul ((hol_discriminant.pow p).inv fun z ↦
        pow_ne_zero p (ModularForm.discriminant_ne_zero z)))
      (fun z ↦ by simp only [vT, hwv, discriminant_T_smul])
      (fun z ↦ by
        have hz : (z : ℂ) ≠ 0 := ne_zero z
        have hΔ := ModularForm.discriminant_ne_zero z
        simp only [vS, discriminant_S_smul]
        rw [hp1, pow_add, mul_pow, ← pow_mul]
        field_simp)
      (by
        have h1 : 0 < 2 * π * (n₀ - p) := mul_pos (by positivity) (by linarith)
        rw [hc]; linarith) hd
    intro z
    have h1 := congrFun hzero z
    simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h1
    exact h1.resolve_right (pow_ne_zero p (ModularForm.discriminant_ne_zero z))

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
