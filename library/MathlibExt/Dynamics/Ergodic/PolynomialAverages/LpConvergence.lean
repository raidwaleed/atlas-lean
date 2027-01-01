/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.MeasurePreservingPowers
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Norm convergence of bilinear polynomial averages in `L^p`

Let `T` be an invertible transformation preserving a measure `μ`, and let `p₁`, `p₂` be polynomial
sequences of integers whose difference is not constant.

## Main definitions and results

* `complexAvg T p₁ p₂ f g K`: the averages over `n < K` of `f (T ^ (p₁ n) x) * g (T ^ (p₂ n) x)`.
* `eLpNorm_complexAvg_le`: Hölder's inequality for these averages.
* `exists_tendsto_eLpNorm_complexAvg_sub`: for exponents `1 ≤ p` and `q₁, q₂ < ∞` with
  `q₁⁻¹ + q₂⁻¹ = p⁻¹` and `f ∈ L^{q₁}`, `g ∈ L^{q₂}`, the averages converge in `L^p`.
-/

@[expose] public section

namespace MathlibExt.Dynamics.PolynomialAverages

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal

universe u

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}

/-- The averages of `f (T ^ (p₁ n) x) * g (T ^ (p₂ n) x)` over `n < K`, for complex functions. -/
noncomputable def complexAvg (T : X ≃ᵐ X) (p₁ p₂ : ℕ → ℤ) (f g : X → ℂ) (K : ℕ) (x : X) : ℂ :=
  ((K : ℝ)⁻¹ : ℝ) * ∑ n ∈ range K, f (((T : X ≃ X) ^ p₁ n) x) * g (((T : X ≃ X) ^ p₂ n) x)

/-- For any measurable equivalence `T`, integer sequences `p₁`, `p₂`, complex functions `f`, `f'`,
`g`, `g'` and length `K`, the averages of `f`, `g` minus those of `f'`, `g'` are the averages of
`f - f'`, `g` plus those of `f'`, `g - g'`. -/
private lemma complexAvg_sub_complexAvg (p₁ p₂ : ℕ → ℤ) (f f' g g' : X → ℂ) (K : ℕ) :
    complexAvg T p₁ p₂ f g K - complexAvg T p₁ p₂ f' g' K =
      complexAvg T p₁ p₂ (f - f') g K + complexAvg T p₁ p₂ f' (g - g') K := by
  funext x
  simp [complexAvg, sub_mul, mul_sub]

private lemma complexAvg_eq_smul_sum (p₁ p₂ : ℕ → ℤ) (f g : X → ℂ) (K : ℕ) :
    complexAvg T p₁ p₂ f g K = (K : ℝ)⁻¹ • ∑ n ∈ range K,
      (f ∘ ⇑((T : X ≃ X) ^ p₁ n)) • (g ∘ ⇑((T : X ≃ X) ^ p₂ n)) := by
  funext x
  simp [complexAvg]

/-- **Hölder's inequality for the averages.** -/
lemma eLpNorm_complexAvg_le (hT : MeasurePreserving T μ μ) (p₁ p₂ : ℕ → ℤ) {p q₁ q₂ : ℝ≥0∞}
    [ENNReal.HolderTriple q₁ q₂ p] (hp : 1 ≤ p) {f g : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (K : ℕ) :
    eLpNorm (complexAvg T p₁ p₂ f g K) p μ ≤ eLpNorm f q₁ μ * eLpNorm g q₂ μ := by
  rw [complexAvg_eq_smul_sum]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hterm : ∀ n ∈ range K,
      eLpNorm ((f ∘ ⇑((T : X ≃ X) ^ p₁ n)) • (g ∘ ⇑((T : X ≃ X) ^ p₂ n))) p μ ≤
        eLpNorm f q₁ μ * eLpNorm g q₂ μ := by
    intro n _
    refine (eLpNorm_smul_le_mul_eLpNorm (p := q₁) (q := q₂)
      (hf.comp_measurePreserving (measurePreserving_zpow hT _))
      (hg.comp_measurePreserving (measurePreserving_zpow hT _))).trans ?_
    rw [eLpNorm_comp_measurePreserving hf (measurePreserving_zpow hT _),
      eLpNorm_comp_measurePreserving hg (measurePreserving_zpow hT _)]
  rw [eLpNorm_const_smul]
  have hK' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 : ‖(K : ℝ)⁻¹‖ₑ = (K : ℝ≥0∞)⁻¹ := by
    rw [eNorm_inv (by exact_mod_cast hK.ne')]
    simp
  rw [h1]
  calc _ ≤ (K : ℝ≥0∞)⁻¹ * ∑ _n ∈ range K, eLpNorm f q₁ μ * eLpNorm g q₂ μ := by
        gcongr
        exact (eLpNorm_sum_le hp).trans (sum_le_sum hterm)
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hK' (ENNReal.natCast_ne_top K), one_mul]

private lemma aestronglyMeasurable_complexAvg (hT : MeasurePreserving T μ μ) (p₁ p₂ : ℕ → ℤ)
    {f g : X → ℂ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (K : ℕ) :
    AEStronglyMeasurable (complexAvg T p₁ p₂ f g K) μ := by
  rw [complexAvg_eq_smul_sum]
  exact (Finset.aestronglyMeasurable_sum _ fun n _ =>
    (hf.comp_measurePreserving (measurePreserving_zpow hT _)).smul
      (hg.comp_measurePreserving (measurePreserving_zpow hT _))).const_smul _

/-- The averages of bounded integrable real functions are Cauchy in `L¹`, stated with the Lebesgue
integral of the extended norm. -/
private lemma tendsto_lintegral_bilinearAvg_sub (hT : MeasurePreserving T μ μ) {e : ℕ}
    {p₁ p₂ : ℕ → ℤ} (hp₁ : IsPolySeq e p₁) (hp₂ : IsPolySeq e p₂) (hnc : ¬ IsPolySeq 0 (p₂ - p₁))
    {u v : X → ℝ} (hu : Measurable u) (hub : ∃ C, ∀ x, |u x| ≤ C) (hui : Integrable u μ)
    (hv : Measurable v) (hvb : ∃ C, ∀ x, |v x| ≤ C) (hvi : Integrable v μ) :
    Tendsto (fun k : ℕ × ℕ =>
      ∫⁻ x, ‖bilinearAvg T p₁ p₂ u v k.1 x - bilinearAvg T p₁ p₂ u v k.2 x‖ₑ ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ × ℕ =>
      ∫ x, |bilinearAvg T p₁ p₂ u v k.1 x - bilinearAvg T p₁ p₂ u v k.2 x| ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_integral_abs_bilinearAvg_sub_le hT hp₁ hp₂ hnc hu hub hui hv hvb hvi
      (half_pos hε)
    filter_upwards [eventually_ge_atTop (K₀, K₀)] with k hk
    have h2 := hK₀ k.1 hk.1 k.2 hk.2
    rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun x => abs_nonneg _)]
    linarith
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  refine h2.congr fun k => ?_
  exact ofReal_integral_norm_eq_lintegral_eNorm
    ((integrable_bilinearAvg hT hu hub hvi k.1).sub (integrable_bilinearAvg hT hu hub hvi k.2))

/-- The averages of bounded integrable complex functions are Cauchy in `L¹`. -/
private lemma tendsto_lintegral_complexAvg_sub (hT : MeasurePreserving T μ μ) {e : ℕ}
    {p₁ p₂ : ℕ → ℤ} (hp₁ : IsPolySeq e p₁) (hp₂ : IsPolySeq e p₂) (hnc : ¬ IsPolySeq 0 (p₂ - p₁))
    {f g : X → ℂ} (hf : Measurable f) (hfb : ∃ C, ∀ x, ‖f x‖ ≤ C) (hfi : Integrable f μ)
    (hg : Measurable g) (hgb : ∃ C, ∀ x, ‖g x‖ ≤ C) (hgi : Integrable g μ) :
    Tendsto (fun k : ℕ × ℕ =>
      ∫⁻ x, ‖complexAvg T p₁ p₂ f g k.1 x - complexAvg T p₁ p₂ f g k.2 x‖ₑ ∂μ) atTop (𝓝 0) := by
  let D (u v : X → ℝ) (k : ℕ × ℕ) (x : X) : ℝ :=
    bilinearAvg T p₁ p₂ u v k.1 x - bilinearAvg T p₁ p₂ u v k.2 x
  have hre : ∀ {h : X → ℂ}, (∃ C, ∀ x, ‖h x‖ ≤ C) → ∃ C, ∀ x, |(h x).re| ≤ C :=
    fun hh => hh.imp fun C hC x => (Complex.abs_re_le_norm _).trans (hC x)
  have him : ∀ {h : X → ℂ}, (∃ C, ∀ x, ‖h x‖ ≤ C) → ∃ C, ∀ x, |(h x).im| ≤ C :=
    fun hh => hh.imp fun C hC x => (Complex.abs_im_le_norm _).trans (hC x)
  have hfr := Complex.measurable_re.comp hf
  have hfm := Complex.measurable_im.comp hf
  have hgr := Complex.measurable_re.comp hg
  have hgm := Complex.measurable_im.comp hg
  have hlim := fun {u v : X → ℝ} =>
    tendsto_lintegral_bilinearAvg_sub (u := u) (v := v) hT hp₁ hp₂ hnc
  have hsum := (((hlim hfr (hre hfb) hfi.re hgr (hre hgb) hgi.re).add
    (hlim hfm (him hfb) hfi.im hgm (him hgb) hgi.im)).add
    (hlim hfr (hre hfb) hfi.re hgm (him hgb) hgi.im)).add
    (hlim hfm (him hfb) hfi.im hgr (hre hgb) hgi.re)
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    fun k => ?_
  have hm : ∀ {u v : X → ℝ}, Measurable u → Measurable v → Measurable fun x => ‖D u v k x‖ₑ :=
    fun hu hv => ((measurable_bilinearAvg hu hv k.1).sub (measurable_bilinearAvg hu hv k.2)).eNorm
  simp only
  rw [← lintegral_add_right _ (hm hfm hgm), ← lintegral_add_right _ (hm hfr hgm),
    ← lintegral_add_right _ (hm hfm hgr)]
  refine lintegral_mono fun x => ?_
  have hD : complexAvg T p₁ p₂ f g k.1 x - complexAvg T p₁ p₂ f g k.2 x =
      D (Complex.re ∘ f) (Complex.re ∘ g) k x + -D (Complex.im ∘ f) (Complex.im ∘ g) k x +
        D (Complex.re ∘ f) (Complex.im ∘ g) k x * Complex.I +
          D (Complex.im ∘ f) (Complex.re ∘ g) k x * Complex.I := by
    simp only [Complex.ext_iff, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_sum, Complex.im_sum, D, complexAvg,
      bilinearAvg, sum_add_distrib, sum_sub_distrib, Function.comp_apply]
    constructor <;> ring
  rw [hD]
  exact eNorm_add₄_le.trans_eq (by simp [← ofReal_norm]; rfl)

/-- The averages of bounded integrable functions are Cauchy in `L^p` for `1 ≤ p < ∞`. -/
private lemma tendsto_eLpNorm_complexAvg_sub_of_bounded (hT : MeasurePreserving T μ μ) {e : ℕ}
    {p₁ p₂ : ℕ → ℤ} (hp₁ : IsPolySeq e p₁) (hp₂ : IsPolySeq e p₂)
    (hnc : ¬ IsPolySeq 0 (p₂ - p₁)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f g : X → ℂ}
    (hf : Measurable f) (hfb : ∃ C, ∀ x, ‖f x‖ ≤ C) (hfi : Integrable f μ) (hg : Measurable g)
    (hgb : ∃ C, ∀ x, ‖g x‖ ≤ C) (hgi : Integrable g μ) :
    Tendsto (fun k : ℕ × ℕ =>
      eLpNorm (complexAvg T p₁ p₂ f g k.1 - complexAvg T p₁ p₂ f g k.2) p μ) atTop (𝓝 0) := by
  have h1 := tendsto_lintegral_complexAvg_sub hT hp₁ hp₂ hnc hf hfb hfi hg hgb hgi
  have hr : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp' hp
    simpa using this
  have hr0 : 0 < p.toReal := lt_of_lt_of_le one_pos hr
  -- an essential bound for the averages
  have hfm := hf.aestronglyMeasurable (μ := μ)
  have hgm := hg.aestronglyMeasurable (μ := μ)
  set B := eLpNorm f ∞ μ * eLpNorm g ∞ μ
  have hB : B ≠ ∞ := ENNReal.mul_ne_top
    (hfb.elim fun C hC => (memLp_top_of_bound hfm C (.of_forall hC)).eLpNorm_ne_top)
    (hgb.elim fun C hC => (memLp_top_of_bound hgm C (.of_forall hC)).eLpNorm_ne_top)
  set c : ℝ≥0∞ := (B + B) ^ (p.toReal - 1)
  have hctop : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.add_ne_top.2 ⟨hB, hB⟩)
  have h3 : Tendsto (fun k : ℕ × ℕ => (c * ∫⁻ x, ‖complexAvg T p₁ p₂ f g k.1 x -
      complexAvg T p₁ p₂ f g k.2 x‖ₑ ∂μ) ^ (1 / p.toReal)) atTop (𝓝 0) := by
    have h4 := (ENNReal.Tendsto.const_mul h1 (Or.inr hctop)).ennrpow_const (1 / p.toReal)
    rwa [mul_zero, ENNReal.zero_rpow_of_pos (by positivity)] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
    fun k => ?_
  have hmeas := (aestronglyMeasurable_complexAvg hT p₁ p₂ hfm hgm k.1).sub
    (aestronglyMeasurable_complexAvg hT p₁ p₂ hfm hgm k.2)
  have hbound := (eLpNorm_sub_le (μ := μ) le_top).trans (add_le_add
    (eLpNorm_complexAvg_le hT p₁ p₂ (q₁ := ∞) (q₂ := ∞) le_top hfm hgm k.1)
    (eLpNorm_complexAvg_le hT p₁ p₂ (q₁ := ∞) (q₂ := ∞) le_top hfm hgm k.2))
  rw [eLpNorm_exponent_top hmeas] at hbound
  simp only
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (one_pos.trans_le hp).ne' hp' hmeas]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [← lintegral_const_mul' _ _ hctop]
  refine lintegral_mono_ae ((ae_le_eLpNormEssSup (μ := μ)
    (f := complexAvg T p₁ p₂ f g k.1 - complexAvg T p₁ p₂ f g k.2)).mono fun x hx => ?_)
  rw [show p.toReal = p.toReal - 1 + 1 by ring, ENNReal.rpow_add_of_nonneg _ _ (by linarith)
    zero_le_one, ENNReal.rpow_one]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (hx.trans hbound) (by linarith)) _

/-- The averages of `f ∈ L^{q₁}` and `g ∈ L^{q₂}` are Cauchy in `L^p`. -/
private lemma tendsto_eLpNorm_complexAvg_sub (hT : MeasurePreserving T μ μ) {e : ℕ} {p₁ p₂ : ℕ → ℤ}
    (hp₁ : IsPolySeq e p₁) (hp₂ : IsPolySeq e p₂) (hnc : ¬ IsPolySeq 0 (p₂ - p₁))
    {p q₁ q₂ : ℝ≥0∞} [hpq : ENNReal.HolderTriple q₁ q₂ p] (hp : 1 ≤ p) (hq₁ : q₁ ≠ ∞) (hq₂ : q₂ ≠ ∞)
    {f g : X → ℂ} (hf : MemLp f q₁ μ) (hg : MemLp g q₂ μ) :
    Tendsto (fun k : ℕ × ℕ =>
      eLpNorm (complexAvg T p₁ p₂ f g k.1 - complexAvg T p₁ p₂ f g k.2) p μ) atTop (𝓝 0) := by
  have hq₁p := ENNReal.HolderTriple.le q₁ q₂ p
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq₁ hq₁p
  have hq₁0 : q₁ ≠ 0 := (one_pos.trans_le (hp.trans hq₁p)).ne'
  have hq₂0 : q₂ ≠ 0 := (one_pos.trans_le (hp.trans (ENNReal.HolderTriple.le q₂ q₁ p))).ne'
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε6 : ε / 3 / 2 ≠ 0 := by
    simp only [ne_eq, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨⟨hε.ne', by simp⟩, by simp⟩
  -- approximation by simple functions
  obtain ⟨δ₁, hδ₁, hδ₁g⟩ := ENNReal.exists_nnreal_pos_mul_lt hg.eLpNorm_ne_top hε6
  obtain ⟨f', hff', hf'⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hq₁
    (show (δ₁ : ℝ≥0∞) ≠ 0 by exact_mod_cast hδ₁.ne')
  obtain ⟨δ₂, hδ₂, hδ₂f⟩ := ENNReal.exists_nnreal_pos_mul_lt hf'.eLpNorm_ne_top hε6
  obtain ⟨g', hgg', hg'⟩ := hg.exists_simpleFunc_eLpNorm_sub_lt hq₂
    (show (δ₂ : ℝ≥0∞) ≠ 0 by exact_mod_cast hδ₂.ne')
  have happrox : ∀ K, eLpNorm (complexAvg T p₁ p₂ f g K - complexAvg T p₁ p₂ f' g' K) p μ ≤
      ε / 3 := by
    intro K
    rw [complexAvg_sub_complexAvg, ← ENNReal.add_halves (ε / 3)]
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_complexAvg_le hT p₁ p₂ (q₁ := q₁) (q₂ := q₂) hp
        (hf.sub hf').aestronglyMeasurable hg.aestronglyMeasurable K).trans ?_
      exact (mul_le_mul_left hff'.le _).trans hδ₁g.le
    · refine (eLpNorm_complexAvg_le hT p₁ p₂ (q₁ := q₁) (q₂ := q₂) hp
        hf'.aestronglyMeasurable (hg.sub hg').aestronglyMeasurable K).trans ?_
      rw [mul_comm]
      exact (mul_le_mul_left hgg'.le _).trans hδ₂f.le
  have hsimple := tendsto_eLpNorm_complexAvg_sub_of_bounded hT hp₁ hp₂ hnc hp hp' f'.measurable
    f'.exists_forall_norm_le ((SimpleFunc.memLp_iff_integrable hq₁).1 hf') g'.measurable
    g'.exists_forall_norm_le ((SimpleFunc.memLp_iff_integrable hq₂).1 hg')
  rw [ENNReal.tendsto_nhds_zero] at hsimple
  filter_upwards [hsimple (ε / 3) (ENNReal.div_pos hε.ne' (by simp))] with k hk
  have h2 : complexAvg T p₁ p₂ f g k.1 - complexAvg T p₁ p₂ f g k.2 =
      (complexAvg T p₁ p₂ f g k.1 - complexAvg T p₁ p₂ f' g' k.1) +
        (complexAvg T p₁ p₂ f' g' k.1 - complexAvg T p₁ p₂ f' g' k.2) -
          (complexAvg T p₁ p₂ f g k.2 - complexAvg T p₁ p₂ f' g' k.2) := by
    abel
  rw [h2, ← ENNReal.add_thirds ε]
  exact (eLpNorm_sub_le hp).trans
    (add_le_add ((eLpNorm_add_le hp).trans (add_le_add (happrox k.1) hk)) (happrox k.2))

/-- **Norm convergence of bilinear polynomial averages.** Let `T` be an invertible transformation
preserving the measure `μ`, let `p₁` and `p₂` be polynomial sequences of integers whose difference
is not constant, and let `1 ≤ p` and `q₁, q₂ < ∞` with `q₁⁻¹ + q₂⁻¹ = p⁻¹`. For `f ∈ L^{q₁}` and
`g ∈ L^{q₂}` the averages over `n < K` of `f (T ^ (p₁ n) x) * g (T ^ (p₂ n) x)` converge in
`L^p`. -/
theorem exists_tendsto_eLpNorm_complexAvg_sub (hT : MeasurePreserving T μ μ) {e : ℕ}
    {p₁ p₂ : ℕ → ℤ} (hp₁ : IsPolySeq e p₁) (hp₂ : IsPolySeq e p₂)
    (hnc : ¬ IsPolySeq 0 (p₂ - p₁)) {p q₁ q₂ : ℝ≥0∞} [ENNReal.HolderTriple q₁ q₂ p] (hp : 1 ≤ p)
    (hq₁ : q₁ ≠ ∞) (hq₂ : q₂ ≠ ∞) {f g : X → ℂ} (hf : MemLp f q₁ μ) (hg : MemLp g q₂ μ) :
    ∃ h : X → ℂ, MemLp h p μ ∧
      Tendsto (fun K => eLpNorm (complexAvg T p₁ p₂ f g K - h) p μ) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hmem : ∀ K, MemLp (complexAvg T p₁ p₂ f g K) p μ := fun K =>
    (memLp_iff_eLpNorm_of_ne_zero (one_pos.trans_le hp).ne').2
      ((eLpNorm_complexAvg_le hT p₁ p₂ (q₁ := q₁) (q₂ := q₂) hp hf.aestronglyMeasurable
        hg.aestronglyMeasurable K).trans_lt
          (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top))
  have hC : CauchySeq fun K => (hmem K).toLp (complexAvg T p₁ p₂ f g K) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_complexAvg_sub hT hp₁ hp₂ hnc hp hq₁ hq₂ hf hg)
    refine h1.congr fun k => ?_
    rw [Function.comp_apply, dist_edist, Lp.edist_toLp_toLp]
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hC
  rw [← Lp.toLp_coeFn h (Lp.memLp h), Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at hh
  exact ⟨h, Lp.memLp h, hh⟩

end MathlibExt.Dynamics.PolynomialAverages
