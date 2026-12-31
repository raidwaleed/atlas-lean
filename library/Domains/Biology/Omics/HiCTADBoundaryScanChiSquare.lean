/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HiCTADBoundaryScan
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Independence.SequenceConsequences
import MathlibExt.Probability.Statistics.Slutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Chi-square limit of the TAD boundary scan

The three disjoint regions give three asymptotically independent standard normal scores.
Subtracting the squared pooled score removes the component in the direction of the square
roots of their relative sizes. The limiting orthogonal complement has dimension two.
-/

open MeasureTheory ProbabilityTheory Filter Topology Module
open scoped Real RealInnerProductSpace

namespace WantedExt.Biology.HiCTADBoundaryScanWanted

open Domains.Biology.Omics.HiCTADBoundaryScan

noncomputable section

private abbrev Scores := EuclideanSpace ℝ (Fin 3)

private def region (n m : ℕ) : Fin 3 → Finset (ℕ × ℕ) :=
  ![firstDomain n m, crossRect n m, secondDomain n m]

private def share (t : ℝ) : Fin 3 → ℝ := ![t ^ 2, 2 * t * (1 - t), (1 - t) ^ 2]

private def weights (n m : ℕ) : Scores :=
  WithLp.toLp 2 fun i => √(((region n m i).card : ℝ) / (upperTriangle n).card)

private def limitWeights (t : ℝ) : Scores := WithLp.toLp 2 fun i => √(share t i)

private def score (z : ℕ × ℕ → ℝ) (s : Finset (ℕ × ℕ)) : ℝ :=
  (√s.card)⁻¹ * blockSum z s

private def scores (z : ℕ × ℕ → ℝ) (n m : ℕ) : Scores :=
  WithLp.toLp 2 fun i => score z (region n m i)

private def contrast (x : Scores × Scores) : ℝ := ‖x.1‖ ^ 2 - ⟪x.2, x.1⟫ ^ 2

private theorem sizes_and_weights {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    (∀ i, Tendsto (fun n => (region n (m n) i).card) atTop atTop) ∧
    Tendsto (fun n => weights n (m n)) atTop (𝓝 (limitWeights t)) ∧ ‖limitWeights t‖ = 1 := by
  have hN : Tendsto (fun n => ((upperTriangle n).card : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [card_upperTriangle]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hr := tendsto_rowShare ht₀ ht₁ hm
  have ht : 0 < 2 - t := by linarith
  have ha : Tendsto (fun n => ((firstDomain n (m n)).card : ℝ) / (upperTriangle n).card)
      atTop (𝓝 (t ^ 2)) := by
    have h := (tendsto_firstShare ht₀ ht₁ hm).mul hr
    rw [show t / (2 - t) * (t * (2 - t)) = t ^ 2 by field_simp] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (lt_mem_nhds (mul_pos ht₀ ht))] with n hn
    refine div_mul_div_cancel₀ ?_
    intro he
    simp [he] at hn
  have hsize : ∀ i, Tendsto (fun n => ((region n (m n) i).card : ℝ) / (upperTriangle n).card)
      atTop (𝓝 (share t i)) := by
    intro i
    fin_cases i
    · exact ha
    · have h := hr.sub ha
      rw [show t * (2 - t) - t ^ 2 = 2 * t * (1 - t) by ring] at h
      refine h.congr fun n => ?_
      rw [card_firstDomain_union_crossRect, add_div, add_sub_cancel_left]
      rfl
    · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
      rw [show 1 - t * (2 - t) = (1 - t) ^ 2 by ring] at h
      refine h.congr' ?_
      filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
      rw [← div_self hn.ne', ← sub_div, card_firstDomain_union_crossRect]
      congr 1
      rw [card_upperTriangle_eq_add n (m n), add_sub_cancel_left]
      rfl
  have hp : ∀ i, 0 < share t i := by
    have : 0 < 1 - t := sub_pos.mpr ht₁
    intro i
    fin_cases i
    · exact pow_pos ht₀ 2
    · exact mul_pos (mul_pos zero_lt_two ht₀) this
    · exact pow_pos this 2
  refine ⟨fun i => ?_, ?_, ?_⟩
  · apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine ((hsize i).pos_mul_atTop (hp i) hN).congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp
    exact tendsto_pi_nhds.mpr fun i => (hsize i).sqrt
  · apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    have hs (i : Fin 3) : (limitWeights t i) ^ 2 = share t i := Real.sq_sqrt (hp i).le
    simp only [hs, Fin.sum_univ_three]
    simp [share]
    ring

private theorem contrast_hasLaw {w : Scores} (hw : ‖w‖ = 1) :
    HasLaw (fun x => contrast (x, w)) (chiSquareMeasure 2) (stdGaussian Scores) := by
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (by simp [hw])
  have hd : finrank ℝ (ℝ ∙ w)ᗮ = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [finrank_span_singleton hw', Scores]
  refine ⟨by unfold contrast; fun_prop, ?_⟩
  have h := stdGaussian_map_norm_sq_starProjection (ℝ ∙ w)ᗮ (by omega)
  rw [hd] at h
  refine Eq.trans (Measure.map_congr (ae_of_all _ fun x => ?_)) h
  change ‖x‖ ^ 2 - ⟪w, x⟫ ^ 2 = _
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection x (ℝ ∙ w),
    Submodule.starProjection_unit_singleton ℝ hw, norm_smul, hw, mul_one, Real.norm_eq_abs,
    sq_abs, add_sub_cancel_left]

private theorem contrast_eq (x : ℕ × ℕ → ℝ) (μ v : ℝ) (hv : 0 < v) {n m : ℕ}
    (hp : ∀ i, 0 < (region n m i).card) :
    contrast (scores (fun p => (x p - μ) / √v) n m, weights n m) =
      2 * scanStatistic x n m v := by
  let z := fun p => (x p - μ) / √v
  have hp' (i) : (0 : ℝ) < (region n m i).card := by exact_mod_cast hp i
  have ha : (0 : ℝ) < (firstDomain n m).card := hp' 0
  have hb : (0 : ℝ) < (crossRect n m).card := hp' 1
  have hc : (0 : ℝ) < (secondDomain n m).card := hp' 2
  have hm : 0 < m ∧ m < n := by
    obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp (show 0 < (crossRect n m).card from hp 1)
    simp only [crossRect, upperTriangle, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hij
    omega
  have hN : (0 : ℝ) < (upperTriangle n).card := by
    rw [card_upperTriangle_eq_add n m]
    positivity
  have hs (s : Finset (ℕ × ℕ)) (h : (0 : ℝ) < s.card) :
      score z s ^ 2 = (blockSum x s ^ 2 / s.card - 2 * μ * blockSum x s + s.card * μ ^ 2) / v := by
    have he : blockSum z s = (blockSum x s - s.card * μ) / √v := by
      simp [z, blockSum, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [score, he, mul_pow, inv_pow, div_pow, Real.sq_sqrt h.le, Real.sq_sqrt hv.le]
    field_simp
    ring
  have hpool : ⟪weights n m, scores z n m⟫ = score z (upperTriangle n) := by
    have he (s : Finset (ℕ × ℕ)) (h : (0 : ℝ) < s.card) :
        score z s * √((s.card : ℝ) / (upperTriangle n).card) =
          (√(upperTriangle n).card)⁻¹ * blockSum z s := by
      rw [score, Real.sqrt_div h.le]
      field_simp
    simp only [weights, scores, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, he _ (hp' _),
      ← Finset.mul_sum, Fin.sum_univ_three]
    rw [score, blockSum_upperTriangle z n m]
    rfl
  change ‖scores z n m‖ ^ 2 - ⟪weights n m, scores z n m⟫ ^ 2 = _
  rw [hpool, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change score z (firstDomain n m) ^ 2 + score z (crossRect n m) ^ 2 +
    score z (secondDomain n m) ^ 2 - _ = _
  rw [hs _ ha, hs _ hb, hs _ hc, hs _ hN, scanStatistic_eq x hm.1 hm.2,
    blockSum_upperTriangle x n m, card_upperTriangle_eq_add n m]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem scores_clt {Z : ℕ × ℕ → Ω → ℝ} (hZ : ∀ p, Measurable (Z p))
    (hind : iIndepFun Z P) (hid : ∀ p, IdentDistrib (Z p) (Z (1, 1)) P P)
    (h0 : ∫ ω, Z (1, 1) ω ∂P = 0) (h1 : ∫ ω, Z (1, 1) ω ^ 2 ∂P = 1)
    {m : ℕ → ℕ} (hs : ∀ i, Tendsto (fun n => (region n (m n) i).card) atTop atTop) :
    TendstoInDistribution (fun n ω => scores (fun p => Z p ω) n (m n)) atTop id
      (fun _ => P) (stdGaussian Scores) := by
  let B := fun n => region n (m n)
  let U := fun n i ω => score (fun p => Z p ω) (B n i)
  have hU (n i) : Measurable (U n i) :=
    (Finset.measurable_fun_sum _ fun p _ => hZ p).const_mul _
  have hblock (n : ℕ) : iIndepFun (U n) P := by
    have hd : Pairwise (Function.onFun Disjoint (fun i => (B n i : Set (ℕ × ℕ)))) := by
      have ha := disjoint_firstDomain_crossRect n (m n)
      obtain ⟨hb, hc⟩ := Finset.disjoint_union_left.mp (disjoint_union_secondDomain n (m n))
      intro i j hij
      apply Finset.disjoint_coe.mpr
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (hij rfl)
        | exact ha | exact ha.symm | exact hb | exact hb.symm | exact hc | exact hc.symm
    have hi := CDIS.iIndep_biSup_of_pairwise_disjoint (fun p => (hZ p).comap_le) hind hd
    apply iIndep_of_iIndep_of_le hi
    intro i
    exact ((Finset.measurable_fun_sum (B n i) fun p hp =>
      (comap_measurable (Z p)).mono (le_iSup₂_of_le p (Finset.mem_coe.mpr hp) le_rfl) le_rfl
      ).const_mul _).comap_le
  refine ⟨fun n => ?_, aemeasurable_id, ?_⟩
  · exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
      (Measurable.of_eval (f := fun ω i => U n i ω) (hU n))).aemeasurable
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun y => ?_
  change Tendsto (fun n => charFun (P.map (fun ω => WithLp.toLp 2 (fun i => U n i ω))) y)
    atTop (𝓝 (charFun ((stdGaussian Scores).map id) y))
  have hprod (n : ℕ) := (iIndepFun_iff_charFun_pi (fun i => (hU n i).aemeasurable)).mp
    (hblock n) y
  rw [Measure.map_id, ← map_pi_eq_stdGaussian, charFun_pi]
  simp_rw [hprod]
  refine tendsto_finsetProd _ fun i _ => ?_
  have he (n : ℕ) : charFun (P.map (U n i)) (y i) =
      charFun (P.map (Z (1, 1))) ((√(B n i).card)⁻¹ * y i) ^ (B n i).card := by
    unfold U score blockSum
    rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun p _ => (hZ p).aemeasurable),
      (hind.restrict _).charFun_map_fun_finsetSum_eq_prod (fun p _ => (hZ p).aemeasurable)]
    simp [fun p => (hid p).map_eq]
  simp_rw [he]
  simpa [charFun_gaussianReal, neg_div, Function.comp_def, B] using
    (tendsto_charFun_inv_sqrt_mul_pow (hZ (1, 1)).aemeasurable h0 h1 (y i)).comp (hs i)

/-- **Chi-square limit of the scan statistic.** Let `P` be a probability measure and
`0 < t < 1`. Let `X (i, j)`, `(i, j) ∈ ℕ × ℕ`, be measurable, independent real counts, each
distributed as `X (1, 1)`, with `X (1, 1)` square integrable and of positive variance `σ₀²`. Let
the boundaries `m n` satisfy `m n / n → t`, and let `Y` have the chi-square law with `2` degrees
of freedom under a probability measure `P'`. Then `2 Z_{m n}`, with null variance `σ₀²`,
converges in distribution to `Y`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 1, display (1) and the remark
after it on the chi-square law. -/
public theorem tendstoInDistribution_two_mul_scanStatistic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (X : ℕ × ℕ → Ω → ℝ) (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hident : ∀ p, IdentDistrib (X p) (X (1, 1)) P P)
    (hL2 : MemLp (X (1, 1)) 2 P) (hvar : 0 < variance (X (1, 1)) P)
    (m : ℕ → ℕ) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → ℝ)
    (hY : HasLaw Y (chiSquareMeasure 2) P') :
    TendstoInDistribution
      (fun n ω => 2 * scanStatistic (fun p => X p ω) n (m n) (variance (X (1, 1)) P))
      atTop Y (fun _ => P) P' := by
  obtain ⟨hs, hw, hu⟩ := sizes_and_weights ht₀ ht₁ hm
  let f := fun x : ℝ => (x - ∫ ω, X (1, 1) ω ∂P) / √(variance (X (1, 1)) P)
  have hf : Measurable f := by unfold f; fun_prop
  have h0 : ∫ ω, f (X (1, 1) ω) ∂P = 0 := by
    unfold f
    rw [integral_div, integral_sub (hL2.integrable (by norm_num)) (integrable_const _)]
    simp
  have h1 : ∫ ω, f (X (1, 1) ω) ^ 2 ∂P = 1 := by
    simp only [f, div_pow, Real.sq_sqrt hvar.le]
    rw [integral_div, ← variance_eq_integral (hX _).aemeasurable, div_self hvar.ne']
  have h := scores_clt (fun p => hf.comp (hX p)) (hind.comp (fun _ => f) (fun _ => hf))
    (fun p => (hident p).comp hf) h0 h1 hs
  have hlim := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := contrast) (by unfold contrast; fun_prop) (tendstoInMeasure_const_of_tendsto hw)
    (fun _ => aemeasurable_const)
  refine (hlim.congr_hasLaw (contrast_hasLaw hu) hY).congr_eventually ?_ ?_
  · intro n
    unfold scanStatistic blockSum
    fun_prop
  · have hp : ∀ᶠ n in atTop, ∀ i, 0 < (region n (m n) i).card :=
      eventually_all.mpr fun i => (hs i).eventually (eventually_gt_atTop 0)
    filter_upwards [hp] with n hn
    exact ae_of_all _ fun ω => contrast_eq (fun p => X p ω) _ _ hvar hn

end

end WantedExt.Biology.HiCTADBoundaryScanWanted
