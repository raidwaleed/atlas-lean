/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.BalancedShell
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform derivative bounds after balancing an annulus

On the support of the correcting profile the radial integral can be truncated to a fixed
compact window. The derivatives in the spatial variable then have no singular parameter.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q f : E → ℝ} {C : ℝ}

private def window : Set ℝ := Icc (-4) 4 ∩ {t : ℝ | 1 / 4 ≤ |t|}

private lemma window_compact : IsCompact window :=
  isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)

private lemma window_ne {t : ℝ} (ht : t ∈ window) : t ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht.2)

private noncomputable def truncated (f : E → ℝ) (x : E) : ℝ :=
  ∫ t in window, (t ^ 2)⁻¹ • f (t • x)

private lemma truncated_eq {x : E} (hx : ‖x‖ ∈ Icc (1 : ℝ) 2)
    (hs : tsupport f ⊆ {y | ‖y‖ ∈ Icc (1 / 2 : ℝ) 3}) : truncated f x = lineMoment f x := by
  unfold truncated lineMoment
  simp only [smul_eq_mul, inv_mul_eq_div]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hz : f (t • x) = 0 := by
    by_contra hn
    have h : ‖t • x‖ ∈ Icc (1 / 2 : ℝ) 3 := hs (subset_tsupport f hn)
    rw [norm_smul, Real.norm_eq_abs] at h
    apply ht
    have h₁ := mul_le_mul_of_nonneg_left hx.1 (abs_nonneg t)
    have h₂ := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg t)
    exact ⟨abs_le.mp (by linarith [h.2]), by change 1 / 4 ≤ |t|; linarith [h.1]⟩
  rw [hz, zero_div]

private lemma truncated_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (truncated f) := by
  let F := fun (x : E) (t : ℝ) ↦ (t ^ 2)⁻¹ • f (t • x)
  have hc : ContDiffOn ℝ ∞ F.uncurry (univ ×ˢ window) := by
    have h : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ (p.2 ^ 2)⁻¹) (univ ×ˢ window) :=
      (contDiff_snd.pow 2).contDiffOn.inv fun _ hp ↦ pow_ne_zero _ (window_ne hp.2)
    exact h.smul (hf.comp (contDiff_snd.smul contDiff_fst)).contDiffOn
  exact contDiffOn_univ.mp (hc.parametric_integral (f := F) (μ := volume) isOpen_univ
    window_compact Subset.rfl window_compact.measure_ne_top)

private lemma truncated_bound (hf : ContDiff ℝ ∞ f)
    (h : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C) {n : ℕ} (hn : n ≤ 3) (x : E) :
    ‖iteratedFDeriv ℝ n (truncated f) x‖ ≤ 16 * 4 ^ 3 * C * volume.real window := by
  let F := fun (x : E) (t : ℝ) ↦ (t ^ 2)⁻¹ • f (t • x)
  let P := fun (x : E) (t : ℝ) ↦ ftaylorSeries ℝ (fun y ↦ F y t) x
  have hd (y : E) (t : ℝ) (i : ℕ) : P y t i =
      (t ^ 2)⁻¹ • t ^ i • iteratedFDeriv ℝ i f (t • y) := by
    have hc : ContDiff ℝ i (fun z ↦ f (t • z)) := (hf.comp (contDiff_const.smul
      contDiff_id)).of_le (by simp)
    dsimp only [P, ftaylorSeries, F]
    rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt,
      iteratedFDeriv_comp_const_smul t (hf.of_le (by simp))]
  have hb (y : E) (t : ℝ) (ht : t ∈ window) (i : ℕ) (hi : i ≤ 3) :
      ‖P y t i‖ ≤ 16 * 4 ^ 3 * C := by
    have hlow : (1 / 4 : ℝ) ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact ht.2)
    have hti : (t ^ 2)⁻¹ ≤ 16 := by
      rw [← one_div]
      exact (one_div_le_one_div_of_le (by norm_num) hlow).trans_eq (by norm_num)
    have ht' : |t| ^ i ≤ (4 : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht.1) i).trans
        (pow_le_pow_right₀ (by norm_num) hi)
    rw [hd, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (t ^ 2)⁻¹),
      Real.norm_eq_abs, abs_pow, ← mul_assoc]
    gcongr
    exact h i hi _
  have hT : HasFTaylorSeriesUpToOn 3 (truncated f) (fun y i ↦ ∫ t in window, P y t i) univ := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (F := F) (p := P)
      (bound := fun _ _ ↦ 16 * 4 ^ 3 * C) isOpen_univ
    · intro y _ i _
      have hi := hf.continuous_iteratedFDeriv (m := i) (by simp)
      simp_rw [hd]
      exact (measurable_id.pow_const 2).inv.aestronglyMeasurable.smul
        ((measurable_id.pow_const i).aestronglyMeasurable.smul
          (hi.comp (continuous_id.smul continuous_const)).aestronglyMeasurable)
    · exact ae_restrict_of_forall_mem window_compact.measurableSet fun t ht y _ i hi ↦
        hb y t ht i (by exact_mod_cast hi)
    · exact fun _ _ ↦ integrableOn_const window_compact.measure_ne_top
    · exact Eventually.of_forall fun t ↦ (((hf.comp (contDiff_const.smul contDiff_id)).const_smul
        ((t ^ 2)⁻¹)).of_le (by simp)).ftaylorSeries.hasFTaylorSeriesUpToOn _
  rw [← (hasFTaylorSeriesUpToOn_univ_iff.mp hT).eq_iteratedFDeriv (m := n)
    (by exact_mod_cast hn) x]
  exact norm_setIntegral_le_of_norm_le_const window_compact.measure_lt_top
    fun t ht ↦ hb x t ht n hn

private lemma product_bound {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)
    (h : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (g : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i q x‖ ≤ B) {n : ℕ} (hn : n ≤ 3) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * q y) x‖ ≤ 8 * A * B := by
  refine (norm_iteratedFDeriv_mul_le hf hq x (by simp : (n : WithTop ℕ∞) ≤ ∞)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
      gcongr
      · exact h i hi' x
      · exact g _ ((Nat.sub_le n i).trans hn) x
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
        Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ n ≤ 8 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans
        (by norm_num)
      gcongr

private lemma norm_profile_smooth (hq : ContDiff ℝ ∞ q)
    (hq' : tsupport q ⊆ {x | ‖x‖ ∈ Icc (1 : ℝ) 2}) :
    ContDiff ℝ ∞ (fun x ↦ q x * ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hn : (0 : E) ∉ tsupport q := fun h ↦ by
      have : 1 ≤ ‖(0 : E)‖ := (hq' h).1
      norm_num at this
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]
  exact hq.contDiffAt.mul (contDiffAt_id.norm ℝ hx)

private lemma balance_eq_sub (f q : E → ℝ) (m : ℝ)
    (hs : tsupport f ⊆ {x | ‖x‖ ∈ Icc (1 / 2 : ℝ) 3})
    (hq' : tsupport q ⊆ {x | ‖x‖ ∈ Icc (1 : ℝ) 2}) :
    balance f q m = -f - (m • (fun x ↦ q x * ‖x‖) - fun x ↦ q x * truncated f x) := by
  funext x
  simp only [balance, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : q x = 0
  · simp [hx]
  rw [truncated_eq (hq' (subset_tsupport q hx)) hs]
  ring

/-- On the fixed annulus of radii `1/2` and `3`, balancing preserves uniform bounds
through order three. The smooth profile is fixed, supported where `1 ≤ ‖x‖ ≤ 2`, and
the nonnegative bound is uniform over all smooth inputs supported on that annulus and
bounded through order three by `C ≥ 0`, with prescribed moments of modulus at most `M ≥ 0`. -/
public theorem exists_balance_bound [FiniteDimensional ℝ E] (hq : ContDiff ℝ ∞ q)
    (hq' : tsupport q ⊆ {x | ‖x‖ ∈ Icc (1 : ℝ) 2}) (hC : 0 ≤ C) {M : ℝ} (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ {x | ‖x‖ ∈ Icc (1 / 2 : ℝ) 3} →
      (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C) → ∀ m : ℝ, |m| ≤ M →
      ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i (balance f q m) x‖ ≤ D := by
  have hc : HasCompactSupport q := (isCompact_closedBall (0 : E) 2).of_isClosed_subset
    (isClosed_tsupport q) fun x hx ↦ mem_closedBall_zero_iff.mpr (hq' hx).2
  let r := fun x ↦ q x * ‖x‖
  have hr : ContDiff ℝ ∞ r := norm_profile_smooth hq hq'
  have hrc : HasCompactSupport r := hc.of_isClosed_subset (isClosed_tsupport r)
    tsupport_mul_subset_left
  obtain ⟨A, ha, hqa⟩ := hc.exists_bound_iteratedFDeriv hq 3
  obtain ⟨B, hb, hrb⟩ := hrc.exists_bound_iteratedFDeriv hr 3
  let W := 16 * 4 ^ 3 * C * volume.real window
  have hw : 0 ≤ W := by unfold W; positivity
  refine ⟨C + (M * B + 8 * A * W), by positivity, ?_⟩
  intro f hf hs h m hm i hi x
  have htr := truncated_smooth hf
  have hqr : ContDiff ℝ ∞ (fun x ↦ q x * truncated f x) := hq.mul htr
  have hmr : ContDiff ℝ ∞ (m • r) := hr.const_smul m
  have hneg : ContDiff ℝ ∞ (-f) := hf.neg
  have hdiff : ContDiff ℝ ∞ (m • r - fun x ↦ q x * truncated f x) := hmr.sub hqr
  rw [balance_eq_sub f q m hs hq', iteratedFDeriv_sub_apply (i := i)
    (hneg.contDiffAt.of_le (by simp)) (hdiff.contDiffAt.of_le (by simp)),
    iteratedFDeriv_neg_apply, iteratedFDeriv_sub_apply (i := i) (hmr.contDiffAt.of_le (by simp))
      (hqr.contDiffAt.of_le (by simp))]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_neg]; exact h i hi x
  · rw [iteratedFDeriv_const_smul_apply (hr.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul hm (hrb i hi x) (norm_nonneg _) hM
  · exact product_bound ha hw hq htr hqa (fun j hj y ↦ truncated_bound hf h hj y) hi x

end FractalUncertainty
