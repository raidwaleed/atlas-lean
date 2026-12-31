/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.ShellPoisson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform weights for sets porous on lines

The central moments have a summable majorant. The errors of translating the lines sum
by telescoping, uniformly in the base point and in the outermost frequency scale.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ContDiff Real

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonpositive smooth compactly supported weight vanishing at zero, with common bound
`C` on the first two derivatives, the error of Poisson extension per unit height, and the
negative part of the integrated Hessian per squared transverse length. -/
public structure RealWeight (C : ℝ) (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  nonpos : ∀ x, f x ≤ 0
  zero : f 0 = 0
  grad : ∀ x, ‖fderiv ℝ f x‖ ≤ C
  hess : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C
  average : ∀ x y, |lineAverage f x y - π * f x| ≤ C * ‖y‖
  line : ∀ θ : E, ‖θ‖ = 1 → ∀ x v : E,
    -C * ‖transverse θ v‖ ^ 2 ≤ ∫ t : ℝ, second f (x + t • θ) v v

variable {s : Finset ℕ} {f : ℕ → E → ℝ} {D : ℝ} {m : ℕ → ℝ}

omit [InnerProductSpace ℝ E] in
private lemma sum_cost {B : ℝ} (hm : ∑ n ∈ s, m n ≤ B) {A : ℝ} (hA : 0 ≤ A) (x : E) :
    (∑ n ∈ s, (m n + A * scaleError ‖x‖ (2 ^ n))) ≤ B + A * 56 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add hm (mul_le_mul_of_nonneg_left (sum_scaleError_le (norm_nonneg x) s) hA)

private lemma sum_average (h : ∀ n ∈ s, Shell (2 ^ n) D (m n) (f n))
    (hD : 0 ≤ D) (hpos : ∀ n ∈ s, 0 < m n) {B : ℝ} (hm : ∑ n ∈ s, m n ≤ B) (x y : E) :
    |lineAverage (fun z ↦ ∑ n ∈ s, f n z) x y - π * ∑ n ∈ s, f n x| ≤
      (B + 17 * π * D * 56) * ‖y‖ := by
  have he : lineAverage (fun z ↦ ∑ n ∈ s, f n z) x y =
      ∑ n ∈ s, lineAverage (f n) x y := by
    simp only [lineAverage, Finset.sum_mul]
    exact integral_finsetSum s (fun n hn ↦ (h n hn).integrable_average x y)
  rw [he, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun n hn ↦
    (h n hn).average_error (by positivity) hD (hpos n hn) x y)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_cost hm (by positivity) x) (norm_nonneg y)

private lemma sum_grad_eq (h : ∀ n ∈ s, Shell (2 ^ n) D (m n) (f n)) :
    fderiv ℝ (fun z ↦ ∑ n ∈ s, f n z) = fun x ↦ ∑ n ∈ s, fderiv ℝ (f n) x := by
  funext x
  exact fderiv_fun_sum fun n hn ↦ (h n hn).smooth.differentiable (by simp) x

private lemma sum_hess_eq (h : ∀ n ∈ s, Shell (2 ^ n) D (m n) (f n)) (x : E) :
    fderiv ℝ (fderiv ℝ (fun z ↦ ∑ n ∈ s, f n z)) x =
      ∑ n ∈ s, fderiv ℝ (fderiv ℝ (f n)) x := by
  rw [sum_grad_eq h]
  exact fderiv_fun_sum (A := fun n ↦ fderiv ℝ (f n)) fun n hn ↦
    ((h n hn).smooth.fderiv_right (m := 1) (by simp)).differentiable_one x

private lemma sum_line (h : ∀ n ∈ s, Shell (2 ^ n) D (m n) (f n))
    (hD : 0 ≤ D) (hpos : ∀ n ∈ s, 0 < m n) {B : ℝ} (hm : ∑ n ∈ s, m n ≤ B)
    {θ : E} (hθ : ‖θ‖ = 1) (x v : E) :
    -(B + 6 * D * 56) * ‖transverse θ v‖ ^ 2 ≤
      ∫ t : ℝ, second (fun z ↦ ∑ n ∈ s, f n z) (x + t • θ) v v := by
  let u := transverse θ v
  let y := transverse θ x
  have he (z : E) : second (fun z ↦ ∑ n ∈ s, f n z) z v v =
      ∑ n ∈ s, second (f n) z v v := by
    simp only [second, sum_hess_eq h, sum_apply]
  simp_rw [he]
  rw [integral_finsetSum s (fun n hn ↦
    integrable_line_second (h n hn).smooth (h n hn).outer hθ x v v)]
  have hcost := sum_cost hm (by positivity : 0 ≤ 6 * D) y
  refine (mul_le_mul_of_nonneg_right (neg_le_neg hcost) (sq_nonneg ‖u‖)).trans ?_
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [integral_second_transverse (h n hn).smooth (h n hn).outer hθ]
  exact (h n hn).line_lower (by positivity) hD (hpos n hn).le hθ
    (transverse_orthogonal hθ x) (transverse_orthogonal hθ v)

private lemma active_bound (h : ∀ n ∈ s, Shell (2 ^ n) D (m n) (f n))
    (hD : 0 ≤ D) (x : E) {n : ℕ} (hn : n ∈ s) :
    ‖fderiv ℝ (f n) x‖ ≤ 2 * D * scaleError ‖x‖ (2 ^ n) ∧
    ‖fderiv ℝ (fderiv ℝ (f n)) x‖ ≤ 2 * D * scaleError ‖x‖ (2 ^ n) := by
  have hR : 0 < (2 : ℝ) ^ n := by positivity
  by_cases hx : x ∈ tsupport (f n)
  · obtain ⟨hx₁, hx₂⟩ := (h n hn).support hx
    have hhalf : 1 / 2 ≤ scaleError ‖x‖ (2 ^ n) := by
      rw [scaleError, ite_eq_left (by linarith : ‖x‖ ≤ 6 * 2 ^ n), le_div_iff₀ hR]
      linarith
    have hd : D ≤ 2 * D * scaleError ‖x‖ (2 ^ n) := by
      linarith [mul_le_mul_of_nonneg_left hhalf hD]
    exact ⟨((h n hn).grad hR x).trans hd, ((h n hn).hess hR x).trans
      ((div_le_self hD (one_le_pow₀ (by norm_num))).trans hd)⟩
  have h0 : x ∉ tsupport (fderiv ℝ (f n)) := fun h ↦ hx (tsupport_fderiv_subset ℝ h)
  have he := scaleError_nonneg (norm_nonneg x) hR.le
  have hz : ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖ = 0 := ContinuousLinearMap.opNorm_zero
  rw [fderiv_of_notMem_tsupport ℝ hx, fderiv_of_notMem_tsupport ℝ h0, norm_zero, hz]
  exact ⟨by positivity, by positivity⟩

private lemma sum_weight [FiniteDimensional ℝ E] (h : ∀ n ∈ s, Shell (2 ^ n) D (m n) (f n))
    (hD : 0 ≤ D) (hpos : ∀ n ∈ s, 0 < m n) {B : ℝ} (hB : 0 ≤ B) (hm : ∑ n ∈ s, m n ≤ B) :
    RealWeight (B + (6 + 17 * π) * D * 56) (fun z ↦ ∑ n ∈ s, f n z) := by
  have hc : 0 ≤ 17 * π * D * 56 := by positivity
  have hd : 0 ≤ 6 * D * 56 := by positivity
  have hb (x : E) : ∑ n ∈ s, 2 * D * scaleError ‖x‖ (2 ^ n) ≤ B + (6 + 17 * π) * D * 56 := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_scaleError_le (norm_nonneg x) s)
      (by positivity : 0 ≤ 2 * D)).trans (by linarith)
  refine ⟨ContDiff.sum (fun n hn ↦ (h n hn).smooth), ?_,
    fun x ↦ Finset.sum_nonpos (fun n hn ↦ (h n hn).nonpos x), ?_, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.intro (s.isCompact_biUnion
      (f := fun n ↦ closedBall (0 : E) (3 * 2 ^ n)) fun n _ ↦ isCompact_closedBall ..)
    intro x hx
    exact Finset.sum_eq_zero fun n hn ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx (mem_iUnion₂.mpr ⟨n, hn, (h n hn).outer hmem⟩)
  · refine Finset.sum_eq_zero fun n hn ↦ image_eq_zero_of_notMem_tsupport fun hx ↦ ?_
    have hle : (2 : ℝ) ^ n / 2 ≤ ‖(0 : E)‖ := ((h n hn).support hx).1
    rw [norm_zero] at hle
    exact (by positivity : (0 : ℝ) < 2 ^ n / 2).not_ge hle
  · intro x
    rw [sum_grad_eq h]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦
      (active_bound h hD x hn).1).trans (hb x))
  · intro x
    rw [sum_hess_eq h]
    refine (norm_sum_le s (fun n ↦ fderiv ℝ (fderiv ℝ (f n)) x)).trans ?_
    exact (Finset.sum_le_sum fun n hn ↦ (active_bound h hD x hn).2).trans (hb x)
  · intro x y
    exact (sum_average h hD hpos hm x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))
  · intro θ hθ x v
    exact (mul_le_mul_of_nonneg_right (by linarith : -(B + (6 + 17 * π) * D * 56) ≤
      -(B + 6 * D * 56)) (sq_nonneg _)).trans (sum_line h hD hpos hm hθ x v)

private lemma sum_decay {Z : Set E} {H K : ℝ} (hZ : ∀ x ∈ Z, ‖x‖ ≤ K * H)
    (hs : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n ≤ K * H → n ∈ s)
    (h : ∀ n ∈ s, Shell (2 ^ n) D (m n) (f n))
    (hneg : ∀ n ∈ s, ∀ x ∈ Z, ‖x‖ ∈ Icc ((2 : ℝ) ^ n) (2 * 2 ^ n) →
      f n x ≤ -(2 ^ n / (n : ℝ))) {x : E} (hx : x ∈ Z) (hx' : 2 ≤ ‖x‖) :
    ∑ i ∈ s, f i x ≤ -(Real.log 2 / 2 * (‖x‖ / Real.log ‖x‖)) := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (by linarith : 1 ≤ ‖x‖) (one_lt_two (α := ℝ))
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    intro he
    rw [he, zero_add, pow_one] at hn'
    exact hx'.not_gt hn')
  rw [pow_succ'] at hn'
  have hnmem := hs n hn1 (hn.trans (hZ x hx))
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hlog := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hlog
  have hp2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpx := Real.log_pos (by linarith : (1 : ℝ) < ‖x‖)
  have hrest := Finset.sum_nonpos (s := s.erase n) (f := fun i ↦ f i x)
    (fun i hi ↦ (h i (Finset.mem_of_mem_erase hi)).nonpos x)
  rw [← Finset.sum_erase_add _ _ hnmem]
  refine (add_le_of_nonpos_left hrest).trans ((hneg n hnmem x hx ⟨hn, hn'.le⟩).trans ?_)
  apply neg_le_neg
  rw [← mul_div_assoc, div_le_div_iff₀ hpx hp]
  have h₁ := mul_le_mul_of_nonneg_left hn'.le (mul_nonneg hp2.le hp.le)
  have h₂ := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 ^ n)
  linarith

/-- For `0 < p ≤ 1`, `K ≥ 1`, there is a bound independent of `H > 1` and `Z` for the
real weight of a set contained in the ball of radius `K*H` with closed `p*r` holes on
every segment of length `1 < r < H`. On `Z` outside the ball of radius two, the weight
is at most `-(log 2 / 2) * ‖x‖ / log ‖x‖`. -/
public theorem exists_realWeight [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p K : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 < H → ∀ Z : Set E, (∀ x ∈ Z, ‖x‖ ≤ K * H) →
      (∀ r ∈ Ioo (1 : ℝ) H, ∀ a b : E, dist a b = r →
        ∃ z ∈ segment ℝ a b, closedBall z (p * r) ∩ Z = ∅) →
      ∃ w : E → ℝ, RealWeight C w ∧
        ∀ x ∈ Z, 2 ≤ ‖x‖ → w x ≤ -(Real.log 2 / 2 * (‖x‖ / Real.log ‖x‖)) := by
  obtain ⟨D, M, α, hD, hM, hα, hw⟩ := exists_dyadic_shells (E := E) hp hp' hK
  let m := fun n : ℕ ↦ M / (n : ℝ) ^ α
  have hsum : Summable m := by
    simpa only [m, ← mul_div_assoc, mul_one] using
      (Real.summable_one_div_nat_rpow.mpr hα).mul_left M
  let B := 1 + ∑' n, m n
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (tsum_nonneg fun n ↦ by unfold m; positivity)
  refine ⟨B + (6 + 17 * π) * D * 56, by positivity, ?_⟩
  intro H hH Z hZ hpor
  obtain ⟨N, hN, _⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hK hH.le)
    (one_lt_two (α := ℝ))
  let s := Finset.Icc 1 N
  have hidx (n : ℕ) (hn : n ∈ s) : 1 ≤ n ∧ (2 : ℝ) ^ n ≤ K * H :=
    ⟨(Finset.mem_Icc.mp hn).1, (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Finset.mem_Icc.mp hn).2).trans hN⟩
  have hchoice (n : ℕ) (hn : n ∈ s) := hw H Z hpor n (hidx n hn).1 (hidx n hn).2
  choose! f hf hneg using hchoice
  have hm : ∑ n ∈ s, m n ≤ B := (hsum.sum_le_tsum s (fun n _ ↦ by unfold m; positivity)).trans
    (le_add_of_nonneg_left zero_le_one)
  have hpos (n : ℕ) (hn : n ∈ s) : 0 < m n := by
    have hn0 : 0 < n := (hidx n hn).1
    unfold m
    positivity
  refine ⟨_, sum_weight hf hD hpos hB.le hm, ?_⟩
  intro x hx hx'
  refine sum_decay hZ ?_ hf hneg hx hx'
  intro n hn hn'
  refine Finset.mem_Icc.mpr ⟨hn, ?_⟩
  by_contra! hlt
  have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hlt)
  exact (not_lt_of_ge (hle.trans hn')) ‹K * H < 2 ^ (N + 1)›

end FractalUncertainty
