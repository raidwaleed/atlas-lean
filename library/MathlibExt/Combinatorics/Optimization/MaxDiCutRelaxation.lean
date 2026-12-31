/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Goemans–Williamson relaxation of MAX-DICUT

The objectives below formalize program (P″) of Goemans and Williamson, *J. ACM* 42(6)
(1995), §7.3, pp. 1138–1140. Weights are nonnegative and indexed by ordered pairs; a zero
weight represents an absent arc. `none : Option V` is the common reference index, not a
vertex of the input digraph. The feasible matrices are exactly the unit-diagonal positive
semidefinite matrices already used for MAX CUT, now indexed by `Option V`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut

open Finset
open scoped NNReal

/-- Unweighted contribution of one arc in (P″), given the reference–tail, reference–head
and tail–head inner products, respectively. This is not a probability for arbitrary
feasible vectors. -/
noncomputable def arcScore (refTail refHead tailHead : ℝ) : ℝ :=
  (1 + refTail - refHead - tailHead) / 4

variable {V : Type*} [Fintype V]

/-- The weight of arcs directed from `S` to its complement. Both directions of a pair
have independent weights, and a loop never crosses the cut. -/
noncomputable def cutWeight (w : V → V → ℝ≥0) (S : Finset V) : ℝ := by
  classical
  exact ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then (w i j : ℝ) else 0

/-- Objective to maximize over `GoemansWilliamson.SDPFeasible` matrices on `Option V`.
The single row indexed by `none` supplies the reference terms for every arc. -/
noncomputable def sdpObjective (w : V → V → ℝ≥0) (Y : Matrix (Option V) (Option V) ℝ) : ℝ :=
  ∑ i, ∑ j, (w i j : ℝ) * arcScore (Y none (some i)) (Y none (some j)) (Y (some i) (some j))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector form of (P″): maximize the objective with each vector, including `v none`,
of norm one. The objective itself is defined on all vector families. -/
noncomputable def vectorObjective (w : V → V → ℝ≥0) (v : Option V → E) : ℝ :=
  sdpObjective w (Matrix.gram ℝ v)

/-- The vector objective is the ordered arc sum of the three-inner-product expression. -/
theorem vectorObjective_eq_sum (w : V → V → ℝ≥0) (v : Option V → E) :
    vectorObjective w v = ∑ i, ∑ j, (w i j : ℝ) *
      arcScore (inner ℝ (v none) (v (some i))) (inner ℝ (v none) (v (some j)))
        (inner ℝ (v (some i)) (v (some j))) := by
  simp only [vectorObjective, sdpObjective, Matrix.gram_apply]

/-- Every unit vector family for (P″) supplies a feasible matrix with the same objective. -/
theorem sdpFeasible_gram (w : V → V → ℝ≥0) {v : Option V → E} (hv : ∀ i, ‖v i‖ = 1) :
    GoemansWilliamson.SDPFeasible (Matrix.gram ℝ v) ∧
      sdpObjective w (Matrix.gram ℝ v) = vectorObjective w v := by
  refine ⟨⟨Matrix.posSemidef_gram ℝ v, fun i => ?_⟩, rfl⟩
  rw [Matrix.gram_apply, real_inner_self_eq_norm_sq, hv i, one_pow]

/-- Conversely, each feasible matrix is realized by unit vectors in a real Euclidean space,
with no change to the objective. -/
theorem exists_unit_vectors_of_sdpFeasible (w : V → V → ℝ≥0)
    {Y : Matrix (Option V) (Option V) ℝ} (hY : GoemansWilliamson.SDPFeasible Y) :
    ∃ m : ℕ, ∃ v : Option V → EuclideanSpace ℝ (Fin m),
      (∀ i, ‖v i‖ = 1) ∧ Matrix.gram ℝ v = Y ∧ vectorObjective w v = sdpObjective w Y := by
  obtain ⟨m, v, hunit, hgram⟩ := GoemansWilliamson.exists_gram_eq_of_sdpFeasible hY
  exact ⟨m, v, hunit, hgram, by rw [vectorObjective, hgram]⟩

/-- For signs in `{−1, 1}`, the quadratic objective counts exactly those arcs whose tail
agrees with the reference sign and whose head disagrees. This works for either reference sign. -/
theorem sdpObjective_sign_eq_cutWeight (w : V → V → ℝ≥0) (y : Option V → ℝ)
    (S : Finset V) (hy : ∀ k, y k = 1 ∨ y k = -1)
    (hS : ∀ i, i ∈ S ↔ y (some i) = y none) :
    sdpObjective w (fun i j => y i * y j) = cutWeight w S := by
  classical
  unfold sdpObjective cutWeight
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases hy none with hr | hr <;> rcases hy (some i) with hi | hi <;>
    rcases hy (some j) with hj | hj <;> simp [arcScore, hS, hr, hi, hj] <;> norm_num

/-- The half-open angle interval used to define the MAX-DICUT constant β. The upper endpoint
is excluded because it makes the denominator of `betaRatio` zero. -/
noncomputable def betaDomain : Set ℝ := Set.Ico 0 (Real.arccos (-(1 / 3 : ℝ)))

/-- The function minimized in the definition of β in §7.3 of Goemans–Williamson. -/
noncomputable def betaRatio (θ : ℝ) : ℝ :=
  (2 / Real.pi) * (2 * Real.pi - 3 * θ) / (1 + 3 * Real.cos θ)

/-- The infimum of `betaRatio` on `betaDomain`. Its attainment and strict numerical lower bound
are separate mathematical claims. -/
noncomputable def beta : ℝ := sInf (betaRatio '' betaDomain)

/-! ### Certified Taylor bounds and monotonicity for `betaRatio` -/

open Real

/-- For `0 ≤ x ≤ 1` and strictly increasing `e : ℕ → ℕ`, the series `∑ (-1) ^ i * x ^ e i / (e i)!`
differs from its partial sum over `i < n` by at most `x ^ e n / (e n)!`. This is the cosine series
for `e i = 2 * i` and the sine series for `e i = 2 * i + 1`. -/
private theorem abs_tsum_sub_sum_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {e : ℕ → ℕ}
    (he : StrictMono e) (n : ℕ) :
    |∑' i : ℕ, (-1) ^ i * x ^ e i / ((e i).factorial : ℝ) -
        ∑ i ∈ Finset.range n, (-1) ^ i * x ^ e i / ((e i).factorial : ℝ)| ≤
      x ^ e n / ((e n).factorial : ℝ) := by
  rw [show (fun i : ℕ => (-1) ^ i * x ^ e i / ((e i).factorial : ℝ)) =
    fun i => (-1) ^ i * (x ^ e i / ((e i).factorial : ℝ)) from funext fun _ => mul_div_assoc _ _ _]
  exact alternating_series_error_bound (fun i => x ^ e i / ((e i).factorial : ℝ))
    (fun _ _ hij => div_le_div₀ (by positivity) (pow_le_pow_of_le_one h0 h1 (he.monotone hij))
      (by positivity) (mod_cast Nat.factorial_le (he.monotone hij)))
    ((summable_pow_div_factorial x).comp_injective he.injective) n

private noncomputable def betaDerivNum (θ : ℝ) : ℝ :=
  (2 * π - 3 * θ) * sin θ - (1 + 3 * cos θ)

private theorem hasDerivAt_betaDerivNum (θ : ℝ) :
    HasDerivAt betaDerivNum ((2 * π - 3 * θ) * cos θ) θ := by
  have h1 : HasDerivAt (fun t => 2 * π - 3 * t) (-3) θ := by
    have := ((hasDerivAt_id' θ).const_mul (3 : ℝ)).const_sub (2 * π)
    convert this using 1
    ring
  have h2 : HasDerivAt (fun t => (2 * π - 3 * t) * sin t)
      ((-3) * sin θ + (2 * π - 3 * θ) * cos θ) θ :=
    h1.mul (hasDerivAt_sin θ)
  have h3 : HasDerivAt (fun t => 1 + 3 * cos t) (-(3 * sin θ)) θ := by
    have := ((hasDerivAt_cos θ).const_mul (3 : ℝ)).const_add (1 : ℝ)
    convert this using 1
    ring
  have hsub : HasDerivAt betaDerivNum
      ((-3) * sin θ + (2 * π - 3 * θ) * cos θ - -(3 * sin θ)) θ := h2.sub h3
  convert hsub using 1
  ring

private theorem pi_div_two_lt_arccos_neg_third : π / 2 < arccos (-(1 / 3 : ℝ)) := by
  rw [← arccos_zero]
  exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

private theorem arccos_neg_third_lt_two_pi_div_three : arccos (-(1 / 3 : ℝ)) < 2 * π / 3 := by
  have hcos : cos (2 * π / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have harc : arccos (-(1 / 2 : ℝ)) = 2 * π / 3 := by
    rw [← hcos, arccos_cos (by linarith [pi_pos]) (by linarith [pi_pos])]
  rw [← harc]
  exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

private theorem one_add_three_cos_pos {θ : ℝ} (hθ : θ ∈ betaDomain) : 0 < 1 + 3 * cos θ := by
  have hlt : cos (arccos (-(1 / 3 : ℝ))) < cos θ :=
    cos_lt_cos_of_nonneg_of_le_pi hθ.1 (arccos_le_pi _) hθ.2
  rw [cos_arccos (by norm_num) (by norm_num)] at hlt
  linarith

private theorem hasDerivAt_betaRatio {θ : ℝ} (hθ : θ ∈ betaDomain) :
    HasDerivAt betaRatio ((6 / π) * betaDerivNum θ / (1 + 3 * cos θ) ^ 2) θ := by
  have hden : 1 + 3 * cos θ ≠ 0 := (one_add_three_cos_pos hθ).ne'
  have hnum : HasDerivAt (fun t => (2 / π) * (2 * π - 3 * t)) ((2 / π) * (-3)) θ := by
    have := ((hasDerivAt_id' θ).const_mul (3 : ℝ)).const_sub (2 * π)
    convert this.const_mul (2 / π) using 1
    ring
  have hden' : HasDerivAt (fun t => 1 + 3 * cos t) (-(3 * sin θ)) θ := by
    have := ((hasDerivAt_cos θ).const_mul (3 : ℝ)).const_add (1 : ℝ)
    convert this using 1
    ring
  have hq : HasDerivAt betaRatio
      (((2 / π) * (-3) * (1 + 3 * cos θ) - (2 / π) * (2 * π - 3 * θ) * (-(3 * sin θ))) /
        (1 + 3 * cos θ) ^ 2) θ :=
    hnum.div hden' hden
  convert hq using 1
  unfold betaDerivNum
  ring

/-- `betaDerivNum` is continuous on all of `ℝ`, since it is differentiable everywhere. -/
private theorem continuous_betaDerivNum : Continuous betaDerivNum :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_betaDerivNum t).continuousAt

/-- `betaDerivNum` is strictly increasing on `[0, π / 2]`: its derivative
`(2π - 3t) cos t` is positive on `(0, π / 2)`. -/
private theorem strictMonoOn_betaDerivNum : StrictMonoOn betaDerivNum (Set.Icc 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) continuous_betaDerivNum.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_betaDerivNum t).deriv]
  exact mul_pos (by linarith [pi_pos, ht.2])
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1], ht.2⟩)

private theorem exists_beta_minimizer :
    ∃ θstar : ℝ, θstar ∈ Set.Ioo 0 (π / 2) ∧ betaDerivNum θstar = 0 ∧
      (∀ θ ∈ betaDomain, betaRatio θstar ≤ betaRatio θ) ∧
      betaRatio θstar = 2 / (π * sin θstar) := by
  have hpi := pi_pos
  have hα_lo := pi_div_two_lt_arccos_neg_third
  have hα_hi := arccos_neg_third_lt_two_pi_div_three
  have h0 : betaDerivNum 0 < 0 := by
    unfold betaDerivNum
    rw [sin_zero, cos_zero]
    norm_num
  have hhalf : 0 < betaDerivNum (π / 2) := by
    unfold betaDerivNum
    rw [sin_pi_div_two, cos_pi_div_two]
    linarith [pi_gt_three]
  obtain ⟨θstar, hθ_mem, hθ_zero⟩ :=
    intermediate_value_Icc (by linarith) continuous_betaDerivNum.continuousOn ⟨h0.le, hhalf.le⟩
  have hθ_pos : 0 < θstar := lt_of_le_of_ne hθ_mem.1 fun h => by
    rw [← h] at hθ_zero
    linarith
  have hθ_lt : θstar < π / 2 := lt_of_le_of_ne hθ_mem.2 fun h => by
    rw [h] at hθ_zero
    linarith
  have hanti_right : AntitoneOn betaDerivNum (Set.Icc (π / 2) (arccos (-(1 / 3 : ℝ)))) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => (2 * π - 3 * t) * cos t)
      (convex_Icc _ _) ?_ ?_ ?_
    · exact continuous_betaDerivNum.continuousOn
    · intro t _
      exact (hasDerivAt_betaDerivNum t).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hcos : cos t ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le ht.1.le
        (by linarith [ht.2, arccos_le_pi (-(1 / 3 : ℝ)), hpi])
      have hlin : 0 ≤ 2 * π - 3 * t := by linarith [ht.2]
      exact mul_nonpos_of_nonneg_of_nonpos hlin hcos
  have hα_pos : 0 < betaDerivNum (arccos (-(1 / 3 : ℝ))) := by
    unfold betaDerivNum
    rw [cos_arccos (by norm_num) (by norm_num)]
    have hsin : 0 < sin (arccos (-(1 / 3 : ℝ))) :=
      sin_pos_of_pos_of_lt_pi (by linarith)
        (arccos_lt_pi.2 (by norm_num))
    have hlin : 0 < 2 * π - 3 * arccos (-(1 / 3 : ℝ)) := by linarith
    nlinarith
  have hleft_anti : AntitoneOn betaRatio (Set.Icc 0 θstar) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => (6 / π) * betaDerivNum t / (1 + 3 * cos t) ^ 2) (convex_Icc _ _) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_betaRatio ⟨ht.1, ht.2.trans_lt (hθ_lt.trans hα_lo)⟩).continuousAt
        |>.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_betaRatio ⟨ht.1.le, ht.2.trans (hθ_lt.trans hα_lo)⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hle : betaDerivNum t ≤ 0 := by
        rw [← hθ_zero]
        exact (strictMonoOn_betaDerivNum ⟨ht.1.le, ht.2.le.trans hθ_mem.2⟩ hθ_mem ht.2).le
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle) (sq_nonneg _)
  have hright_mono : MonotoneOn betaRatio (Set.Ico θstar (arccos (-(1 / 3 : ℝ)))) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => (6 / π) * betaDerivNum t / (1 + 3 * cos t) ^ 2) (convex_Ico _ _) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_betaRatio ⟨hθ_mem.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hasDerivAt_betaRatio ⟨hθ_mem.1.trans ht.1.le, ht.2⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have hge : 0 ≤ betaDerivNum t := by
        rcases le_or_gt t (π / 2) with hle | hgt
        · rw [← hθ_zero]
          exact (strictMonoOn_betaDerivNum hθ_mem ⟨hθ_mem.1.trans ht.1.le, hle⟩ ht.1).le
        · exact hα_pos.le.trans (hanti_right ⟨hgt.le, ht.2.le⟩ ⟨hα_lo.le, le_rfl⟩ ht.2.le)
      exact div_nonneg (mul_nonneg (by positivity) hge) (sq_nonneg _)
  refine ⟨θstar, ⟨hθ_pos, hθ_lt⟩, hθ_zero, ?_, ?_⟩
  · intro θ hθ
    rcases le_or_gt θ θstar with hle | hgt
    · exact hleft_anti ⟨hθ.1, hle⟩ ⟨hθ_mem.1, le_rfl⟩ hle
    · exact hright_mono ⟨le_rfl, hθ_lt.trans hα_lo⟩ ⟨hgt.le, hθ.2⟩ hgt.le
  · have hden_eq : 1 + 3 * cos θstar = (2 * π - 3 * θstar) * sin θstar := by
      unfold betaDerivNum at hθ_zero
      linarith
    have hlin : 2 * π - 3 * θstar ≠ 0 := by linarith
    have hsin : sin θstar ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)).ne'
    unfold betaRatio
    rw [hden_eq]
    field_simp [hlin, hsin, hpi.ne']

/-- The infimum defining β is attained on the half-open angle interval, and β is strictly
larger than `0.79607` (Goemans–Williamson, §7.3, pp. 1138–1139). -/
theorem isLeast_beta_and_lt :
    IsLeast (betaRatio '' betaDomain) beta ∧ (0.79607 : ℝ) < beta := by
  obtain ⟨θstar, hθ_ioo, hθ_zero, hmin, hval⟩ := exists_beta_minimizer
  have hθ_dom : θstar ∈ betaDomain := ⟨hθ_ioo.1.le, hθ_ioo.2.trans pi_div_two_lt_arccos_neg_third⟩
  have hleast_star : IsLeast (betaRatio '' betaDomain) (betaRatio θstar) := by
    refine ⟨⟨θstar, hθ_dom, rfl⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmin θ hθ
  have hbeta_eq : beta = betaRatio θstar := hleast_star.csInf_eq
  refine ⟨hbeta_eq ▸ hleast_star, ?_⟩
  rw [hbeta_eq, hval]
  -- Certify `θstar < x₀ := 1158501 / 1250000` using degree 12–13 Taylor bounds.
  set x₀ : ℝ := 1158501 / 1250000 with hx₀_def
  have hx₀_nn : (0 : ℝ) ≤ x₀ := by norm_num [hx₀_def]
  have hπlo := pi_gt_d20
  have hπhi := pi_lt_d20
  have hx₀_lt_half : x₀ < π / 2 := by linarith [show x₀ = 1158501 / 1250000 from rfl]
  have hx₀_le_one : x₀ ≤ 1 := by norm_num [hx₀_def]
  obtain ⟨hslo, hshi⟩ : (0.79970325137 : ℝ) ≤ sin x₀ ∧ sin x₀ ≤ (0.79970325144 : ℝ) := by
    have h := abs_tsum_sub_sum_le hx₀_nn hx₀_le_one (e := (2 * · + 1)) (fun _ _ _ => by grind) 7
    rw [← sin_eq_tsum, abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial, hx₀_def] at h ⊢
    constructor <;> linarith
  have hchi : cos x₀ ≤ (0.60039546106 : ℝ) := by
    have h := abs_tsum_sub_sum_le hx₀_nn hx₀_le_one (e := (2 * ·)) (fun _ _ _ => by grind) 7
    rw [← cos_eq_tsum, abs_le] at h
    norm_num [Finset.sum_range_succ, Nat.factorial, hx₀_def] at h ⊢
    linarith
  have hx₀_pos : 0 < betaDerivNum x₀ := by
    unfold betaDerivNum
    have h1 : (2 * 3.14159265358979 - 3 * x₀) * 0.79970325137 ≤ (2 * π - 3 * x₀) * sin x₀ := by
      apply mul_le_mul (by linarith) hslo (by norm_num) (by norm_num [hx₀_def]; linarith)
    norm_num [hx₀_def] at h1 ⊢
    linarith
  have hθ_lt_x₀ : θstar < x₀ := by
    by_contra hge
    push Not at hge
    have hle : betaDerivNum x₀ ≤ betaDerivNum θstar :=
      strictMonoOn_betaDerivNum.monotoneOn ⟨hx₀_nn, hx₀_lt_half.le⟩
        ⟨hθ_ioo.1.le, hθ_ioo.2.le⟩ hge
    linarith
  have hsin_pos : 0 < sin θstar := sin_pos_of_pos_of_lt_pi hθ_ioo.1 (by linarith [pi_pos, hθ_ioo.2])
  have hsin_lt : sin θstar < sin x₀ :=
    strictMonoOn_sin ⟨by linarith [pi_pos, hθ_ioo.1], hθ_ioo.2.le⟩
      ⟨by linarith [pi_pos, hx₀_nn], hx₀_lt_half.le⟩ hθ_lt_x₀
  have hsin_bd : sin θstar < (0.79970325144 : ℝ) := hsin_lt.trans_le hshi
  rw [lt_div_iff₀ (mul_pos pi_pos hsin_pos)]
  have hprod : π * sin θstar < 3.14159265358980 * 0.79970325144 :=
    mul_lt_mul' (by linarith [hπhi]) hsin_bd hsin_pos.le (by norm_num)
  linarith


/-- A sign arc has score one exactly when its tail agrees with the reference and its
head disagrees (Goemans–Williamson, §7.3). -/
theorem arcScore_sign_eq_one_iff (y0 yi yj : ℝ)
    (h0 : y0 = 1 ∨ y0 = -1) (hi : yi = 1 ∨ yi = -1) (hj : yj = 1 ∨ yj = -1) :
    arcScore (y0 * yi) (y0 * yj) (yi * yj) = 1 ↔ yi = y0 ∧ yj ≠ y0 := by
  rcases h0 with h0 | h0 <;> rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    norm_num [arcScore, h0, hi, hj]

/-- A solution of the MAX-DICUT vector relaxation (P″): maximize `vectorObjective w`
over the unit families `u : Option V → E` in the same space `E`, including the reference
`v none`. The vertex type is finite and
nonnegative weights are indexed by ordered pairs; zero weights encode absent arcs.
For the finite-dimensional program one may take `E = EuclideanSpace ℝ (Fin m)` with
`Fintype.card (Option V) ≤ m`.

Source: M. X. Goemans and D. P. Williamson, "Improved approximation algorithms for
maximum cut and satisfiability problems using semidefinite programming",
*Journal of the ACM* 42(6) (1995), 1115–1145, §7.3, program (P″). -/
def IsRelaxationSolution {V : Type*} [Fintype V] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : V → V → ℝ≥0) (v : Option V → E) : Prop :=
  (∀ k, ‖v k‖ = 1) ∧
    IsMaxOn (vectorObjective w) {u : Option V → E | ∀ k, ‖u k‖ = 1} v

end MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut
