/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.MovingBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Observing a function on a set of thick holes

Approximate the displacement to a nearby hole by one of finitely many fixed vectors.
Sum the local derivative costs for these vectors before integrating over the endpoints.
This avoids selecting a measurable family of holes or differentiating in a variable direction.
-/

open MeasureTheory Metric Real Set Filter

namespace FractalUncertainty

variable {A B p : ℝ}

private lemma cost_sum {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (hA : 0 < A) (hB : 0 ≤ B) (N : ℕ) {u : ℕ → E → ℂ}
    (hu : ∀ j, MemLp (u j) 2 μ) (hm : ∀ j, mass μ (u j) ≤ B * jetWeight A j ^ 2) :
    ∃ F : E → ℝ, Integrable F μ ∧ (∀ x, 0 ≤ F x) ∧ (∫ x, F x ∂μ) ≤ 2 * B ∧
      ∀ j ≤ N + 1, ∀ x, ‖u j x‖ ^ 2 ≤ F x * jetWeight (2 * A) j ^ 2 := by
  let s := Finset.range (N + 2)
  let f := fun j x ↦ ‖u j x‖ ^ 2 / jetWeight (2 * A) j ^ 2
  have hi (j) : Integrable (f j) μ := (hu j).norm.integrable_sq.div_const _
  have hp (j) : 0 < jetWeight (2 * A) j := by
    have := jetScale_pos j
    unfold jetWeight
    positivity
  have hn (j x) : 0 ≤ f j x := by unfold f; positivity
  refine ⟨fun x ↦ ∑ j ∈ s, f j x, integrable_finsetSum s (fun j _ ↦ hi j),
    fun x ↦ Finset.sum_nonneg (fun j _ ↦ hn j x), ?_, ?_⟩
  · rw [integral_finsetSum s (fun j _ ↦ hi j)]
    have hb : ∑ j ∈ s, (1 / 4 : ℝ) ^ j ≤ 2 := by
      refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).sum_le_tsum s (fun j _ ↦ by positivity)).trans ?_
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hB)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    unfold f
    rw [integral_div, div_le_iff₀ (pow_pos (hp j) 2)]
    refine (hm j).trans_eq ?_
    unfold jetWeight
    rw [mul_assoc (2 : ℝ), mul_pow 2, mul_pow ((2 : ℝ) ^ j), ← pow_mul (2 : ℝ),
      Nat.mul_comm j, pow_mul (2 : ℝ), mul_comm ((1 / 4 : ℝ) ^ j), mul_assoc B,
      ← mul_assoc ((1 / 4 : ℝ) ^ j),
      ← mul_pow]
    norm_num
  intro j hj x
  rw [← div_le_iff₀ (pow_pos (hp j) 2)]
  exact Finset.single_le_sum (f := fun i ↦ f i x) (fun i _ ↦ hn i x)
    (Finset.mem_range.mpr (show j < N + 2 by omega))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma path_bound {r : ℝ} {x v : E} (hv : ‖v‖ ≤ 1) (hr : r ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : closedBall (x - v + t • v) r ⊆ closedBall x 2 := by
  have he : dist (x - v + t • v) x ≤ 1 := by
    rw [dist_eq_norm, show x - v + t • v - x = (t - 1) • v by rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    exact (mul_le_of_le_one_right (by linarith [ht.2]) hv).trans (by linarith [ht.1])
  intro y hy
  exact mem_closedBall.mpr ((dist_triangle _ _ _).trans (by linarith [mem_closedBall.mp hy]))

private lemma directions (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hp : 0 < p) :
    ∃ s : Finset E, (∀ v ∈ s, ‖v‖ ≤ 1) ∧ ∀ x c : E, c ∈ closedBall x (1 / 2) →
      ∃ v ∈ s, ∀ t ∈ Icc (0 : ℝ) (p / 16),
        closedBall (x - v + t • v) (p / 16) ⊆ closedBall c (p / 4) := by
  obtain ⟨s, hs, hf, hc⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls
    (show 0 < p / 16 by positivity)
  have hv (v) (h : v ∈ s) : ‖v‖ ≤ 1 := by simpa using mem_closedBall.mp (hs h)
  refine ⟨hf.toFinset, fun v h ↦ hv v (hf.mem_toFinset.mp h), ?_⟩
  intro x c h
  have hxc : x - c ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact (mem_closedBall.mp h).trans (by norm_num)
  obtain ⟨v, hvs, hd⟩ := mem_iUnion₂.mp (hc hxc)
  refine ⟨v, hf.mem_toFinset.mpr hvs, ?_⟩
  intro t ht y hy
  have he : dist (x - v) c < p / 16 := by
    rw [dist_eq_norm, sub_right_comm, ← dist_eq_norm]
    exact mem_ball.mp hd
  have ht' : dist (x - v + t • v) (x - v) ≤ p / 16 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_right ht.1 (hv v hvs)).trans ht.2
  apply mem_closedBall.mpr
  linarith [mem_closedBall.mp hy, dist_triangle y (x - v + t • v) c,
    dist_triangle (x - v + t • v) (x - v) c]

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
private lemma ball_mono {μ : Measure E} {x c : E} {r R : ℝ} {f F : E → ℝ}
    (h : closedBall c r ⊆ closedBall x R) (hi : Integrable f μ) (hF : Integrable F μ)
    (hn : ∀ y, 0 ≤ F y) (he : ∀ y ∈ closedBall c r, f y ≤ F y) :
    ballTotal μ r f c ≤ ballTotal μ R F x :=
  (setIntegral_mono_on hi.integrableOn hF.integrableOn measurableSet_closedBall he).trans
    (setIntegral_mono_set hF.integrableOn (Eventually.of_forall hn) (Eventually.of_forall h))

variable [FiniteDimensional ℝ E]

omit [BorelSpace E] in
private lemma volume_pos (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    0 < μ.real (closedBall (0 : E) r) :=
  ENNReal.toReal_pos (measure_closedBall_pos μ _ hr).ne' measure_closedBall_lt_top.ne

/-- On a set containing a closed `p/4`-ball with center within `1/2` of each point,
where `0 < p ≤ 1`, observation controls total square mass up to `ε * B` for each `ε > 0`.
In every direction of norm at most one, the continuous successive directional derivatives
starting at `g` must have square masses at most `B * jetWeight A j ^ 2` with `A > 0`.
The constant is independent of the set, function, and nonnegative `B`. -/
public theorem thick_observation (μ : Measure E) [μ.IsAddHaarMeasure]
    {ε : ℝ} (hA : 0 < A) (hp : 0 < p) (hp' : p ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : Set E, MeasurableSet V →
      (∀ x, ∃ c ∈ closedBall x (1 / 2), closedBall c (p / 4) ⊆ V) →
      ∀ (g : E → ℂ) (B : ℝ), 0 ≤ B → MemLp g 2 μ →
      (∀ v : E, ‖v‖ ≤ 1 → ∃ u : ℕ → E → ℂ, u 0 = g ∧ (∀ j, Continuous (u j)) ∧
        (∀ j, ∀ y : E, ∀ t : ℝ, HasDerivAt (fun a : ℝ ↦ u j (y + a • v))
          (u (j + 1) (y + t • v)) t) ∧ (∀ j, MemLp (u j) 2 μ) ∧
        (∀ j, mass μ (u j) ≤ B * jetWeight A j ^ 2)) →
      mass μ g ≤ ε * B + C * mass μ (V.indicator g) := by
  classical
  obtain ⟨s, hs, hdir⟩ := directions E hp
  let r := p / 16
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; linarith
  let m := μ.real (closedBall (0 : E) r)
  let M := μ.real (closedBall (0 : E) 2)
  have hm : 0 < m := volume_pos μ hr
  have hM : 0 < M := volume_pos μ (by norm_num)
  let δ := √(m * ε / (4 * M * (s.card + 1)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, C, hC, hprop⟩ := moving_ball_propagation μ (show 0 < 2 * A by positivity) hδ hr hr'
  refine ⟨C * M / m, by positivity, ?_⟩
  intro V hV holes g B hB hg hu
  choose! u h0 hu' hd hi hj using fun v hv ↦ hu v (hs v hv)
  choose! F hF hn hI hcost using fun v hv ↦ cost_sum hA hB N (hi v hv) (hj v hv)
  let G := fun y ↦ ∑ v ∈ s, F v y
  have hG : Integrable G μ := integrable_finsetSum s hF
  have hGn (y) : 0 ≤ G y := Finset.sum_nonneg fun v hv ↦ hn v hv y
  have hGI : (∫ y, G y ∂μ) ≤ (s.card + 1 : ℝ) * (2 * B) := by
    unfold G
    rw [integral_finsetSum s hF]
    refine (Finset.sum_le_sum hI).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by simp) (by positivity)
  let D := fun y ↦ ‖V.indicator g y‖ ^ 2
  have hD : Integrable D μ := (hg.indicator hV.nullMeasurableSet).norm.integrable_sq
  have hlocal (x : E) : ballTotal μ r (fun y ↦ ‖g y‖ ^ 2) x ≤
      2 * δ ^ 2 * ballTotal μ 2 G x + C * ballTotal μ 2 D x := by
    obtain ⟨c, hc, hc'⟩ := holes x
    obtain ⟨v, hv, hv'⟩ := hdir x c hc
    have h := hprop r (x - v) v (u v) (ballTotal μ 2 G x) (ballTotal μ 2 D x)
      (integral_nonneg hGn) (integral_nonneg fun _ ↦ sq_nonneg _) (hu' v hv)
      (fun j _ ↦ hd v hv j)
    rw [sub_add_cancel, h0 v hv] at h
    apply h
    · intro j hj' t ht
      rw [ballTotal, ballTotal, ← integral_mul_const]
      apply ball_mono (path_bound (hs v hv) hr' ht) (hi v hv j).norm.integrable_sq
        (hG.mul_const _) (fun y ↦ mul_nonneg (hGn y) (sq_nonneg _))
      intro y _
      exact (hcost v hv j hj' y).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun w ↦ F w y) (fun w hw ↦ hn w hw y) hv) (sq_nonneg _))
    intro t ht
    refine ball_mono (path_bound (hs v hv) hr' ⟨ht.1, ht.2.trans hr'⟩) hg.norm.integrable_sq hD
      (fun _ ↦ sq_nonneg _) (fun y hy ↦ ?_)
    simp only [D, indicator_of_mem (hc' (hv' t ht hy)), le_refl]
  obtain ⟨ig, eg⟩ := integral_ballTotal hg.norm.integrable_sq r
  obtain ⟨iG, eG⟩ := integral_ballTotal hG 2
  obtain ⟨iD, eD⟩ := integral_ballTotal hD 2
  have h := integral_mono ig ((iG.const_mul (2 * δ ^ 2)).add (iD.const_mul C)) hlocal
  simp only [Pi.add_apply] at h
  rw [integral_add (iG.const_mul _) (iD.const_mul _), integral_const_mul, integral_const_mul,
    eg, eG, eD] at h
  apply le_of_mul_le_mul_left _ hm
  refine h.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hGI hM.le) (by positivity)) le_rfl) ?_)
  change 2 * δ ^ 2 * (M * ((s.card + 1 : ℝ) * (2 * B))) + C * (M * mass μ (V.indicator g)) ≤ _
  unfold δ
  rw [sq_sqrt (by positivity)]
  exact le_of_eq (by field_simp; ring)

end FractalUncertainty
