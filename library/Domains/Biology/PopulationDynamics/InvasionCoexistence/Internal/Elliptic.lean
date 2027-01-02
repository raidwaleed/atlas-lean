/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Basic
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Elliptic.Overlap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.Probability.TotalVariationTestFunctions

/-!
# Overlap of the laws of a nondegenerate diffusion

Short steps lead from a whole box of starts to a small ball at its centre, all in the same time
and with one positive probability. One more step from that ball gives overlapping laws.
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathlibExt.InformationTheory.MeasurePinsker MathlibExt.Probability.TotalVariationDistance
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}

/- A chain of sets, each reached from the next one with probability at least `q` in time `T`. -/
private theorem chain (hK : Solves d K) {T : ℝ≥0} {A : ℕ → Set (State n m)}
    (hA : ∀ j, MeasurableSet (A j)) {q : ℝ≥0∞} {J : ℕ}
    (h : ∀ j < J, ∀ x ∈ A (j + 1), q ≤ K T x (A j)) :
    ∀ j ≤ J, ∀ x ∈ A j, q ^ j ≤ K (j • T) x (A 0) := by
  intro j
  induction j with
  | zero => intro _ x hx; simp [hK.zero, Kernel.id_apply, hx]
  | succ j ih =>
    intro hj x hx
    rw [succ_nsmul', pow_succ']
    exact (mul_le_mul_left (h j hj x hx) _).trans
      (mul_le_comp hK T _ x (hA j) (hA 0) (ih (Nat.le_of_lt hj)))

/- If the laws of `P` from any two points of `A` overlap and `Q` reaches `A` from `x` and from `y`
with probability at least `p`, then the laws of `P` after `Q` overlap. -/
private theorem tvDist_comp_le {X : Type*} [MeasurableSpace X] {P Q : Kernel X X}
    [IsMarkovKernel P] [IsMarkovKernel Q] {A : Set X} (hA : MeasurableSet A) {q p : ℝ}
    (hq : 0 ≤ q) (hp : 0 ≤ p) (h : ∀ u ∈ A, ∀ v ∈ A, tvDist (P u) (P v) ≤ 2 * (1 - q)) {x y : X}
    (hx : p ≤ (Q x).real A) (hy : p ≤ (Q y).real A) :
    tvDist ((P ∘ₖ Q) x) ((P ∘ₖ Q) y) ≤ 2 * (1 - q * (p * p)) := by
  obtain ⟨g, hg, hb, e⟩ :=
    (isGreatest_integral_sub_integral (μ := (P ∘ₖ Q) x) (ν := (P ∘ₖ Q) y)).1
  have hgi (μ : Measure X) [IsFiniteMeasure μ] : Integrable g μ :=
    .of_bound hg.aestronglyMeasurable 1 (.of_forall hb)
  rw [tvDist_eq_two_mul_totalVariationDist, e, Kernel.integral_comp (hgi _),
    Kernel.integral_comp (hgi _)]
  let F (u : X) : ℝ := ∫ w, g w ∂P u
  let I : X → ℝ := A.indicator fun _ => 1
  have hF (μ : Measure X) [IsFiniteMeasure μ] : Integrable F μ :=
    .of_bound hg.stronglyMeasurable.integral_kernel.aestronglyMeasurable 1 (.of_forall fun u => by
      simpa using norm_integral_le_of_norm_le_const (μ := P u) (f := g) (C := 1) (.of_forall hb))
  have hI (μ : Measure X) [IsFiniteMeasure μ] : Integrable I μ := (integrable_const 1).indicator hA
  have hIm (μ : Measure X) : ∫ u, I u ∂μ = μ.real A := by simp [I, integral_indicator_const _ hA]
  have hFI (u v : X) : F u - F v ≤ 2 - 2 * q * (I u * I v) := by
    have h₁ : F u - F v ≤ tvDist (P u) (P v) := by
      rw [tvDist_eq_two_mul_totalVariationDist]
      exact integral_sub_integral_le_two_mul_totalVariationDist hg hb
    by_cases hu : u ∈ A
    · by_cases hv : v ∈ A
      · simpa [I, hu, hv, mul_sub] using h₁.trans (h u hu v hv)
      · simpa [I, hv] using h₁.trans (tvDist_le_add.trans_eq (by simp; norm_num))
    · simpa [I, hu] using h₁.trans (tvDist_le_add.trans_eq (by simp; norm_num))
  -- Integrate in the first variable, then in the second.
  have h₁ (v : X) : (∫ u, F u ∂Q x) - F v ≤ 2 - 2 * q * ((Q x).real A * I v) := by
    have hJ := ((hI (Q x)).mul_const (I v)).const_mul (2 * q)
    have := integral_mono ((hF (Q x)).sub (integrable_const (F v)))
      ((integrable_const 2).sub hJ) (hFI · v)
    simp only [Pi.sub_apply] at this
    rwa [integral_sub (hF _) (integrable_const _), integral_sub (integrable_const _) hJ,
      integral_const_mul, integral_mul_const, hIm, integral_const, integral_const, probReal_univ,
      one_smul, one_smul] at this
  have hJ := ((hI (Q y)).const_mul ((Q x).real A)).const_mul (2 * q)
  have h₂ := integral_mono ((integrable_const (∫ u, F u ∂Q x)).sub (hF (Q y)))
    ((integrable_const 2).sub hJ) h₁
  simp only [Pi.sub_apply] at h₂
  rw [integral_sub (integrable_const _) (hF _), integral_sub (integrable_const _) hJ,
    integral_const_mul, integral_const_mul, hIm, integral_const, integral_const, probReal_univ,
    one_smul, one_smul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hp measureReal_nonneg) hq
  linarith

/- A nondegenerate diffusion in one mode has overlapping laws on compact parts of the interior. -/
theorem overlap_of_nondegenerate (hn : 0 < n) (hd : Regular d) (hK : Solves d K)
    (hm : m = 1) (h : d.Nondegenerate) :
    Overlap K := by
  subst hm
  have := hK.markov
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro C hC hCi
  obtain ⟨v, R, R', hR, hR', hCv, hp⟩ := Elliptic.boxes hC hCi
  obtain ⟨q, hq, s₀, hs₀, hstep⟩ := Elliptic.exists_step (R := (R + R') / 2) hn hd hK h
    (by linarith) (by linarith) hp
  -- A step length `s` and a number `J` of steps with `R ≤ (J + 1) s ≤ (R + R') / 2`.
  obtain ⟨s, hs, hs₁, hs₂⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ s₀ ∧ (s : ℝ) ≤ (R' - R) / 4 :=
    ⟨min s₀ ((R' - R) / 4).toNNReal, lt_min hs₀ (Real.toNNReal_pos.mpr (by linarith)),
      min_le_left _ _, by
        rw [NNReal.coe_min, Real.coe_toNNReal _ (by linarith)]
        exact min_le_right _ _⟩
  have hs' : (0 : ℝ) < s := hs
  let J := ⌈R / s⌉₊
  have hJ : R ≤ (J + 1) * s := by
    have := (div_le_iff₀ hs').mp (Nat.le_ceil (R / s))
    nlinarith
  have hJ' : (J + 1) * s ≤ (R + R') / 2 := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hR hs').le) hs'
    rw [add_mul, div_mul_cancel₀ _ hs'.ne'] at this
    linarith
  let A (j : ℕ) : Set (State n 1) := {x | dist (Elliptic.vec x) v ≤ (j + 1) * s}
  have hA (j : ℕ) : MeasurableSet (A j) :=
    (isClosed_le (Elliptic.continuous_vec.dist continuous_const) continuous_const).measurableSet
  have hbox (j : ℕ) (hj : j ≤ J) (x : State n 1) (hx : x ∈ A j) :
      Elliptic.vec x ∈ Metric.closedBall v ((R + R') / 2) := by
    have : (j : ℝ) ≤ J := Nat.cast_le.mpr hj
    exact (show dist (Elliptic.vec x) v ≤ (j + 1) * s from hx).trans (by nlinarith)
  -- From `A (j + 1)` a step aims at distance at most `j s` from `v` and misses it by less than `s`.
  have hmove : ∀ j < J, ∀ x ∈ A (j + 1), ENNReal.ofReal q ≤ K (s ^ 2) x (A j) := by
    intro j hj x hx
    have hx' : dist (Elliptic.vec x) v ≤ (j + 2) * s := by
      have : dist (Elliptic.vec x) v ≤ ((j + 1 : ℕ) + 1) * s := hx
      push_cast at this
      linarith
    have hj' : (0 : ℝ) < j + 2 := by positivity
    let y := AffineMap.lineMap v (Elliptic.vec x) ((j : ℝ) / (j + 2))
    have h₁ : dist (Elliptic.vec x) y ≤ 2 * s := by
      rw [dist_right_lineMap, one_sub_div hj'.ne', add_sub_cancel_left, Real.norm_eq_abs,
        abs_of_pos (by positivity), dist_comm, div_mul_eq_mul_div, div_le_iff₀ hj']
      linarith
    have h₂ : dist y v ≤ j * s := by
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by positivity), dist_comm,
        div_mul_eq_mul_div, div_le_iff₀ hj', mul_assoc, mul_comm (s : ℝ)]
      exact mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg j)
    refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
      ((hstep s hs hs₁ y x (hbox (j + 1) hj x hx) h₁).1.trans (measureReal_mono fun u hu => ?_))
    have h₃ := dist_triangle (Elliptic.vec u) y v
    exact (show dist (Elliptic.vec u) v ≤ (j + 1) * s by linarith [Metric.mem_ball.mp hu])
  have hreach (x : State n 1) (hx : x ∈ C) : q ^ J ≤ (K (J • s ^ 2) x).real (A 0) := by
    have := chain hK hA hmove J le_rfl x ((Metric.mem_closedBall.mp (hCv x hx)).trans hJ)
    rwa [← ENNReal.ofReal_pow hq.le, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at this
  have hnear (x : State n 1) (hx : x ∈ A 0) : dist (Elliptic.vec x) v ≤ 2 * s := by
    have : dist (Elliptic.vec x) v ≤ ((0 : ℕ) + 1) * s := hx
    push_cast at this
    linarith
  refine ⟨J • s ^ 2 + s ^ 2, q * (q ^ J * q ^ J), by positivity, fun x hx y hy => ?_⟩
  rw [hK.add]
  exact tvDist_comp_le (hA 0) hq.le (by positivity) (fun u hu w hw =>
    (hstep s hs hs₁ v u (hbox 0 (Nat.zero_le _) u hu) (hnear u hu)).2 w
      (hbox 0 (Nat.zero_le _) w hw) (hnear w hw)) (hreach x hx) (hreach y hy)

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
