/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeStructuredSIRD
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import MathlibExt.Analysis.ODE.IntegralEquationComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The age-structured SIRD model has global solutions for integrable vaccination rates

This module proves one theorem about the age-structured SIRD model with an open-loop input. The
vaccination rates are nonnegative on `[0, ∞)` and integrable on every interval `[0, T]`. They
need not be continuous or bounded. From every state of the population box there is a solution
in integral form on `[0, ∞)`.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_input_exists`

## Proof

The input is replaced by zero at negative times, and the susceptible and infected counts in the
field by their projections onto `[0, N]`, where `N` is the class size. The clipped field at the
rates `v` is Lipschitz in the state with a constant `C (1 + ‖v‖)`. Along the input this is a
locally integrable function `ℓ` of time. The integral equation of the clipped field is a fixed
point problem for a map on bounded continuous curves, after the deviation from the initial
state is divided by `exp (2 ∫₀ᵗ ℓ)`. The map contracts distances by at least half, so it has a
fixed point. This
gives a solution of the clipped equation on `[0, ∞)`.

Whenever one of the four counts of a class is negative, the clipped field does not decrease it.
Hence all counts stay nonnegative. The four rates of change of a class add up to zero, so the
class total stays `N`. The solution therefore stays in the population box, where clipping does
nothing.

## References

* The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
  locates positive invariance in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and
  J. J. Winkin, arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Filter MeasureTheory Set Topology

/-! ### Global solutions for a locally integrable input -/

/-- An upper bound for `∫₀ᵀ ℓ(s) exp (2 ∫₀ˢ ℓ)` (half the integral of `(exp (2 ∫₀ˢ ℓ))'`). -/
private lemma integral_mul_exp_le {ℓ : ℝ → ℝ} (hℓ : ∀ a b, IntervalIntegrable ℓ volume a b)
    (h₀ : ∀ t, 0 ≤ ℓ t) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, ℓ s * Real.exp (2 * ∫ r in (0 : ℝ)..s, ℓ r) ≤
      Real.exp (2 * ∫ r in (0 : ℝ)..T, ℓ r) / 2 := by
  have hmono : Monotone fun t => Real.exp (2 * ∫ r in (0 : ℝ)..t, ℓ r) := fun a b hab => by
    have h : 0 ≤ (∫ r in (0 : ℝ)..b, ℓ r) - ∫ r in (0 : ℝ)..a, ℓ r := by
      rw [intervalIntegral.integral_interval_sub_left (hℓ 0 b) (hℓ 0 a)]
      exact intervalIntegral.integral_nonneg_of_forall hab h₀
    exact Real.exp_le_exp.2 (by linarith)
  have hle := (hmono.monotoneOn (uIcc 0 T)).intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.2 (hmono hT))] at hle
  have hderiv : (∫ s in (0 : ℝ)..T, deriv (fun t => Real.exp (2 * ∫ r in (0 : ℝ)..t, ℓ r)) s) =
      ∫ s in (0 : ℝ)..T, 2 * (ℓ s * Real.exp (2 * ∫ r in (0 : ℝ)..s, ℓ r)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(hℓ 0 T).ae_hasDerivAt_integral] with s hs hsT
    rw [(((hs (uIoc_subset_uIcc hsT) 0 left_mem_uIcc).const_mul 2).exp).deriv]
    ring
  rw [hderiv, intervalIntegral.integral_const_mul] at hle
  linarith [hle.2, Real.exp_pos (2 * ∫ r in (0 : ℝ)..(0 : ℝ), ℓ r)]

/-- Global existence for `x' = F(x, v(t))` in integral form when `v` is locally integrable and
the continuous field `F(·, v)` is Lipschitz with constant `C (1 + ‖v‖)`, with the same bound on
its size at the initial state. -/
private lemma exists_global_integral_solution {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup U] {F : E → U → E}
    (hF : Continuous fun p : E × U => F p.1 p.2) {C : ℝ} (hC : 0 ≤ C) (x₀ : E)
    (hlip : ∀ y z v, ‖F y v - F z v‖ ≤ C * (1 + ‖v‖) * ‖y - z‖)
    (hbound : ∀ v, ‖F x₀ v‖ ≤ C * (1 + ‖v‖))
    {v : ℝ → U} (hv : ∀ a b, IntervalIntegrable v volume a b) :
    ∃ x : ℝ → E, Continuous x ∧ x 0 = x₀ ∧
      (∀ a b, IntervalIntegrable (fun s => F (x s) (v s)) volume a b) ∧
      ∀ t ≥ 0, x t = x₀ + ∫ s in (0 : ℝ)..t, F (x s) (v s) := by
  set ℓ : ℝ → ℝ := fun t => C * (1 + ‖v t‖) with hℓdef
  have hℓ (a b : ℝ) : IntervalIntegrable ℓ volume a b :=
    (intervalIntegrable_const.add (hv a b).norm).const_mul C
  have hℓ₀ (t : ℝ) : 0 ≤ ℓ t := by positivity
  set W : ℝ → ℝ := fun t => Real.exp (2 * ∫ r in (0 : ℝ)..t, ℓ r) with hWdef
  have hWc : Continuous W :=
    Real.continuous_exp.comp (continuous_const.mul (intervalIntegral.continuous_primitive hℓ 0))
  have hWpos (t : ℝ) : 0 < W t := Real.exp_pos _
  have hWone {t : ℝ} (ht : 0 ≤ t) : 1 ≤ W t :=
    Real.one_le_exp (mul_nonneg zero_le_two (intervalIntegral.integral_nonneg_of_forall ht hℓ₀))
  -- the field along a continuous curve is integrable
  have hsize (y : E) (w : U) : ‖F y w‖ ≤ C * (1 + ‖w‖) * (1 + ‖y - x₀‖) := by
    have h := norm_add_le (F y w - F x₀ w) (F x₀ w)
    rw [sub_add_cancel] at h
    linarith [hlip y x₀ w, hbound w]
  have hint {x : ℝ → E} (hx : Continuous x) (a b : ℝ) :
      IntervalIntegrable (fun s => F (x s) (v s)) volume a b :=
    ((hℓ a b).mul_continuousOn (g := fun s => 1 + ‖x s - x₀‖) (by fun_prop)).mono_fun'
      (hF.comp_aestronglyMeasurable
        (hx.aestronglyMeasurable.prodMk (hv a b).def'.aestronglyMeasurable))
      (ae_of_all _ fun s => hsize (x s) (v s))
  -- one step of the iteration gains a factor two in the weighted norm
  have hstep {g : ℝ → E} {d T : ℝ} (hT : 0 ≤ T)
      (hg : ∀ s, 0 ≤ s → ‖g s‖ ≤ ℓ s * W s * d) (hd : 0 ≤ d) :
      ‖(W T)⁻¹ • ∫ s in (0 : ℝ)..T, g s‖ ≤ d / 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hT
      (ae_of_all volume fun s hs => hg s hs.1.le)
      (((hℓ 0 T).mul_continuousOn hWc.continuousOn).mul_const d)
    rw [intervalIntegral.integral_mul_const] at h
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hWpos T)).le, inv_mul_le_iff₀ (hWpos T)]
    calc _ ≤ _ := h
      _ ≤ W T / 2 * d := mul_le_mul_of_nonneg_right (integral_mul_exp_le hℓ hℓ₀ hT) hd
      _ = W T * (d / 2) := by ring
  -- the curve that belongs to a weighted deviation, and the Picard map for such deviations
  let curve (z : BoundedContinuousFunction ℝ E) (s : ℝ) : E := x₀ + W s • z s
  have hcurve (z : BoundedContinuousFunction ℝ E) : Continuous (curve z) :=
    continuous_const.add (hWc.smul z.continuous)
  have hprim (z : BoundedContinuousFunction ℝ E) :
      Continuous fun t => (W (max t 0))⁻¹ • ∫ s in (0 : ℝ)..max t 0, F (curve z s) (v s) := by
    have hm : Continuous fun t : ℝ => max t 0 := by fun_prop
    exact ((hWc.comp hm).inv₀ fun t => (hWpos _).ne').smul
      ((intervalIntegral.continuous_primitive (hint (hcurve z)) 0).comp hm)
  have hpicard (z : BoundedContinuousFunction ℝ E) (t : ℝ) :
      ‖(W (max t 0))⁻¹ • ∫ s in (0 : ℝ)..max t 0, F (curve z s) (v s)‖ ≤ (1 + ‖z‖) / 2 := by
    refine hstep (le_max_right t 0) (fun s hs => (hsize _ _).trans ?_) (by positivity)
    rw [mul_assoc (ℓ s)]
    refine mul_le_mul_of_nonneg_left ?_ (hℓ₀ s)
    have h : ‖curve z s - x₀‖ ≤ W s * ‖z‖ := by
      rw [show curve z s - x₀ = W s • z s from add_sub_cancel_left _ _, norm_smul,
        Real.norm_of_nonneg (hWpos s).le]
      exact mul_le_mul_of_nonneg_left (z.norm_coe_le_norm s) (hWpos s).le
    linarith [hWone hs]
  let Φ (z : BoundedContinuousFunction ℝ E) : BoundedContinuousFunction ℝ E :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hprim z) _ (hpicard z)
  have hΦ : ContractingWith (1 / 2) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro t
    change ‖(W (max t 0))⁻¹ • (∫ s in (0 : ℝ)..max t 0, F (curve z s) (v s)) -
      (W (max t 0))⁻¹ • ∫ s in (0 : ℝ)..max t 0, F (curve y s) (v s)‖ ≤ _
    rw [← smul_sub, ← intervalIntegral.integral_sub (hint (hcurve z) _ _) (hint (hcurve y) _ _)]
    refine (hstep (d := ‖z - y‖) (le_max_right t 0) (fun s _ => (hlip _ _ _).trans ?_)
      (norm_nonneg _)).trans_eq (by norm_num; ring)
    rw [mul_assoc (ℓ s)]
    refine mul_le_mul_of_nonneg_left ?_ (hℓ₀ s)
    rw [show curve z s - curve y s = W s • (z - y) s by
      simp only [curve, sub_apply, smul_sub, add_sub_add_left_eq_sub],
      norm_smul, Real.norm_of_nonneg (hWpos s).le]
    exact mul_le_mul_of_nonneg_left ((z - y).norm_coe_le_norm s) (hWpos s).le
  obtain ⟨z, hz⟩ : ∃ z, Φ z = z := ⟨_, hΦ.fixedPoint_isFixedPt⟩
  have heq (t : ℝ) (ht : 0 ≤ t) : curve z t = x₀ + ∫ s in (0 : ℝ)..t, F (curve z s) (v s) := by
    have h : (W (max t 0))⁻¹ • (∫ s in (0 : ℝ)..max t 0, F (curve z s) (v s)) = z t :=
      congrArg (fun f : BoundedContinuousFunction ℝ E => f t) hz
    rw [max_eq_left ht] at h
    change x₀ + W t • z t = _
    rw [← h, smul_inv_smul₀ (hWpos t).ne']
  refine ⟨curve z, hcurve z, ?_, hint (hcurve z), heq⟩
  rw [heq 0 le_rfl, intervalIntegral.integral_same, add_zero]

/-- A linear functional that starts nonnegative and does not decrease while it is negative
stays nonnegative along a solution in integral form. -/
private lemma nonneg_of_integral_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x g : ℝ → E} (hx : Continuous x)
    (hg : ∀ a b, IntervalIntegrable g volume a b)
    (heq : ∀ t ≥ 0, x t = x 0 + ∫ s in (0 : ℝ)..t, g s) (φ : E →L[ℝ] ℝ) (h₀ : 0 ≤ φ (x 0))
    (hφ : ∀ s ≥ 0, φ (x s) < 0 → 0 ≤ φ (g s)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ (x t) := by
  have hi : IntegrableOn (fun s => φ (g s)) (Icc 0 t) :=
    φ.integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 (hg 0 t))
  have h := MathlibExt.Analysis.ODE.neg_integral_le_of_integral_eq (y := fun s => φ (x s))
    (g := fun _ => 0) (φ.continuous.comp hx).continuousOn h₀ hi integrableOn_zero
    (fun _ _ => le_rfl)
    (fun s hs => by
      rw [heq s hs.1, map_add, φ.intervalIntegral_comp_comm (hg 0 s)])
    (fun s hs hneg => by simpa using hφ s hs.1 hneg) (right_mem_Icc.2 ht)
  simpa using h

/-! ### The clipped model -/

variable {n : ℕ} (m : Parameters n)

/-- The projection of the counts of one compartment onto `[0, N]`. -/
private def clip (w : Fin n → ℝ) (k : Fin n) : ℝ := max 0 (min (w k) (m.size k))

private lemma lipschitzWith_clip : LipschitzWith 1 (clip m) :=
  LipschitzWith.of_dist_le_mul fun v w => (dist_pi_le_iff (by positivity)).2 fun k =>
    (((LipschitzWith.eval k).min_const _).const_max 0).dist_le_mul v w

private lemma clip_nonneg (w : Fin n → ℝ) (k : Fin n) : 0 ≤ clip m w k := le_max_left _ _

private lemma clip_eq_zero {w : Fin n → ℝ} {k : Fin n} (h : w k < 0) : clip m w k = 0 :=
  max_eq_left ((min_le_left _ _).trans h.le)

private lemma clip_eq_self {w : Fin n → ℝ} (h : ∀ k, 0 ≤ w k ∧ w k ≤ m.size k) :
    clip m w = w :=
  funext fun k => by rw [clip, min_eq_left (h k).2, max_eq_right (h k).1]

/-- The clipped susceptible and infected counts of a state. -/
private def clipPair (y : State n) : (Fin n → ℝ) × (Fin n → ℝ) := (clip m y.1.1, clip m y.1.2)

private lemma lipschitzWith_clipPair : LipschitzWith 1 (clipPair m) := by
  have h₁ : LipschitzWith 1 fun y : State n => clip m y.1.1 := by
    simpa using! (lipschitzWith_clip m).comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_fst)
  have h₂ : LipschitzWith 1 fun y : State n => clip m y.1.2 := by
    simpa using! (lipschitzWith_clip m).comp (LipschitzWith.prod_snd.comp LipschitzWith.prod_fst)
  simpa using! h₁.prodMk h₂

private lemma clipPair_mem (y : State n) :
    clipPair m y ∈ Metric.closedBall (0 : (Fin n → ℝ) × (Fin n → ℝ)) ‖m.size‖ := by
  have h (w : Fin n → ℝ) : ‖clip m w‖ ≤ ‖m.size‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
      rw [Real.norm_of_nonneg (clip_nonneg m w k)]
      exact max_le (norm_nonneg _)
        ((min_le_right _ _).trans ((Real.le_norm_self _).trans (norm_le_pi_norm m.size k)))
  rw [mem_closedBall_zero_iff]
  exact norm_prod_le_iff.2 ⟨h _, h _⟩

/-- The SIRD field at the clipped counts. -/
private noncomputable def clippedField (y : State n) (v : Fin n → ℝ) : State n :=
  m.field (clipPair m y, 0) v

/-- The transfer of effectively vaccinated susceptibles to the recovered compartment. -/
private def transfer (s v : Fin n → ℝ) : State n :=
  ((-(m.efficacy * v * s), 0), (m.efficacy * v * s, 0))

private lemma field_eq_add_transfer (q : (Fin n → ℝ) × (Fin n → ℝ)) (v : Fin n → ℝ) :
    m.field (q, 0) v = m.field (q, 0) 0 + transfer m q.1 v := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext k
  · simp [Parameters.field, transfer]
    ring
  · simp [Parameters.field, transfer, Parameters.slope]
  · simp [Parameters.field, transfer]
  · simp [Parameters.field, transfer]

private lemma transfer_sub (s s' v : Fin n → ℝ) :
    transfer m s v - transfer m s' v = transfer m (s - s') v := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext k <;>
    simp [transfer] <;> ring

private lemma norm_transfer_le (s v : Fin n → ℝ) :
    ‖transfer m s v‖ ≤ ‖m.efficacy‖ * ‖v‖ * ‖s‖ := by
  have h : ‖m.efficacy * v * s‖ ≤ ‖m.efficacy‖ * ‖v‖ * ‖s‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have h₀ : ‖(0 : Fin n → ℝ)‖ ≤ ‖m.efficacy‖ * ‖v‖ * ‖s‖ := by
    rw [norm_zero]
    positivity
  exact norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨(norm_neg _).trans_le h, h₀⟩,
    norm_prod_le_iff.2 ⟨h, h₀⟩⟩

private lemma contDiff_uncontrolled :
    ContDiff ℝ 1 fun q : (Fin n → ℝ) × (Fin n → ℝ) => m.field (q, 0) 0 := by
  simp only [Parameters.field, Parameters.force]
  refine ((contDiff_pi.2 fun k => ?_).prodMk (contDiff_pi.2 fun k => ?_)).prodMk
    ((contDiff_pi.2 fun k => ?_).prodMk (contDiff_pi.2 fun k => ?_))
  · fun_prop
  · simp only [Parameters.slope, Parameters.force]
    fun_prop
  · fun_prop
  · fun_prop

private lemma continuous_clippedField :
    Continuous fun p : State n × (Fin n → ℝ) => clippedField m p.1 p.2 := by
  have hq : Continuous fun p : State n × (Fin n → ℝ) => clipPair m p.1 :=
    (lipschitzWith_clipPair m).continuous.comp continuous_fst
  have ht : Continuous fun p : State n × (Fin n → ℝ) => transfer m (clipPair m p.1).1 p.2 := by
    have h := (continuous_const (y := m.efficacy)).mul (continuous_snd (X := State n)) |>.mul
      hq.fst
    exact (h.neg.prodMk continuous_const).prodMk (h.prodMk continuous_const)
  exact (((contDiff_uncontrolled m).continuous.comp hq).add ht).congr fun p =>
    (field_eq_add_transfer m _ _).symm

private lemma exists_clippedField_bounds (x₀ : State n) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ y z v, ‖clippedField m y v - clippedField m z v‖ ≤ C * (1 + ‖v‖) * ‖y - z‖) ∧
    ∀ v, ‖clippedField m x₀ v‖ ≤ C * (1 + ‖v‖) := by
  obtain ⟨L, hL⟩ := (contDiff_uncontrolled m).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : (Fin n → ℝ) × (Fin n → ℝ)) ‖m.size‖) (isCompact_closedBall _ _)
  set A := ‖m.field (clipPair m x₀, 0) 0‖
  set B := ‖(clipPair m x₀).1‖
  refine ⟨L + ‖m.efficacy‖ + A + ‖m.efficacy‖ * B, by positivity, fun y z v => ?_, fun v => ?_⟩
  · have hq : ‖clipPair m y - clipPair m z‖ ≤ ‖y - z‖ := by
      simpa [dist_eq_norm] using (lipschitzWith_clipPair m).dist_le_mul y z
    have h₁ := hL.dist_le_mul _ (clipPair_mem m y) _ (clipPair_mem m z)
    rw [dist_eq_norm, dist_eq_norm] at h₁
    have h₂ := norm_transfer_le m ((clipPair m y).1 - (clipPair m z).1) v
    have h₃ : ‖(clipPair m y).1 - (clipPair m z).1‖ ≤ ‖y - z‖ := (norm_fst_le _).trans hq
    rw [clippedField, clippedField, field_eq_add_transfer, field_eq_add_transfer m (clipPair m z),
      add_sub_add_comm, transfer_sub]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ L * ‖y - z‖ + ‖m.efficacy‖ * ‖v‖ * ‖y - z‖ := by
        exact add_le_add (h₁.trans (by gcongr)) (h₂.trans (by gcongr))
      _ ≤ _ := by
        have h : 0 ≤ (L * ‖v‖ + ‖m.efficacy‖ + (A + ‖m.efficacy‖ * B) * (1 + ‖v‖)) * ‖y - z‖ := by
          positivity
        linarith
  · rw [clippedField, field_eq_add_transfer]
    have h₂ := norm_transfer_le m (clipPair m x₀).1 v
    have h : 0 ≤ (L + ‖m.efficacy‖) * (1 + ‖v‖) + A * ‖v‖ + ‖m.efficacy‖ * B := by positivity
    linarith [norm_add_le (m.field (clipPair m x₀, 0) 0) (transfer m (clipPair m x₀).1 v)]

private lemma force_nonneg {i : Fin n → ℝ} (hi : ∀ k, 0 ≤ i k) (k : Fin n) : 0 ≤ m.force i k :=
  mul_nonneg m.transmission_mem.1.le <| Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (m.contact_nonneg k j) (hi j)) (m.size_pos j).le

/-- Solutions of the clipped equation with nonnegative rates stay in the population box. -/
private lemma mem_box_of_clipped_solution {v : ℝ → Fin n → ℝ} (hv : ∀ t k, 0 ≤ v t k)
    {x : ℝ → State n} (hx : Continuous x)
    (hg : ∀ a b, IntervalIntegrable (fun s => clippedField m (x s) (v s)) volume a b)
    (heq : ∀ t ≥ 0, x t = x 0 + ∫ s in (0 : ℝ)..t, clippedField m (x s) (v s))
    (h₀ : x 0 ∈ m.box) {t : ℝ} (ht : 0 ≤ t) : x t ∈ m.box := by
  intro k
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let S : State n →L[ℝ] ℝ := p ∘L .fst ℝ _ _ ∘L .fst ℝ _ _
  let I : State n →L[ℝ] ℝ := p ∘L .snd ℝ _ _ ∘L .fst ℝ _ _
  let R : State n →L[ℝ] ℝ := p ∘L .fst ℝ _ _ ∘L .snd ℝ _ _
  let D : State n →L[ℝ] ℝ := p ∘L .snd ℝ _ _ ∘L .snd ℝ _ _
  obtain ⟨hS, hI, hR, hD, hN⟩ := h₀ k
  have hstay (φ : State n →L[ℝ] ℝ) (hφ₀ : 0 ≤ φ (x 0))
      (hφ : ∀ s ≥ 0, φ (x s) < 0 → 0 ≤ φ (clippedField m (x s) (v s))) : 0 ≤ φ (x t) :=
    nonneg_of_integral_solution hx hg heq φ hφ₀ hφ ht
  have hvac (s : ℝ) : 0 ≤ m.efficacy k * v s k * clip m (x s).1.1 k :=
    mul_nonneg (mul_nonneg (m.efficacy_mem k).1.le (hv s k)) (clip_nonneg m _ k)
  refine ⟨hstay S hS fun s _ hneg => ?_, hstay I hI fun s _ hneg => ?_,
    hstay R hR fun s _ _ => ?_, hstay D hD fun s _ _ => ?_, ?_⟩
  · change 0 ≤ -(clip m (x s).1.1 k * m.force (clip m (x s).1.2) k) -
      m.efficacy k * v s k * clip m (x s).1.1 k
    rw [clip_eq_zero m (show (x s).1.1 k < 0 from hneg)]
    simp
  · change 0 ≤ clip m (x s).1.1 k * m.force (clip m (x s).1.2) k -
      m.removal k * clip m (x s).1.2 k
    rw [clip_eq_zero m (show (x s).1.2 k < 0 from hneg), mul_zero, sub_zero]
    exact mul_nonneg (clip_nonneg m _ k) (force_nonneg m (clip_nonneg m _) k)
  · exact add_nonneg (mul_nonneg (m.recovery_nonneg k) (clip_nonneg m _ k)) (hvac s)
  · exact mul_nonneg (m.mortality_nonneg k) (clip_nonneg m _ k)
  · have htotal (s : ℝ) : (S + I + R + D) (clippedField m (x s) (v s)) = 0 := by
      change -(clip m (x s).1.1 k * m.force (clip m (x s).1.2) k) -
        m.efficacy k * v s k * clip m (x s).1.1 k +
        (clip m (x s).1.1 k * m.force (clip m (x s).1.2) k -
          (m.recovery k + m.mortality k) * clip m (x s).1.2 k) +
        (m.recovery k * clip m (x s).1.2 k + m.efficacy k * v s k * clip m (x s).1.1 k) +
        m.mortality k * clip m (x s).1.2 k = 0
      ring
    have h := congrArg (S + I + R + D) (heq t ht)
    rw [map_add, ← (S + I + R + D).intervalIntegral_comp_comm (hg 0 t)] at h
    simp only [htotal, intervalIntegral.integral_zero, add_zero] at h
    exact h.trans hN

/-- Sonveaux, Prieur, Besançon and Winkin state that nonnegative vaccination allows forward
evolution in the population box. The existence target asks for a solution on the whole half-line
from each state in the box for nonnegative rates integrable on every finite initial interval.
The rates need not be continuous.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates positive invariance in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_input_exists (u : ℝ → Fin n → ℝ) (hu : ∀ t ≥ 0, ∀ k, 0 ≤ u t k)
    (hint : ∀ T ≥ 0, IntervalIntegrable u volume 0 T) (x₀ : State n) (h₀ : x₀ ∈ m.box) :
    ∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn u x (Ici 0) := by
  -- rates at negative times play no role
  set v : ℝ → Fin n → ℝ := indicator (Ici 0) u with hvdef
  have hvu {s : ℝ} (hs : 0 ≤ s) : v s = u s := indicator_of_mem (mem_Ici.2 hs) u
  have hv (t : ℝ) (k : Fin n) : 0 ≤ v t k := by
    rcases le_or_gt 0 t with ht | ht
    · exact hvu ht ▸ hu t ht k
    · rw [hvdef, indicator_of_notMem (notMem_Ici.2 ht)]
      exact le_rfl
  have hvint (a b : ℝ) : IntervalIntegrable v volume a b := by
    rw [intervalIntegrable_iff, hvdef,
      integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_right (max a b) 0)).1
      (hint _ (le_max_right (max a b) 0))).mono_set fun s hs => ?_
    exact ⟨hs.1, hs.2.2.trans (le_max_left _ _)⟩
  obtain ⟨C, hC, hlip, hbound⟩ := exists_clippedField_bounds m x₀
  obtain ⟨x, hx, hx₀, hg, heq⟩ := exists_global_integral_solution (continuous_clippedField m) hC
    x₀ hlip hbound hvint
  rw [← hx₀] at heq h₀
  have hbox {t : ℝ} (ht : 0 ≤ t) : x t ∈ m.box :=
    mem_box_of_clipped_solution m hv hx hg heq h₀ ht
  have hfield {s : ℝ} (hs : 0 ≤ s) : clippedField m (x s) (v s) = m.field (x s) (u s) := by
    have hS : clip m (x s).1.1 = (x s).1.1 := clip_eq_self m fun k => by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hbox hs k
      constructor <;> linarith
    have hI : clip m (x s).1.2 = (x s).1.2 := clip_eq_self m fun k => by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hbox hs k
      constructor <;> linarith
    rw [clippedField, clipPair, hS, hI, hvu hs]
    rfl
  refine ⟨x, hx₀, fun t ht => ⟨(hg 0 t).congr fun s hs => ?_, ?_⟩⟩
  · rw [uIoc_of_le (mem_Ici.1 ht)] at hs
    exact hfield hs.1.le
  · rw [heq t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (mem_Ici.1 ht)] at hs
    exact hfield hs.1

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
