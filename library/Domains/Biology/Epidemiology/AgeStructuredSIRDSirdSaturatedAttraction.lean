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
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.Nagumo
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Attractivity of the disease-free set under saturated vaccination feedback

Consider the age-structured SIRD model of `Domains.Biology.Epidemiology.AgeStructuredSIRD` in
closed loop with a Lipschitz saturation of the quotient feedback whose gains satisfy
`Domains.Biology.Epidemiology.AgeStructuredSIRD.Parameters.GainCondition`. The rates are
nonnegative on the population box, each state of the box has a global solution, and every such
solution converges to one disease-free equilibrium at which effective vaccination has ceased.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_saturated_attraction`:
  nonnegative rates on the box, global existence, and convergence of every global solution from
  an admissible initial state.

## Proof

* **Sign.** Where the clipping bound is positive, the susceptible count and the infection pressure
  are positive. There the denominator of the raw law is negative, and the gain condition makes the
  numerator nonpositive: the infection pressure is at most the contact row sum, and its rate of
  change is at least minus the largest removal rate times the pressure.
* **Existence.** The closed-loop field is locally Lipschitz. For nonnegative rates a short Euler
  step from a state of the box stays in the box, so the field lies in the positive tangent cone
  and Nagumo's theorem makes the box forward invariant. The box is compact, hence the maximal
  solution exists at all nonnegative times.
* **Convergence.** A solution of the integral equation is differentiable on `[0, ∞)`. In the box the
  susceptible counts are nonincreasing, the recovered and deceased counts are nondecreasing, and
  all are bounded, so they converge; the infected counts converge by conservation of the class
  sizes. The limit is an equilibrium. Vanishing of its removal and vaccination flows, which are
  nonnegative, gives zero infected counts and zero products of rate and susceptible count.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates saturated feedback in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Filter MeasureTheory Set Topology

variable {n : ℕ} (m : Parameters n)

/-! ### Nonnegative rates -/

private lemma force_mono {i j : Fin n → ℝ} (h : i ≤ j) (k : Fin n) : m.force i k ≤ m.force j k := by
  unfold Parameters.force
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) m.transmission_mem.1.le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h l) (m.contact_nonneg k l))
    (m.size_pos l).le

private lemma force_smul (c : ℝ) (i : Fin n → ℝ) (k : Fin n) :
    m.force (fun j => c * i j) k = c * m.force i k := by
  simp only [Parameters.force, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma force_nonneg {y : State n} (hy : y ∈ m.box) (k : Fin n) : 0 ≤ m.force y.1.2 k :=
  mul_nonneg m.transmission_mem.1.le <| Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (m.contact_nonneg k j) (hy j).2.1) (m.size_pos j).le

private lemma force_le {y : State n} (hy : y ∈ m.box) (k : Fin n) :
    m.force y.1.2 k ≤ ∑ j, m.contact k j := by
  have hs : ∑ j, m.contact k j * y.1.2 j / m.size j ≤ ∑ j, m.contact k j := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [div_le_iff₀ (m.size_pos j)]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hy j
    exact mul_le_mul_of_nonneg_left (by linarith) (m.contact_nonneg k j)
  have h0 : 0 ≤ ∑ j, m.contact k j * y.1.2 j / m.size j := Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (m.contact_nonneg k j) (hy j).2.1) (m.size_pos j).le
  exact (mul_le_of_le_one_left h0 m.transmission_mem.2).trans hs

/-- When the gains satisfy
`Domains.Biology.Epidemiology.AgeStructuredSIRD.Parameters.GainCondition`, the raw law is
nonnegative in each class with a positive susceptible count and positive infection pressure, at
every state of the box. -/
private lemma law_nonneg {a : Gains n} (ha : m.GainCondition a) {y : State n} (hy : y ∈ m.box)
    {k : Fin n} (hS : 0 < y.1.1 k) (hF : 0 < m.force y.1.2 k) : 0 ≤ m.law a y k := by
  obtain ⟨h1, h2⟩ := ha k
  set Γ := Finset.univ.sup' ⟨⟨0, m.classes⟩, Finset.mem_univ _⟩ m.removal with hΓ
  have hle (j : Fin n) : m.removal j ≤ Γ := Finset.le_sup' m.removal (Finset.mem_univ j)
  have hslope : -Γ * m.force y.1.2 k ≤ m.force (m.slope y) k := by
    rw [← force_smul]
    refine force_mono m (fun j => ?_) k
    have h3 : 0 ≤ y.1.1 j * m.force y.1.2 j := mul_nonneg (hy j).1 (force_nonneg m hy j)
    have h4 := mul_le_mul_of_nonneg_right (hle j) (hy j).2.1
    simp only [Parameters.slope]
    linarith
  have hM := force_le m hy k
  have h5 := mul_nonneg hS.le (sub_nonneg.2 hslope)
  have h6 := mul_nonneg (mul_nonneg hS.le hF.le) (sub_nonneg.2 hM)
  have h7 := mul_nonneg (sub_nonneg.2 h1.le) (hy k).2.1
  refine div_nonneg_of_nonpos ?_ ?_
  · rw [h2]
    have h8 : m.slope y k = y.1.1 k * m.force y.1.2 k - m.removal k * y.1.2 k := rfl
    simp only [Parameters.drift]
    rw [h8]
    linarith
  · exact neg_nonpos.2 (mul_nonneg (mul_nonneg (m.efficacy_mem k).1.le hS.le) hF.le)

/-- A saturation of the raw law is nonnegative on the box when the gains satisfy
`Domains.Biology.Epidemiology.AgeStructuredSIRD.Parameters.GainCondition`. -/
private lemma saturation_nonneg {a : Gains n} (ha : m.GainCondition a) {s i : Fin n → ℝ} {cap : ℝ}
    {θ : State n → Fin n → ℝ} (hsat : m.IsSaturation a s i cap θ) {y : State n} (hy : y ∈ m.box)
    (k : Fin n) : 0 ≤ θ y k := by
  obtain ⟨hsi, hcap, -, c, d, hcd, hθ⟩ := hsat
  rw [hθ y hy k]
  set b := min cap (min (c k * max 0 (min (y.1.1 k - s k) (y.1.2 k - i k)))
    (d k * m.force y.1.2 k)) with hb
  have hF := force_nonneg m hy k
  have hb0 : 0 ≤ b := le_min hcap.le
    (le_min (mul_nonneg (hcd k).1.le (le_max_left _ _)) (mul_nonneg (hcd k).2.le hF))
  rcases hb0.eq_or_lt with h | h
  · rw [← h, neg_zero]
    exact le_max_left _ _
  · obtain ⟨-, h1⟩ := lt_min_iff.1 h
    obtain ⟨h1, h2⟩ := lt_min_iff.1 h1
    have h3 := (lt_max_iff.1 (pos_of_mul_pos_right h1 (hcd k).1.le)).resolve_left (lt_irrefl 0)
    have h4 := (lt_min_iff.1 h3).1
    have h5 := (hsi k).1
    exact le_max_of_le_right (le_min hb0 (law_nonneg m ha hy (by linarith)
      (pos_of_mul_pos_right h2 (hcd k).2.le)))

/-! ### The closed loop -/

/-- The closed-loop field of a locally Lipschitz feedback is locally Lipschitz. -/
private lemma locallyLipschitz_field {θ : State n → Fin n → ℝ} (hθ : LocallyLipschitz θ) :
    LocallyLipschitz fun x => m.field x (θ x) := by
  have hforce (k) : ContDiff ℝ 1 fun p : State n × (Fin n → ℝ) => m.force p.1.1.2 k := by
    simp only [Parameters.force, div_eq_mul_inv]
    fun_prop
  have h : ContDiff ℝ 1 fun p : State n × (Fin n → ℝ) => m.field p.1 p.2 :=
    ((contDiff_pi.2 fun k => by have := hforce k; fun_prop).prodMk
      (contDiff_pi.2 fun k => by have := hforce k; unfold Parameters.slope; fun_prop)).prodMk
      ((contDiff_pi.2 fun k => by fun_prop).prodMk (contDiff_pi.2 fun k => by fun_prop))
  have hgraph : LocallyLipschitz fun x : State n => (x, θ x) := LocallyLipschitz.id.prodMk hθ
  have hcomp := h.locallyLipschitz.comp hgraph
  exact hcomp

private lemma isCompact_box : IsCompact m.box := by
  have hsub : m.box ⊆ Icc 0 ((m.size, m.size), (m.size, m.size)) := by
    intro x hx
    refine ⟨⟨⟨fun k => (hx k).1, fun k => (hx k).2.1⟩, fun k => (hx k).2.2.1,
      fun k => (hx k).2.2.2.1⟩, ⟨fun k => ?_, fun k => ?_⟩, fun k => ?_, fun k => ?_⟩
    all_goals
      obtain ⟨h1, h2, h3, h4, h5⟩ := hx k
      dsimp only
      linarith
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  simp only [Parameters.box, ofPred_forall, ofPred_and]
  refine isClosed_iInter fun k => ?_
  refine (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <|
    (isClosed_le ?_ ?_).inter (isClosed_eq ?_ ?_)
  all_goals fun_prop

/-- Nonnegative rates point into the box: a short Euler step from a state of the box stays there. -/
private lemma field_mem_posTangentConeAt {y : State n} (hy : y ∈ m.box) {u : Fin n → ℝ}
    (hu : ∀ k, 0 ≤ u k) : m.field y u ∈ posTangentConeAt m.box y := by
  rw [Nagumo.mem_posTangentConeAt_iff]
  intro ε hε δ hδ
  have hF := force_nonneg m hy
  have hγ (k) : 0 < m.removal k := m.removal_pos k
  have hη (k) : 0 < m.efficacy k := (m.efficacy_mem k).1
  set C := ∑ k, (m.force y.1.2 k + m.efficacy k * u k + m.removal k) with hC
  have hk (k) : m.force y.1.2 k + m.efficacy k * u k + m.removal k ≤ C :=
    Finset.single_le_sum (f := fun k => m.force y.1.2 k + m.efficacy k * u k + m.removal k)
      (fun j _ => add_nonneg (add_nonneg (hF j) (mul_nonneg (hη j).le (hu j))) (hγ j).le)
      (Finset.mem_univ k)
  have hC0 : 0 < C := (add_pos_of_nonneg_of_pos (add_nonneg (hF ⟨0, m.classes⟩)
    (mul_nonneg (hη _).le (hu _))) (hγ _)).trans_le (hk ⟨0, m.classes⟩)
  obtain ⟨h, hh0, hh⟩ := exists_between (lt_min hδ (inv_pos.2 hC0))
  obtain ⟨hhδ, hhC⟩ := lt_min_iff.1 hh
  have hhC' : h * C ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hhC.le hC0.le
    rwa [inv_mul_cancel₀ hC0.ne'] at this
  refine ⟨h, hh0, hhδ, y + h • m.field y u, fun k => ?_, by simp [mul_nonneg hε.le hh0.le]⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy k
  have h6 := mul_nonneg (hη k).le (hu k)
  have hk' : h * (m.force y.1.2 k + m.efficacy k * u k + m.removal k) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hk k) hh0.le).trans hhC'
  have h7 : 0 ≤ h * m.removal k := mul_nonneg hh0.le (hγ k).le
  have h8 : 0 ≤ h * (m.force y.1.2 k + m.efficacy k * u k) :=
    mul_nonneg hh0.le (add_nonneg (hF k) h6)
  have h9 : 0 ≤ h * m.recovery k * y.1.2 k := by
    have := m.recovery_nonneg k
    positivity
  have h10 : 0 ≤ h * m.mortality k * y.1.2 k := by
    have := m.mortality_nonneg k
    positivity
  have h11 : 0 ≤ h * (m.efficacy k * u k) * y.1.1 k := by positivity
  have h12 : 0 ≤ h * (y.1.1 k * m.force y.1.2 k) := mul_nonneg hh0.le (mul_nonneg h1 (hF k))
  have h13 := mul_nonneg h1 (show 0 ≤ 1 - h * (m.force y.1.2 k + m.efficacy k * u k) by linarith)
  have h14 := mul_nonneg h2 (show 0 ≤ 1 - h * m.removal k by linarith)
  have h15 : m.removal k = m.recovery k + m.mortality k := rfl
  simp only [Parameters.field, Parameters.slope, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [← h5, h15]
    ring

/-- For locally Lipschitz feedback, a solution of the closed-loop integral equation on `[0, ∞)`
is an integral curve of the closed-loop field there. -/
private lemma isIntegralCurveOn {θ : State n → Fin n → ℝ} (hθ : LocallyLipschitz θ)
    {x : ℝ → State n} (hx : m.IsSolutionOn (θ ∘ x) x (Ici 0)) :
    IsIntegralCurveOn x (fun _ y => m.field y (θ y)) (Ici 0) := by
  have hcont : ContinuousOn x (Ici 0) := by
    intro t ht
    have ht1 : (0 : ℝ) ≤ t + 1 := by linarith [mem_Ici.1 ht]
    have h1 : ContinuousOn x (Icc 0 (t + 1)) := by
      have h2 := intervalIntegral.continuousOn_primitive_interval' (hx (t + 1) ht1).1 left_mem_uIcc
      rw [uIcc_of_le ht1] at h2
      exact (continuousOn_const.add h2).congr fun s hs => (hx s hs.1).2
    refine (h1 t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one t)))
      fun s hs => ⟨hs.1, (mem_Iio.1 hs.2).le⟩
  have hg : Continuous fun s : ℝ => m.field (x (max 0 s)) (θ (x (max 0 s))) :=
    (locallyLipschitz_field m hθ).continuous.comp <|
      hcont.comp_continuous (by fun_prop) fun s => le_max_left 0 s
  have heq : ∀ t ∈ Ici (0 : ℝ),
      x t = x 0 + ∫ s in (0 : ℝ)..t, m.field (x (max 0 s)) (θ (x (max 0 s))) := by
    intro t ht
    rw [(hx t ht).2]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [Function.comp_apply, max_eq_right hs.1]
  intro t ht
  have hd := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add (x 0)
  simp only [max_eq_right (mem_Ici.1 ht)] at hd
  exact hd.hasDerivWithinAt.congr heq (heq t ht)

/-- Locally Lipschitz feedback that is nonnegative on the box keeps closed-loop solutions from the
box in the box. -/
private lemma mem_box {θ : State n → Fin n → ℝ} (hθ : LocallyLipschitz θ)
    (hpos : ∀ y ∈ m.box, ∀ k, 0 ≤ θ y k) {T : ℝ} (hT : 0 ≤ T) {x : ℝ → State n}
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (m.field (x t) (θ (x t))) (Icc 0 T) t)
    (h₀ : x 0 ∈ m.box) : x T ∈ m.box :=
  Nagumo.mapsTo_of_mem_posTangentConeAt (locallyLipschitz_field m hθ) (isCompact_box m).isClosed
    (fun y hy => field_mem_posTangentConeAt m hy (hpos y hy)) hx h₀ ⟨hT, le_rfl⟩

/-- Locally Lipschitz feedback, nonnegative on the box, has a global solution from each state of
the box: the maximal solution cannot leave the box, so it exists at all positive times. -/
private lemma exists_solution {θ : State n → Fin n → ℝ} (hθ : LocallyLipschitz θ)
    (hpos : ∀ y ∈ m.box, ∀ k, 0 ≤ θ y k) {x₀ : State n} (h₀ : x₀ ∈ m.box) :
    ∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn (θ ∘ x) x (Ici 0) := by
  have hF := locallyLipschitz_field m hθ
  obtain ⟨I, x, hx₀, -, h0I, hI, hx, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (fun p : ℝ × State n => m.field p.2 (θ p.2)) 0 x₀ isOpen_univ trivial
      (hF.continuous.comp continuous_snd).continuousOn fun p _ => by
        obtain ⟨C, s, hs, hC⟩ := hF p.2
        exact ⟨C, univ ×ˢ s, prod_mem_nhds univ_mem hs,
          fun t y z hy hz => hC.dist_le_mul y hy.1.2 z hz.1.2⟩
  have hbox : ∀ t ∈ I, 0 ≤ t → x t ∈ m.box := fun t ht ht0 =>
    mem_box m hθ hpos ht0 (fun s hs => (hx s (hI 0 h0I t ht hs)).2.hasDerivWithinAt) (hx₀ ▸ h₀)
  have hall : ∀ T, 0 ≤ T → T ∈ I := by
    intro T hT
    by_contra hTI
    obtain ⟨⟨c, hc, hout⟩, -⟩ := hexit (Icc 0 T ×ˢ m.box) (isCompact_Icc.prod (isCompact_box m))
      (subset_univ _)
    have hmem : max c 0 ∈ I := by rcases max_choice c 0 with h | h <;> rwa [h]
    refine hout _ hmem (le_max_left _ _) ⟨⟨le_max_right _ _, ?_⟩, hbox _ hmem (le_max_right _ _)⟩
    by_contra h
    exact hTI (hI 0 h0I _ hmem ⟨hT, (not_le.1 h).le⟩)
  refine ⟨x, hx₀, fun t ht => ?_⟩
  have hsub : uIcc 0 t ⊆ I := fun s hs => hall s (by rw [uIcc_of_le ht] at hs; exact hs.1)
  have hint : IntervalIntegrable (fun s => m.field (x s) ((θ ∘ x) s)) volume 0 t :=
    ContinuousOn.intervalIntegrable <| hF.continuous.comp_continuousOn fun s hs =>
      (hx s (hsub hs)).2.continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun s => m.field (x s) ((θ ∘ x) s)) (fun s hs => (hx s (hsub hs)).2) hint
  exact ⟨hint, by rw [hftc, add_sub_cancel]⟩

/-! ### Convergence -/

/-- A function on `[0, ∞)` with nonnegative derivative and an upper bound converges. -/
private lemma exists_tendsto_of_deriv_nonneg {f f' : ℝ → ℝ} {B : ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Ici 0) t)
    (hf' : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f' t) (hB : ∀ t ∈ Ici (0 : ℝ), f t ≤ B) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
    fun t ht => hf' t (interior_subset ht)
  have hmono' : Monotone fun t => f (max 0 t) := fun s t hst =>
    hmono (le_max_left _ _) (le_max_left _ _) (max_le_max le_rfl hst)
  refine ⟨_, (tendsto_atTop_ciSup hmono' ⟨B, ?_⟩).congr' ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hB _ (le_max_left _ _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [max_eq_right ht]

/-- Under locally Lipschitz feedback that is nonnegative on the box, a global closed-loop solution
from the box converges to a disease-free equilibrium: susceptible counts are nonincreasing, removed
counts are nondecreasing, and the limit is a zero of the closed-loop field. -/
private lemma tendsToDiseaseFree {θ : State n → Fin n → ℝ} (hθ : LocallyLipschitz θ)
    (hpos : ∀ y ∈ m.box, ∀ k, 0 ≤ θ y k) {x : ℝ → State n} (h₀ : x 0 ∈ m.box)
    (hx : m.IsSolutionOn (θ ∘ x) x (Ici 0)) : m.TendsToDiseaseFree θ x := by
  have hd := isIntegralCurveOn m hθ hx
  have hbox : ∀ t ∈ Ici (0 : ℝ), x t ∈ m.box := fun t ht =>
    mem_box m hθ hpos ht (fun s hs => (hd s hs.1).mono Icc_subset_Ici_self) h₀
  have hη (k) : 0 < m.efficacy k := (m.efficacy_mem k).1
  have hvac : ∀ y ∈ m.box, ∀ k, 0 ≤ m.efficacy k * θ y k * y.1.1 k := fun y hy k =>
    mul_nonneg (mul_nonneg (hη k).le (hpos y hy k)) (hy k).1
  have hS (k) : ∃ L, Tendsto (fun t => (x t).1.1 k) atTop (𝓝 L) := by
    obtain ⟨L, hL⟩ := exists_tendsto_of_deriv_nonneg (f := fun t => -(x t).1.1 k) (B := 0)
      (fun t ht => (hasDerivWithinAt_pi.1
        (hd t ht).hasFDerivWithinAt.fst.fst.hasDerivWithinAt k).fun_neg)
      (fun t ht => by
        have h1 := mul_nonneg (hbox t ht k).1 (force_nonneg m (hbox t ht) k)
        have h2 := hvac _ (hbox t ht) k
        simp [Parameters.field]
        linarith)
      (fun t ht => neg_nonpos.2 (hbox t ht k).1)
    exact ⟨-L, by simpa using hL.neg⟩
  have hR (k) : ∃ L, Tendsto (fun t => (x t).2.1 k) atTop (𝓝 L) :=
    exists_tendsto_of_deriv_nonneg (B := m.size k)
      (fun t ht => hasDerivWithinAt_pi.1
        (hd t ht).hasFDerivWithinAt.snd.fst.hasDerivWithinAt k)
      (fun t ht => by
        have h1 := mul_nonneg (m.recovery_nonneg k) (hbox t ht k).2.1
        have h2 := hvac _ (hbox t ht) k
        simp [Parameters.field]
        linarith)
      (fun t ht => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hbox t ht k
        linarith)
  have hD (k) : ∃ L, Tendsto (fun t => (x t).2.2 k) atTop (𝓝 L) :=
    exists_tendsto_of_deriv_nonneg (B := m.size k)
      (fun t ht => hasDerivWithinAt_pi.1
        (hd t ht).hasFDerivWithinAt.snd.snd.hasDerivWithinAt k)
      (fun t ht => by
        have h1 := mul_nonneg (m.mortality_nonneg k) (hbox t ht k).2.1
        simpa [Parameters.field] using h1)
      (fun t ht => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hbox t ht k
        linarith)
  choose S hS using hS
  choose R hR using hR
  choose D hD using hD
  have hI (k) : Tendsto (fun t => (x t).1.2 k) atTop (𝓝 (m.size k - S k - R k - D k)) := by
    refine (((tendsto_const_nhds.sub (hS k)).sub (hR k)).sub (hD k)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [(hbox t ht k).2.2.2.2]
  have hlim : Tendsto x atTop (𝓝 ((S, fun k => m.size k - S k - R k - D k), (R, D))) :=
    ((tendsto_pi_nhds.2 hS).prodMk_nhds (tendsto_pi_nhds.2 hI)).prodMk_nhds
      ((tendsto_pi_nhds.2 hR).prodMk_nhds (tendsto_pi_nhds.2 hD))
  generalize ((S, fun k => m.size k - S k - R k - D k), (R, D)) = y at hlim
  have hy : y ∈ m.box := (isCompact_box m).isClosed.mem_of_tendsto hlim
    ((eventually_ge_atTop 0).mono hbox)
  have hzero := MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto hd
    (locallyLipschitz_field m hθ).continuous.continuousAt hlim
  refine ⟨y, hy, fun k => ?_, hlim⟩
  have h1 : m.recovery k * y.1.2 k + m.efficacy k * θ y k * y.1.1 k = 0 :=
    congrFun (congrArg (fun z : State n => z.2.1) hzero) k
  have h2 : m.mortality k * y.1.2 k = 0 := congrFun (congrArg (fun z : State n => z.2.2) hzero) k
  have h3 := mul_nonneg (m.recovery_nonneg k) (hy k).2.1
  have h4 := hvac y hy k
  have h5 : (m.recovery k + m.mortality k) * y.1.2 k = 0 := by linarith
  have h6 : m.efficacy k * (θ y k * y.1.1 k) = 0 := by linarith
  exact ⟨(mul_eq_zero.1 h5).resolve_left (m.removal_pos k).ne',
    (mul_eq_zero.1 h6).resolve_left (hη k).ne'⟩

variable (a : Gains n)

/-- Sonveaux, Prieur, Besançon and Winkin state that saturated feedback with the prescribed
gains keeps the disease-free set pointwise attractive. Here the feedback is Lipschitz, the
gains satisfy the nonnegativity prescription and each class has positive cutoffs whose sum
is below its size. On the box clip the raw law symmetrically at the minimum of a positive cap,
a positive multiple of the smaller cutoff excess (positive part), and a positive multiple of
infection pressure, with fixed multipliers per class. The rates are nonnegative on the box.
From each admissible initial state there is a global solution, and every such solution
converges in all four compartments to one disease-free equilibrium with no continuing
vaccination flow.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates saturated feedback in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_saturated_attraction (ha : m.GainCondition a) (s i : Fin n → ℝ)
    (cap : ℝ) (θ : State n → Fin n → ℝ) (hsat : m.IsSaturation a s i cap θ)
    (x₀ : State n) (h₀ : x₀ ∈ m.box) :
    (∀ y ∈ m.box, ∀ k, 0 ≤ θ y k) ∧
    (∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn (θ ∘ x) x (Ici 0)) ∧
    ∀ x : ℝ → State n, x 0 = x₀ → m.IsSolutionOn (θ ∘ x) x (Ici 0) → m.TendsToDiseaseFree θ x := by
  have hpos : ∀ y ∈ m.box, ∀ k, 0 ≤ θ y k := fun y hy k => saturation_nonneg m ha hsat hy k
  obtain ⟨-, -, ⟨K, hK⟩, -⟩ := hsat
  exact ⟨hpos, exists_solution m hK.locallyLipschitz hpos h₀, fun x hx₀ hx =>
    tendsToDiseaseFree m hK.locallyLipschitz hpos (hx₀ ▸ h₀) hx⟩

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
