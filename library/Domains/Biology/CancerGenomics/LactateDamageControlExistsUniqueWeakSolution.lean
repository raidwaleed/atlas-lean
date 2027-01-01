/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateDamageControl

import Domains.Biology.CancerGenomics.LactateDamageControlWeakSolutionDamageSeparation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.MetricSpace.CoveringNumbers
import MathlibExt.Analysis.ODE.BoundedFlow
import MathlibExt.Analysis.ODE.GronwallIntegral
import MathlibExt.Analysis.ODE.SmoothDependence
import MathlibExt.Analysis.PDE.SobolevEmbeddingContinuous
import MathlibExt.Analysis.PDE.WeakMollification

/-!
# Existence and uniqueness of weak solutions of the lactate–damage system

This module proves existence and almost-everywhere uniqueness for each fixed control in the
lactate–damage tumour model of `Domains.Biology.CancerGenomics.LactateDamageControl` (continuous
dependence on the control is a separate open target). Let the model `P` satisfy the
hypotheses (H1)–(H9), and let `χ = (χ₁, χ₂)` be a control in `U` with `χ₂ ≥ 0` almost everywhere in
`Q`. Then the state system has a weak solution, and any two weak solutions for `χ` have the same
density `φ`, lactate `σ`, displacement `u` and damage `z` almost everywhere in `Q`. All other
declarations of the module are private.

## Main results

* `WantedExt.Biology.CancerGenomics.LactateDamageControlWanted.existsUnique_weakSolution`: the
  existence and the uniqueness.

## Proof

* *One linear step.* The nonlinear terms are truncated, so that they are bounded and Lipschitz. For
  a given state `a`, the step solves four linear problems: first the displacement (from `a`), by
  Picard iteration in time and the Lax–Milgram theorem, and then the density and lactate (from `a`)
  and the damage (using both `a` and the newly solved displacement gradient `b.Du`), by a
  projection argument for linear parabolic problems.
* *Boundary.* A field `N` with normal component one gives the boundary terms of the lactate equation
  as integrals over `Ω`. The surface measure and the integral of the divergence of `F N` bound each
  other for `F ≥ 0`: one bound uses a covering argument and the other the mass distribution
  principle for the Hausdorff measure.
* *Regularity.* Estimates up to the boundary bound the gradients of the density, of the damage and
  of the displacement of the output in `L^∞(0, T; L⁴)`. They use flows of tangential fields, and no
  charts.
* *Contraction.* With these bounds (including an `L⁴` bound on the displacement gradient of one
  output) and the embedding `H¹(Ω) ⊂ L⁴(Ω)`, for `d ∈ {2, 3}`, the step contracts a weighted
  `L²(0, T; H¹)` distance on the density, lactate and damage components.
* *Existence.* The iterates converge to a fixed point. Comparison with constants, and with a linear
  function of time for the lactate, shows that the truncations do not act on it, so it gives a weak
  solution.
* *Uniqueness.* Every weak solution is a fixed point of the step: its density and its lactate are in
  the range where the truncations do not act, and its damage is too, by the strict separation of `z`
  from `0` and `1`
  (`WantedExt.Biology.CancerGenomics.LactateDamageControlWanted.weakSolution_damage_separation`).
  Two fixed points agree by the contraction estimate.

## References

* G. Cavalleri, A. Miranville, "Optimal control on a brain tumor growth model with lactate
  metabolism, viscoelastic effects, and tissue damage", *Discrete Contin. Dyn. Syst. Ser. B* 32
  (2026), 219–245, <https://doi.org/10.3934/dcdsb.2025129>. Numbering follows the preprint
  arXiv:2503.17049v1: Definition 2.5, Theorem 2.6, Proposition 2.8 and Theorem 3.1.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

namespace WantedExt.Biology.CancerGenomics.LactateDamageControlWanted

section Helpers

open MeasureTheory Set Filter
open Function (uncurry)
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

/-! ### Square integrable functions

The real `L²` seminorm `n2`, convergence `L2Lim` in `L²`, and Riesz representation of
functionals that are bounded in `L²`. -/

section L2Part

section L2
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The real `L²` seminorm. -/
private noncomputable def n2 (μ : Measure α) (f : α → ℝ) : ℝ := (eLpNorm f 2 μ).toReal

private lemma n2_nonneg (f : α → ℝ) : 0 ≤ n2 μ f := ENNReal.toReal_nonneg

private lemma eLpNorm_eq_n2 {f : α → ℝ} (hf : MemLp f 2 μ) : eLpNorm f 2 μ = ENNReal.ofReal
    (n2 μ f) :=
  (ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne).symm

private lemma n2_congr {f g : α → ℝ} (h : f =ᵐ[μ] g) : n2 μ f = n2 μ g := by
  rw [n2, n2, eLpNorm_congr_ae h]

private lemma imul {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

private lemma isub2 [IsFiniteMeasure μ] {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x - g x) μ := (hf.sub hg).integrable (by norm_num)

private lemma integral_mul_eq_inner {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp [h1, h2, mul_comm]

private lemma n2_eq_norm {f : α → ℝ} (hf : MemLp f 2 μ) : n2 μ f = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, n2]

private lemma n2_sq {f : α → ℝ} (hf : MemLp f 2 μ) : n2 μ f ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [n2_eq_norm hf, ← real_inner_self_eq_norm_sq, ← integral_mul_eq_inner hf hf]
  simp only [pow_two]

private lemma abs_integral_mul_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ n2 μ f * n2 μ g := by
  rw [integral_mul_eq_inner hf hg, n2_eq_norm hf, n2_eq_norm hg]
  exact abs_real_inner_le_norm _ _

private lemma n2_add_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    n2 μ (fun x => f x + g x) ≤ n2 μ f + n2 μ g := by
  have h := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add, ← n2_eq_norm, ← n2_eq_norm, ← n2_eq_norm] at h
  exact h

private lemma n2_neg (f : α → ℝ) : n2 μ (fun x => -f x) = n2 μ f := by
  rw [n2, n2]; congr 1; exact eLpNorm_neg f 2 μ

private lemma n2_sub_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    n2 μ (fun x => f x - g x) ≤ n2 μ f + n2 μ g := by
  have h := n2_add_le hf hg.neg
  simp only [Pi.neg_apply] at h
  rw [show n2 μ (-g) = n2 μ g from n2_neg g] at h
  simpa only [sub_eq_add_neg] using h

private lemma n2_sub_comm (f g : α → ℝ) : n2 μ (fun x => f x - g x) = n2 μ (fun x => g x - f x) :=
  by
  rw [← n2_neg]; congr 1; ext x; ring

private lemma n2_zero : n2 μ (fun _ => 0) = 0 := by simp [n2]

private lemma n2_const_mul (c : ℝ) (f : α → ℝ) : n2 μ (fun x => c * f x) = |c| * n2 μ f := by
  have := eLpNorm_const_smul c f 2 μ
  rw [n2, n2]
  change (eLpNorm (c • f) 2 μ).toReal = _
  rw [this, ENNReal.toReal_mul]
  simp

private lemma n2_sum_le {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    n2 μ (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, n2 μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n2_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (n2_add_le (hf a (by simp)) (memLp_finsetSum s fun i hi => hf i (by simp [hi]))).trans ?_
    gcongr
    exact ih fun i hi => hf i (by simp [hi])

private lemma n2_le_of_ae {f g : α → ℝ} (hg : MemLp g 2 μ) (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) :
    n2 μ f ≤ n2 μ g := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hf h)
  · rw [n2, eLpNorm_of_not_aestronglyMeasurable hf]
    exact n2_nonneg g

private lemma memLp_mul_bdd {a f : α → ℝ} {C : ℝ} (ha : AEStronglyMeasurable a μ)
    (hC : ∀ᵐ x ∂μ, |a x| ≤ C) (hf : MemLp f 2 μ) : MemLp (fun x => a x * f x) 2 μ := by
  refine (hf.const_mul C).mono (ha.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (abs_nonneg _)

private lemma n2_mul_le {a f : α → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ x ∂μ, |a x| ≤ C) (hf : MemLp f 2 μ) : n2 μ (fun x => a x * f x) ≤ C * n2 μ f := by
  have := n2_le_of_ae (f := fun x => a x * f x) (hf.const_mul C) (by
    filter_upwards [hC] with x hx
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (abs_nonneg _))
  exact this.trans (by rw [n2_const_mul, abs_of_nonneg hC0])

private lemma n2_le_of_sq_le {f : α → ℝ} {C : ℝ} (hf : MemLp f 2 μ) (hC : 0 ≤ C)
    (h : ∫ x, f x ^ 2 ∂μ ≤ C ^ 2) : n2 μ f ≤ C := by
  rw [← n2_sq hf] at h
  exact le_of_sq_le_sq h hC |> fun h => h

private lemma n2_const [IsFiniteMeasure μ] (c : ℝ) : n2 μ (fun _ => c) = |c| * √(μ.real univ) := by
  have h : MemLp (fun _ : α => c) 2 μ := memLp_const c
  have h2 := n2_sq h
  rw [← sq_eq_sq₀ (n2_nonneg _) (by positivity), h2, mul_pow, Real.sq_sqrt (by positivity)]
  simp [mul_comm]

private lemma n2_le_of_abs_le [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, |f x| ≤ C) : n2 μ f ≤ C * √(μ.real univ) := by
  have := n2_le_of_ae (f := f) (memLp_const (μ := μ) (p := 2) C)
    (by simpa [abs_of_nonneg hC] using h)
  rwa [n2_const, abs_of_nonneg hC] at this

private lemma ae_eq_zero_of_n2 {f : α → ℝ} (hf : MemLp f 2 μ) (h : n2 μ f = 0) : f =ᵐ[μ] 0 := by
  have : eLpNorm f 2 μ = 0 := by rw [eLpNorm_eq_n2 hf, h, ENNReal.ofReal_zero]
  exact (eLpNorm_eq_zero_iff (by norm_num)).mp this

/-- Convergence in `L²`, with membership. -/
private structure L2Lim (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ) : Prop where
  mem : ∀ k, MemLp (f k) 2 μ
  mem_lim : MemLp g 2 μ
  lim : Tendsto (fun k => n2 μ (fun x => f k x - g x)) atTop (𝓝 0)

private lemma L2Lim.of_eLpNorm {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ)
    (hg : MemLp g 2 μ) (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    L2Lim μ f g :=
  ⟨hf, hg, (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h⟩

private lemma L2Lim.eLpNorm {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) :
    Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0) := by
  have := ENNReal.tendsto_ofReal h.lim
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun k => ?_
  exact (eLpNorm_eq_n2 ((h.mem k).sub h.mem_lim)).symm

private lemma L2Lim.toLp {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) :
    Tendsto (fun k => (h.mem k).toLp (f k)) atTop (𝓝 (h.mem_lim.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine h.lim.congr fun k => ?_
  rw [← MemLp.toLp_sub, ← n2_eq_norm]; rfl

private lemma L2Lim.const {g : α → ℝ} (hg : MemLp g 2 μ) : L2Lim μ (fun _ => g) g :=
  ⟨fun _ => hg, hg, by simp [n2_zero]⟩

private lemma L2Lim.integral_mul {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Lim μ f g)
    (h' : L2Lim μ f' g') :
    Tendsto (fun k => ∫ x, f k x * f' k x ∂μ) atTop (𝓝 (∫ x, g x * g' x ∂μ)) := by
  rw [integral_mul_eq_inner h.mem_lim h'.mem_lim]
  refine (h.toLp.inner h'.toLp).congr fun k => ?_
  exact (integral_mul_eq_inner (h.mem k) (h'.mem k)).symm

private lemma L2Lim.n2 {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) :
    Tendsto (fun k => n2 μ (f k)) atTop (𝓝 (n2 μ g)) := by
  rw [n2_eq_norm h.mem_lim]
  exact h.toLp.norm.congr fun k => (n2_eq_norm _).symm

private lemma L2Lim.add {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Lim μ f g) (h' : L2Lim μ f' g') :
    L2Lim μ (fun k x => f k x + f' k x) (fun x => g x + g' x) := by
  refine ⟨fun k => (h.mem k).add (h'.mem k), h.mem_lim.add h'.mem_lim, ?_⟩
  have := h.lim.add h'.lim
  rw [add_zero] at this
  refine squeeze_zero (fun k => n2_nonneg _) (fun k => ?_) this
  refine le_trans (le_of_eq ?_) (n2_add_le ((h.mem k).sub h.mem_lim) ((h'.mem k).sub h'.mem_lim))
  congr 1; ext x; ring

private lemma L2Lim.const_mul {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) (c : ℝ) :
    L2Lim μ (fun k x => c * f k x) (fun x => c * g x) := by
  refine ⟨fun k => (h.mem k).const_mul c, h.mem_lim.const_mul c, ?_⟩
  have := h.lim.const_mul |c|
  rw [mul_zero] at this
  refine this.congr fun k => ?_
  rw [← n2_const_mul]; congr 1; ext x; ring

private lemma L2Lim.neg {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) :
    L2Lim μ (fun k x => -f k x) (fun x => -g x) := by
  simpa using h.const_mul (-1)

private lemma L2Lim.sub {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Lim μ f g) (h' : L2Lim μ f' g') :
    L2Lim μ (fun k x => f k x - f' k x) (fun x => g x - g' x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

private lemma L2Lim.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → α → ℝ} {g : ι → α → ℝ}
    (h : ∀ i ∈ s, L2Lim μ (f i) (g i)) :
    L2Lim μ (fun k x => ∑ i ∈ s, f i k x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L2Lim.const (MemLp.zero' (p := 2) (μ := μ) (ε := ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private lemma L2Lim.congr {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Lim μ f g)
    (hf : ∀ k, f k =ᵐ[μ] f' k) (hg : g =ᵐ[μ] g') : L2Lim μ f' g' := by
  refine ⟨fun k => (h.mem k).ae_eq (hf k), h.mem_lim.ae_eq hg, h.lim.congr fun k => n2_congr ?_⟩
  filter_upwards [hf k, hg] with x h1 h2
  rw [h1, h2]

private lemma L2Lim.comp {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : L2Lim μ (fun k => f (φ k)) g :=
  ⟨fun _ => h.mem _, h.mem_lim, h.lim.comp hφ⟩

private lemma L2Lim.exists_ae {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h.eLpNorm).exists_seq_tendsto_ae

/-- simultaneous a.e. convergent subsequence for finitely many sequences -/
private lemma L2Lim.exists_ae_fin {ι : Type*} [Finite ι] {f : ι → ℕ → α → ℝ} {g : ι → α → ℝ}
    (h : ∀ i, L2Lim μ (f i) (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, ∀ i, Tendsto (fun k => f i (φ k) x) atTop (𝓝 (g i x)) := by
  classical
  have key : ∀ s : Set ι, s.Finite → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, ∀ i ∈ s, Tendsto (fun k => f i (φ k) x) atTop (𝓝 (g i x)) := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert a s _ _ ih =>
      obtain ⟨φ, hφ, h1⟩ := ih
      obtain ⟨ψ, hψ, h2⟩ := ((h a).comp hφ.tendsto_atTop).exists_ae
      refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
      filter_upwards [h1, h2] with x h1 h2
      intro i hi
      rcases hi with rfl | hi
      · exact h2
      · exact (h1 i hi).comp hψ.tendsto_atTop
  obtain ⟨φ, hφ, h⟩ := key univ finite_univ
  exact ⟨φ, hφ, by simpa using h⟩

/-- dominated convergence in `L²` -/
private lemma L2Lim.of_dominated {f : ℕ → α → ℝ} {g B : α → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hB : MemLp B 2 μ) (hb : ∀ k, ∀ᵐ x ∂μ, |f k x| ≤ B x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (g x))) : L2Lim μ f g := by
  have hg : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop hf hl
  have hgB : ∀ᵐ x ∂μ, |g x| ≤ B x := by
    filter_upwards [ae_all_iff.mpr hb, hl] with x h1 h2
    exact le_of_tendsto h2.abs (Eventually.of_forall h1)
  have hfm : ∀ k, MemLp (f k) 2 μ := fun k => hB.mono (hf k) (by
    filter_upwards [hb k] with x hx
    simpa using hx.trans (le_abs_self _))
  have hgm : MemLp g 2 μ := hB.mono hg (by
    filter_upwards [hgB] with x hx
    simpa using hx.trans (le_abs_self _))
  refine ⟨hfm, hgm, ?_⟩
  have hsq : Tendsto (fun k => ∫ x, (f k x - g x) ^ 2 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * B x) ^ 2)
      (fun k => ((hf k).sub hg).pow 2) (hB.const_mul 2).integrable_sq ?_ ?_
    · intro k
      filter_upwards [hb k, hgB] with x h1 h2
      rw [Real.norm_eq_abs, abs_pow]
      have := abs_sub (f k x) (g x)
      gcongr
      linarith
    · filter_upwards [hl] with x hx
      simpa using (hx.sub_const (g x)).pow 2
  rw [integral_zero] at hsq
  have := hsq.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun k => ?_
  have := n2_sq ((hfm k).sub hgm)
  simp only [Pi.sub_apply] at this
  rw [← this, Real.sqrt_sq (n2_nonneg _)]
  rfl

/-- product of a boundedly a.e. convergent sequence with an `L²`-convergent one -/
private lemma L2Lim.mul_bdd {a f : ℕ → α → ℝ} {b g : α → ℝ} {C : ℝ}
    (ha : ∀ k, AEStronglyMeasurable (a k) μ)
    (hC : ∀ k, ∀ᵐ x ∂μ, |a k x| ≤ C) (hl : ∀ᵐ x ∂μ, Tendsto (fun k => a k x) atTop (𝓝 (b x)))
    (h : L2Lim μ f g) :
    L2Lim μ (fun k x => a k x * f k x) (fun x => b x * g x) := by
  have h1 : L2Lim μ (fun k x => a k x * g x) (fun x => b x * g x) := by
    refine L2Lim.of_dominated (B := fun x => C * |g x|)
      (fun k => (ha k).mul h.mem_lim.aestronglyMeasurable)
      (h.mem_lim.abs.const_mul C) (fun k => ?_) ?_
    · filter_upwards [hC k] with x hx
      rw [abs_mul]; gcongr
    · filter_upwards [hl] with x hx
      exact hx.mul_const _
  have hC' : ∀ k, ∀ᵐ x ∂μ, |a k x| ≤ |C| := fun k =>
    (hC k).mono fun x hx => hx.trans (le_abs_self C)
  have h2 : L2Lim μ (fun k x => a k x * (f k x - g x)) (fun _ => 0) := by
    refine ⟨fun k => memLp_mul_bdd (ha k) (hC k) ((h.mem k).sub h.mem_lim), MemLp.zero', ?_⟩
    have := h.lim.const_mul |C|
    rw [mul_zero] at this
    refine squeeze_zero (fun k => n2_nonneg _) (fun k => ?_) this
    simp only [sub_zero]
    exact n2_mul_le (abs_nonneg C) (hC' k) ((h.mem k).sub h.mem_lim)
  refine (h1.add h2).congr (fun k => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · simp; ring
  · simp

/-- Fatou in `L²` -/
private lemma n2_le_of_ae_tendsto {f : ℕ → α → ℝ} {g : α → ℝ} {C : ℝ} (hf : ∀ k, MemLp (f k) 2 μ)
    (hC : ∀ k, n2 μ (f k) ≤ C) (hl : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    MemLp g 2 μ ∧ n2 μ g ≤ C := by
  have hC0 : 0 ≤ C := (n2_nonneg _).trans (hC 0)
  have hg : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hf k).aestronglyMeasurable) hl
  have h : eLpNorm g 2 μ ≤ ENNReal.ofReal C := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => (hf k).aestronglyMeasurable) g hg
      hl).trans ?_
    refine liminf_le_of_le (h := fun b hb => ?_)
    obtain ⟨k, hk⟩ := hb.exists
    refine hk.trans ?_
    rw [eLpNorm_eq_n2 (hf k)]
    exact ENNReal.ofReal_le_ofReal (hC k)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal hC0 h⟩

/-- Riesz representation of a functional bounded in `L²` on a space of functions. -/
private lemma riesz_of_bound {V : Type*} [AddCommGroup V] [Module ℝ V] (ι : V →ₗ[ℝ] (α → ℝ))
    (hι : ∀ v, MemLp (ι v) 2 μ) (Λ : V →ₗ[ℝ] ℝ) {C : ℝ}
    (h : ∀ v, |Λ v| ≤ C * n2 μ (ι v)) (hC : 0 ≤ C) :
    ∃ g, MemLp g 2 μ ∧ n2 μ g ≤ C ∧ ∀ v, Λ v = ∫ x, g x * ι v x ∂μ := by
  let e : V →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun v => (hι v).toLp (ι v)
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by simp)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by simp) }
  let K := (LinearMap.range e).topologicalClosure
  let e' : V →ₗ[ℝ] K := e.codRestrict K fun v =>
    (LinearMap.range e).le_topologicalClosure ⟨v, rfl⟩
  have hd : DenseRange e' := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp
      (show (x : Lp ℝ 2 μ) ∈ closure (LinearMap.range e : Set (Lp ℝ 2 μ)) from x.2) ε hε
    exact ⟨e' v, ⟨v, rfl⟩, hv⟩
  have hb : ∀ v, ‖Λ v‖ ≤ C * ‖e' v‖ := fun v => by
    rw [Real.norm_eq_abs]
    refine (h v).trans (le_of_eq ?_)
    rw [n2_eq_norm (hι v)]; rfl
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let F : K →L[ℝ] ℝ := Λ.extendOfNorm e'
  let G : K := (InnerProductSpace.toDual ℝ K).symm F
  have hG : ∀ v, Λ v = inner ℝ (G : Lp ℝ 2 μ) (e v) := fun v => by
    have h1 : F (e' v) = Λ v := LinearMap.extendOfNorm_eq hd ⟨C, hb⟩ v
    have h2 : inner ℝ G (e' v) = F (e' v) := InnerProductSpace.toDual_symm_apply
    rw [← h1, ← h2]; rfl
  refine ⟨(G : Lp ℝ 2 μ), Lp.memLp _, ?_, fun v => ?_⟩
  · have h1 : ‖G‖ = ‖F‖ := LinearIsometryEquiv.norm_map _ _
    have h2 : ‖F‖ ≤ C := LinearMap.opNorm_extendOfNorm_le hd hC hb
    rw [n2, ← Lp.norm_def]
    exact (h1.trans_le h2)
  · rw [hG v, integral_mul_eq_inner (Lp.memLp _) (hι v), Lp.toLp_coeFn]; rfl

end L2

end L2Part

/-! ### Test functions and weak derivatives

`C¹` functions with compact support, the class `H1` of `H¹(Ω)` functions with a chosen weak
gradient, and the class `Approx` of `H¹(Ω)`-limits of test functions. -/

section SmoothPart

open scoped Topology ENNReal NNReal ContDiff Convolution
open ContinuousLinearMap (lsmul)
variable {d : ℕ}

/-- Lebesgue measure on the domain. -/
private noncomputable abbrev om (D : C2Domain d) : Measure (E d) := volume.restrict D.carrier

private instance om_finite (D : C2Domain d) : IsFiniteMeasure (volume.restrict D.carrier) :=
  ⟨by simpa using D.isBounded.measure_lt_top (μ := volume)⟩

/-- `C¹` functions with compact support contained in `W`. -/
private structure C1c (W : Set (E d)) (η : E d → ℝ) : Prop where
  smooth : ContDiff ℝ 1 η
  compact : HasCompactSupport η
  supp : tsupport η ⊆ W

private lemma C1c.of_test {W : Set (E d)} {η : E d → ℝ} (h : IsTestFunctionOn W η) : C1c W η :=
  ⟨h.1.of_le (by simp), h.2.1, h.2.2⟩

private lemma C1c.mono {W W' : Set (E d)} {η : E d → ℝ} (h : C1c W η) (hW : W ⊆ W') : C1c W' η :=
  ⟨h.1, h.2, h.3.trans hW⟩

private lemma pd_cont {η : E d → ℝ} (h : ContDiff ℝ 1 η) (i : Fin d) : Continuous
    (partialDeriv i η) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma pd_mul {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d)
    (x : E d) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.mul
    (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x _ = _
  rw [h]
  simp [partialDeriv]; ring

private lemma pd_add {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d)
    (x : E d) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.add
    (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (f + g) x _ = _
  rw [h]
  simp [partialDeriv]

private lemma pd_const_mul {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (i : Fin d) (x : E d) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.const_mul c).fderiv
  change fderiv ℝ (fun y => c * f y) x _ = _
  rw [h]
  simp [partialDeriv]

private lemma pd_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ} (hf : ∀ j ∈ s, ContDiff ℝ 1 (f j))
    (i : Fin d) (x : E d) :
    partialDeriv i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, partialDeriv i (f j) x := by
  have h := (HasFDerivAt.fun_sum (u := s) fun j hj =>
    ((hf j hj).differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [partialDeriv, h]
  simp [partialDeriv]

private lemma C1c.mul_left {W : Set (E d)} {a η : E d → ℝ} (ha : ContDiff ℝ 1 a) (h : C1c W η) :
    C1c W (fun x => a x * η x) :=
  ⟨ha.mul h.smooth, h.compact.mul_left, (tsupport_mul_subset_right).trans h.supp⟩

private lemma C1c.mul_right {W : Set (E d)} {a η : E d → ℝ} (ha : ContDiff ℝ 1 a) (h : C1c W η) :
    C1c W (fun x => η x * a x) := by
  simpa only [mul_comm] using h.mul_left ha

private lemma C1c.add {W : Set (E d)} {η ξ : E d → ℝ} (h : C1c W η) (h' : C1c W ξ) :
    C1c W (fun x => η x + ξ x) :=
  ⟨h.1.add h'.1, h.2.add h'.2, (tsupport_add η ξ).trans (union_subset h.3 h'.3)⟩

private lemma C1c.pd_compact {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (i : Fin d) :
    HasCompactSupport (partialDeriv i η) :=
  h.compact.fderiv_apply (𝕜 := ℝ) _

private lemma pd_support {η : E d → ℝ} (i : Fin d) : tsupport (partialDeriv i η) ⊆ tsupport η :=
  tsupport_fderiv_apply_subset ℝ _

private lemma pd_eq_zero {η : E d → ℝ} (i : Fin d) {x : E d} (hx : x ∉ tsupport η) :
    partialDeriv i η x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (pd_support i h)

private lemma C1c.memLp {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (μ : Measure (E d))
    [IsFiniteMeasureOnCompacts μ] : MemLp η 2 μ :=
  h.smooth.continuous.memLp_of_hasCompactSupport h.compact

private lemma C1c.memLp_pd {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (i : Fin d)
    (μ : Measure (E d))
    [IsFiniteMeasureOnCompacts μ] : MemLp (partialDeriv i η) 2 μ :=
  (pd_cont h.smooth i).memLp_of_hasCompactSupport (h.pd_compact i)

/-- A continuous function is in `L²` of the bounded domain. -/
private lemma cont_memLp (D : C2Domain d) {f : E d → ℝ} (hf : Continuous f) : MemLp f 2 (om D) := by
  obtain ⟨C, hC⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
      hC x (subset_closure hx))).mono_exponent le_top

private lemma cont_bdd (D : C2Domain d) {f : E d → ℝ} (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ x ∂om D, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|C|, abs_nonneg _, (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
      (hC x (subset_closure hx)).trans (le_abs_self C)⟩

/-- Smooth approximation of `C¹_c` functions in `C¹` norm, with controlled support. -/
private lemma C1c.exists_smooth {W : Set (E d)} (hW : IsOpen W) {ψ : E d → ℝ} (h : C1c W ψ) :
    ∃ η : ℕ → E d → ℝ, (∀ k, IsTestFunctionOn W (η k)) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, |η k x - ψ x| ≤ ε ∧
        ∀ i, |partialDeriv i (η k) x - partialDeriv i ψ x| ≤ ε := by
  obtain ⟨δ, hδ, hδW⟩ := h.compact.isCompact.exists_cthickening_subset_open hW h.supp
  let mol (B : ContDiffBump (0 : E d)) (f : E d → ℝ) : E d → ℝ := B.normed volume ⋆[lsmul ℝ ℝ] f
  let B (k : ℕ) : ContDiffBump (0 : E d) :=
    ⟨δ / (2 * (k + 2)), δ / (k + 2), by positivity, by
      apply div_lt_div_of_pos_left hδ (by positivity)
      have : (0 : ℝ) < k + 2 := by positivity
      linarith⟩
  have hBδ (k : ℕ) : (B k).rOut ≤ δ := by
    change δ / (k + 2) ≤ δ
    apply div_le_self hδ.le
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hB0 : Tendsto (fun k => (B k).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hloc : LocallyIntegrable ψ volume := h.smooth.continuous.locallyIntegrable
  have hpd (k : ℕ) (i : Fin d) (x : E d) :
      partialDeriv i (mol (B k) ψ) x = mol (B k) (partialDeriv i ψ) x := by
    have hl : LocallyIntegrable ((B k).normed volume) volume :=
      (B k).continuous_normed.locallyIntegrable
    have := (h.compact.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hl h.smooth x).fderiv
    simp only [mol]
    rw [partialDeriv, this,
      convolution_precompR_apply _ hl (h.compact.fderiv ℝ) (h.smooth.continuous_fderiv one_ne_zero)]
    rfl
  have key : ∀ g : E d → ℝ, Continuous g → HasCompactSupport g → ∀ ε > 0,
      ∀ᶠ k in atTop, ∀ x, |mol (B k) g x - g x| ≤ ε := by
    intro g hg hgc ε hε
    obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuous_iff.mp
      (hgc.uniformContinuous_of_continuous hg) ε hε
    filter_upwards [hB0.eventually (Iio_mem_nhds hr)] with k hk x
    have := dist_convolution_le (μ := volume) (g := g) (x₀ := x) (z₀ := g x)
      hε.le (by rw [(B k).support_normed_eq]) (B k).nonneg_normed (B k).integral_normed
      hg.aestronglyMeasurable
      (fun y hy => (hr' ((Metric.mem_ball.mp hy).trans hk)).le)
    simpa [mol, Real.dist_eq] using this
  refine ⟨fun k => mol (B k) ψ, fun k => ⟨?_, ?_, ?_⟩, fun ε hε => ?_⟩
  · exact (B k).hasCompactSupport_normed.contDiff_convolution_left _ (B k).contDiff_normed hloc
  · exact (B k).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) h.compact
  · refine (closure_minimal ?_ Metric.isClosed_cthickening).trans hδW
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hx
    rw [(B k).support_normed_eq] at ha
    refine Metric.mem_cthickening_of_dist_le _ b _ _ (subset_closure hb) ?_
    have := (mem_ball_zero_iff.mp ha).le
    simpa [dist_eq_norm] using this.trans (hBδ k)
  · have h1 := key ψ h.smooth.continuous h.compact ε hε
    have h2 := eventually_all.mpr fun i => key _ (pd_cont h.smooth i) (h.pd_compact i) ε hε
    filter_upwards [h1, h2] with k h1 h2 x
    exact ⟨h1 x, fun i => by rw [hpd]; exact h2 i x⟩

/-- uniform convergence gives `L²` convergence on finite measure spaces -/
private lemma L2Lim.of_unif {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, |f k x - g x| ≤ ε) : L2Lim μ f g := by
  refine ⟨hf, hg, ?_⟩
  rw [Metric.tendsto_atTop']
  intro ε hε
  set m := √(μ.real univ)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ε / (2 * (m + 1))) (by positivity))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (n2_nonneg _)]
  have := n2_le_of_abs_le (μ := μ) (C := ε / (2 * (m + 1))) (f := fun x => f k x - g x)
    (by positivity) (.of_forall fun x => hN k hk.le x)
  refine this.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- An `H¹(Ω)` function with its weak gradient. -/
private structure H1 (D : C2Domain d) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : Prop where
  mem : MemLp u 2 (om D)
  memD : ∀ i, MemLp (Du i) 2 (om D)
  weak : ∀ i, IsWeakPartialDerivOn D.carrier i u (Du i)

/-- `H¹(Ω)`-limits of `C¹_c(W)` functions. -/
private def Approx (D : C2Domain d) (W : Set (E d)) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : Prop :=
  ∃ η : ℕ → E d → ℝ, (∀ k, C1c W (η k)) ∧ L2Lim (om D) η u ∧
    ∀ i, L2Lim (om D) (fun k => partialDeriv i (η k)) (Du i)

variable {D : C2Domain d}

/-- integration against functions supported in the domain -/
private lemma setIntegral_eq_of_supp {f : E d → ℝ} (h : ∀ x ∉ D.carrier, f x = 0) :
    ∫ x in D.carrier, f x = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero h

private lemma C1c.eq_zero {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) {x : E d} (hx : x ∉ W) :
    η x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hx (h.supp h')

private lemma C1c.pd_zero {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (i : Fin d) {x : E d}
    (hx : x ∉ W) :
    partialDeriv i η x = 0 :=
  pd_eq_zero i fun h' => hx (h.supp h')

private lemma integral_pd_zero {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (i : Fin d) :
    ∫ x, partialDeriv i η x = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (f := fun _ => (1 : ℝ)) (g := η) (v := EuclideanSpace.single i 1) (by simp)
    (by
      simp only [one_mul]
      exact (pd_cont h.smooth i).integrable_of_hasCompactSupport (h.pd_compact i))
    (by simpa using h.smooth.continuous.integrable_of_hasCompactSupport h.compact)
    (fun _ _ => differentiableAt_const _) (fun x _ => h.smooth.differentiable one_ne_zero x)
  simpa [partialDeriv] using this

/-- `∫_Ω ∂ᵢ η = 0` for `η ∈ C¹_c(Ω)`. -/
private lemma integral_pd_zero_dom {η : E d → ℝ} (h : C1c D.carrier η) (i : Fin d) :
    ∫ x in D.carrier, partialDeriv i η x = 0 := by
  rw [setIntegral_eq_of_supp fun x hx => h.pd_zero i hx, integral_pd_zero h]

/-- smooth functions are in `H¹(Ω)`. -/
private lemma H1.of_smooth {η : E d → ℝ} (h : ContDiff ℝ 1 η) :
    H1 D η (fun i => partialDeriv i η) := by
  refine ⟨cont_memLp D h.continuous, fun i => cont_memLp D (pd_cont h i), fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  have h1 := integral_pd_zero_dom (hψ'.mul_left h) i
  simp only [pd_mul h hψ'.smooth] at h1
  rw [integral_add, add_comm] at h1
  · linarith
  · exact (cont_memLp D (pd_cont h i)).integrable_mul (hψ'.memLp _)
  · exact (cont_memLp D h.continuous).integrable_mul (hψ'.memLp_pd i _)

/-- weak derivatives can be tested with `C¹_c(Ω)` -/
private lemma H1.test {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) {ψ : E d → ℝ}
    (hψ : C1c D.carrier ψ) (i : Fin d) :
    ∫ x in D.carrier, u x * partialDeriv i ψ x = -∫ x in D.carrier, Du i x * ψ x := by
  obtain ⟨η, hη, hlim⟩ := hψ.exists_smooth D.isOpen
  have h1 : L2Lim (om D) η ψ := L2Lim.of_unif (fun k => (C1c.of_test (hη k)).memLp _)
    (hψ.memLp _) fun ε hε => (hlim ε hε).mono fun k hk x => (hk x).1
  have h2 : L2Lim (om D) (fun k => partialDeriv i (η k)) (partialDeriv i ψ) :=
    L2Lim.of_unif (fun k => (C1c.of_test (hη k)).memLp_pd i _)
      (hψ.memLp_pd i _) fun ε hε => (hlim ε hε).mono fun k hk x => (hk x).2 i
  refine tendsto_nhds_unique ((L2Lim.const h.mem).integral_mul h2) ?_
  refine ((L2Lim.const (h.memD i)).integral_mul h1).neg.congr fun k => ?_
  exact (h.weak i _ (hη k)).symm

private lemma H1.of_lim {u : ℕ → E d → ℝ} {Du : ℕ → Fin d → E d → ℝ} {v : E d → ℝ}
    {Dv : Fin d → E d → ℝ} (h : ∀ k, H1 D (u k) (Du k)) (h0 : L2Lim (om D) u v)
    (h1 : ∀ i, L2Lim (om D) (fun k => Du k i) (Dv i)) : H1 D v Dv := by
  refine ⟨h0.mem_lim, fun i => (h1 i).mem_lim, fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  refine tendsto_nhds_unique (h0.integral_mul (L2Lim.const (hψ'.memLp_pd i _))) ?_
  refine ((h1 i).integral_mul (L2Lim.const (hψ'.memLp _))).neg.congr fun k => ?_
  exact ((h k).weak i _ hψ).symm

private lemma Approx.h1 {W : Set (E d)} {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : Approx D W u Du) :
    H1 D u Du := by
  obtain ⟨η, hη, h0, h1⟩ := h
  exact H1.of_lim (fun k => H1.of_smooth (hη k).smooth) h0 h1

private lemma H1.congr {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (h : H1 D u Du) (h0 : u =ᵐ[om D] v)
    (h1 : ∀ i, Du i =ᵐ[om D] Dv i) : H1 D v Dv := by
  refine ⟨h.mem.ae_eq h0, fun i => (h.memD i).ae_eq (h1 i), fun i ψ hψ => ?_⟩
  have e0 : ∫ x in D.carrier, v x * partialDeriv i ψ x =
      ∫ x in D.carrier, u x * partialDeriv i ψ x :=
    integral_congr_ae (h0.mono fun x hx => by simp only [hx])
  have e1 : ∫ x in D.carrier, Dv i x * ψ x = ∫ x in D.carrier, Du i x * ψ x :=
    integral_congr_ae ((h1 i).mono fun x hx => by simp only [hx])
  rw [e0, e1, h.weak i ψ hψ]

private lemma H1.add {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (h : H1 D u Du) (h' : H1 D v Dv) :
    H1 D (fun x => u x + v x) (fun i x => Du i x + Dv i x) := by
  refine ⟨h.mem.add h'.mem, fun i => (h.memD i).add (h'.memD i), fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  simp only [add_mul]
  rw [integral_add (imul h.mem (hψ'.memLp_pd i _))
    (imul h'.mem (hψ'.memLp_pd i _)), integral_add
    (imul (h.memD i) (hψ'.memLp _)) (imul (h'.memD i) (hψ'.memLp _)),
    h.weak i ψ hψ, h'.weak i ψ hψ]
  ring

private lemma H1.const_mul {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) (c : ℝ) :
    H1 D (fun x => c * u x) (fun i x => c * Du i x) := by
  refine ⟨h.mem.const_mul c, fun i => (h.memD i).const_mul c, fun i ψ hψ => ?_⟩
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h.weak i ψ hψ, mul_neg]

private lemma H1.zero : H1 D (fun _ => 0) (fun _ _ => 0) :=
  ⟨MemLp.zero', fun _ => MemLp.zero', fun i ψ _ => by simp⟩

private lemma H1.neg {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) :
    H1 D (fun x => -u x) (fun i x => -Du i x) := by
  simpa using h.const_mul (-1)

private lemma H1.sub {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (h : H1 D u Du) (h' : H1 D v Dv) :
    H1 D (fun x => u x - v x) (fun i x => Du i x - Dv i x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

private lemma H1.sum {ι : Type*} (s : Finset ι) {u : ι → E d → ℝ} {Du : ι → Fin d → E d → ℝ}
    (h : ∀ j ∈ s, H1 D (u j) (Du j)) :
    H1 D (fun x => ∑ j ∈ s, u j x) (fun i x => ∑ j ∈ s, Du j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H1.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- `L²(Ω)`-orthogonality to all test functions gives zero -/
private lemma ae_zero_of_test {f : E d → ℝ} (hf : LocallyIntegrableOn f D.carrier)
    (h : ∀ ψ, IsTestFunctionOn D.carrier ψ → ∫ x in D.carrier, f x * ψ x = 0) :
    f =ᵐ[om D] 0 := by
  rw [Filter.EventuallyEq, om, ae_restrict_iff' D.isOpen.measurableSet]
  refine D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun g hg hgc hgs => ?_
  have := h g ⟨hg, hgc, hgs⟩
  rw [setIntegral_eq_of_supp fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hgs h'), mul_zero]] at this
  simpa [mul_comm] using this

private lemma ae_eq_of_test {f g : E d → ℝ} (hf : MemLp f 2 (om D)) (hg : MemLp g 2 (om D))
    (h : ∀ ψ, IsTestFunctionOn D.carrier ψ →
      ∫ x in D.carrier, f x * ψ x = ∫ x in D.carrier, g x * ψ x) : f =ᵐ[om D] g := by
  have hi : LocallyIntegrableOn (fun x => f x - g x) D.carrier :=
    (show IntegrableOn (fun x => f x - g x) D.carrier from isub2 hf hg).locallyIntegrableOn
  have := ae_zero_of_test hi fun ψ hψ => by
    have hψ' := (C1c.of_test hψ).memLp (om D)
    simp only [sub_mul]
    rw [integral_sub (imul hf hψ') (imul hg hψ'), h ψ hψ, sub_self]
  filter_upwards [this] with x hx
  exact sub_eq_zero.mp hx

private lemma H1.unique {u : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (h : H1 D u Du) (h' : H1 D u Dv)
    (i : Fin d) : Du i =ᵐ[om D] Dv i := by
  refine ae_eq_of_test (h.memD i) (h'.memD i) fun ψ hψ => ?_
  have h1 := h.weak i ψ hψ
  have h2 := h'.weak i ψ hψ
  linarith

/-- product with a `C¹` function -/
private lemma H1.mul_C1 {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) {a : E d → ℝ}
    (ha : ContDiff ℝ 1 a) :
    H1 D (fun x => a x * u x) (fun i x => partialDeriv i a x * u x + a x * Du i x) := by
  obtain ⟨C, _, hC⟩ := cont_bdd D ha.continuous
  have hdu (i : Fin d) : MemLp (fun x => partialDeriv i a x * u x) 2 (om D) := by
    obtain ⟨C', _, hC'⟩ := cont_bdd D (pd_cont ha i)
    exact memLp_mul_bdd (pd_cont ha i).aestronglyMeasurable hC' h.mem
  have hdv (i : Fin d) : MemLp (fun x => a x * Du i x) 2 (om D) :=
    memLp_mul_bdd ha.continuous.aestronglyMeasurable hC (h.memD i)
  refine ⟨memLp_mul_bdd ha.continuous.aestronglyMeasurable hC h.mem,
    fun i => (hdu i).add (hdv i), fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  have h1 := h.test (hψ'.mul_left ha) i
  simp only [pd_mul ha hψ'.smooth, mul_add] at h1
  have i1 := imul (hdu i) (hψ'.memLp (om D))
  have i2 := imul (memLp_mul_bdd ha.continuous.aestronglyMeasurable hC h.mem)
    (hψ'.memLp_pd i (om D))
  rw [integral_add (i1.congr (.of_forall fun x => by ring))
    (i2.congr (.of_forall fun x => by ring))] at h1
  simp only [add_mul]
  rw [integral_add i1 (imul (hdv i) (hψ'.memLp _))]
  have e1 : ∫ x in D.carrier, u x * (partialDeriv i a x * ψ x) =
      ∫ x in D.carrier, partialDeriv i a x * u x * ψ x := by congr 1; ext x; ring
  have e2 : ∫ x in D.carrier, u x * (a x * partialDeriv i ψ x) =
      ∫ x in D.carrier, a x * u x * partialDeriv i ψ x := by congr 1; ext x; ring
  have e3 : ∫ x in D.carrier, Du i x * (a x * ψ x) =
      ∫ x in D.carrier, a x * Du i x * ψ x := by congr 1; ext x; ring
  linarith

end SmoothPart

/-! ### The domain is Lipschitz; bounded representatives

A bounded `C²` domain is a bounded Lipschitz domain. The Sobolev embedding then bounds an
`H²(Ω)` function almost everywhere by its `H²(Ω)` norm. -/

section LipschitzPart

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.CylinderSobolev
open WantedExt.Analysis.SobolevEmbeddingContinuousWanted (sobolev_embedding_continuous)

variable {d : ℕ}

/-! #### `C²` domains are Lipschitz domains -/

/-- If `F` decreases along `ν` up to a small cone error on a ball, then `{F < 0}` lies above a
Lipschitz graph there. The graph function is an explicit supremum over `{0 ≤ F}`. -/
private lemma lipdom_graph {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : V → ℝ}
    {x₀ ν : V} {r m : ℝ} (hν : ‖ν‖ = 1) (hm : 0 < m) (hr : 0 < r) (h0 : 0 ≤ F x₀)
    (hF : ∀ z ∈ ball x₀ r, ∀ y ∈ ball x₀ r, F z - F y + m * ⟪z - y, ν⟫ ≤ m / 4 * ‖z - y‖) :
    ∃ K : ℝ≥0, ∃ γ : V → ℝ, LipschitzWith K γ ∧ (∀ (y : V) (c : ℝ), γ (y + c • ν) = γ y) ∧
      ∀ y ∈ ball x₀ r, (F y < 0 ↔ γ y < ⟪y, ν⟫) := by
  let q (w : V) : V := w - ⟪w, ν⟫ • ν
  have hq (w : V) : ‖q w‖ ≤ 2 * ‖w‖ := by
    have h1 := norm_sub_le w (⟪w, ν⟫ • ν)
    have h2 := abs_real_inner_le_norm w ν
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs] at h1
    rw [hν, mul_one] at h2
    change ‖w - ⟪w, ν⟫ • ν‖ ≤ _
    linarith
  let Z := {z : V // z ∈ ball x₀ r ∧ 0 ≤ F z}
  have : Nonempty Z := ⟨⟨x₀, mem_ball_self hr, h0⟩⟩
  let γ (y : V) : ℝ := ⨆ z : Z, (⟪z.1, ν⟫ - ‖q (y - z.1)‖)
  have hb (y : V) : BddAbove (range fun z : Z => ⟪z.1, ν⟫ - ‖q (y - z.1)‖) := by
    refine ⟨‖x₀‖ + r, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h1 := real_inner_le_norm z.1 ν
    have h2 := norm_le_norm_add_norm_sub' z.1 x₀
    have h3 := mem_ball_iff_norm.mp z.2.1
    rw [hν, mul_one] at h1
    have h4 := norm_nonneg (q (y - z.1))
    dsimp only
    linarith
  refine ⟨2, γ, LipschitzWith.of_le_add_mul 2 fun y y' => ?_, fun y c => ?_, fun y hy => ?_⟩
  · refine ciSup_le fun z => ?_
    have h1 := le_ciSup (hb y') z
    have h2 : q (y' - z.1) = q (y - z.1) + q (y' - y) := by
      simp only [q, inner_sub_left, sub_smul]; abel
    have h3 := norm_add_le (q (y - z.1)) (q (y' - y))
    have h4 := hq (y' - y)
    rw [← h2] at h3
    rw [dist_comm, dist_eq_norm]
    change _ ≤ γ y' at h1
    push_cast
    linarith
  · have (z : Z) : q (y + c • ν - z.1) = q (y - z.1) := by
      simp only [q, inner_sub_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
        hν, sub_smul, add_smul]
      simp only [conj_trivial, one_pow, mul_one]
      abel
    simp only [γ, this]
  · constructor
    · intro hy0
      have key : γ y ≤ ⟪y, ν⟫ + 4 / 5 * (F y / m) := by
        refine ciSup_le fun z => ?_
        have h1 := hF z.1 z.2.1 y hy
        have h2 : ‖z.1 - y‖ ≤ ‖q (y - z.1)‖ + |⟪z.1 - y, ν⟫| := by
          have := norm_add_le (-q (y - z.1)) (⟪z.1 - y, ν⟫ • ν)
          rw [norm_neg, norm_smul, hν, mul_one, Real.norm_eq_abs] at this
          refine le_trans (le_of_eq ?_) this
          congr 1
          simp only [q, inner_sub_left, sub_smul]; abel
        have h3 := z.2.2
        have h4 := norm_nonneg (q (y - z.1))
        have h5 : m * (F y / m) = F y := by field_simp
        have h6 : ⟪z.1, ν⟫ = ⟪y, ν⟫ + ⟪z.1 - y, ν⟫ := by rw [inner_sub_left]; ring
        rw [h6]
        generalize ⟪z.1 - y, ν⟫ = t at *
        generalize ‖q (y - z.1)‖ = p at *
        have h7 : m * t ≤ m * ((p + |t|) / 4 + F y / m) := by nlinarith
        have h8 := le_of_mul_le_mul_left h7 hm
        have h9 : F y / m < 0 := div_neg_of_neg_of_pos hy0 hm
        rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h8 <;> linarith
      have : F y / m < 0 := div_neg_of_neg_of_pos hy0 hm
      linarith
    · intro hy0
      by_contra hc
      have := le_ciSup (hb y) ⟨y, hy, not_lt.mp hc⟩
      simp only [q, sub_self, inner_zero_left, zero_smul, norm_zero, sub_zero] at this
      exact absurd hy0 (not_lt.mpr this)

/-- **`C²` domains are bounded Lipschitz domains.** -/
private lemma isBoundedLipschitzDomain_of_C2 (D : C2Domain d) :
    IsBoundedLipschitzDomain D.carrier := by
  refine ⟨D.isOpen, D.isBounded, fun x₀ hx₀ => ?_⟩
  have h0 : D.ρ x₀ = 0 := by
    rw [D.carrier_eq] at hx₀
    exact frontier_lt_subset_eq D.contDiff_ρ.continuous continuous_const hx₀
  set g : E d := (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ D.ρ x₀) with hg
  have hgL (w : E d) : fderiv ℝ D.ρ x₀ w = ⟪w, g⟫ := by
    rw [real_inner_comm, hg, InnerProductSpace.toDual_symm_apply]
  have hm : 0 < ‖g‖ := by
    rw [hg, LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr (D.fderiv_ne_zero x₀ h0)
  have hs := (D.contDiff_ρ.contDiffAt (x := x₀)).hasStrictFDerivAt_fderiv two_ne_zero
  have hε := hs.isLittleO.def (show 0 < ‖g‖ / 4 by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hε
  set ν : E d := -(‖g‖⁻¹ • g) with hν'
  have hν : ‖ν‖ = 1 := by
    rw [hν', norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm.ne']
  have hνi (w : E d) : ‖g‖ * ⟪w, ν⟫ = -⟪w, g⟫ := by
    rw [hν', inner_neg_right, inner_smul_right]
    field_simp
  obtain ⟨K, γ, h1, h2, h3⟩ := lipdom_graph (F := D.ρ) hν hm hr h0.ge fun z hz y hy => by
    have := hball (z, y) (by rw [← ball_prod_same]; exact ⟨hz, hy⟩)
    rw [hgL] at this
    rw [hνi]
    exact (le_of_eq (by ring)).trans ((Real.le_norm_self _).trans this)
  refine ⟨r, hr, ν, hν, K, γ, h1, h2, ?_⟩
  ext y
  rw [D.carrier_eq]
  exact ⟨fun h => ⟨h.2, (h3 y h.2).mp h.1⟩, fun h => ⟨(h3 y h.1).mpr h.2, h.1⟩⟩

/-! #### The embedding `H²(Ω) ⊂ L^∞(Ω)` -/

/-- A mixed derivative is a composition of `∑ mᵢ` partial derivatives. -/
private lemma mixed_list (m : Fin d → ℕ) : ∃ w : List (Fin d), w.length = ∑ i, m i ∧
    ∀ φ : E d → ℝ, mixedDeriv m φ = w.foldr partialDeriv φ := by
  refine ⟨(List.finRange d).flatMap fun i => List.replicate (m i) i, ?_, fun φ => ?_⟩
  · simp [List.length_flatMap, Fin.sum_univ_def]
  · have (i : Fin d) (k : ℕ) (ψ : E d → ℝ) :
        (List.replicate k i).foldr partialDeriv ψ = (partialDeriv i)^[k] ψ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']
    simp only [List.foldr_flatMap, this, mixedDeriv]

/-- Partial derivatives of test functions are test functions. -/
private lemma test_pd {W : Set (E d)} {ψ : E d → ℝ} (h : IsTestFunctionOn W ψ) (i : Fin d) :
    IsTestFunctionOn W (partialDeriv i ψ) :=
  ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const, h.2.1.fderiv_apply (𝕜 := ℝ) _,
    (pd_support i).trans h.2.2⟩

/-- `L²(Ω)` functions are locally integrable on `Ω`. -/
private lemma memLp_locInt {D : C2Domain d} {f : E d → ℝ} (h : MemLp f 2 (om D)) :
    LocallyIntegrableOn f D.carrier :=
  (show IntegrableOn f D.carrier volume from h.integrable (by norm_num)).locallyIntegrableOn

/-- The weak derivatives of order at most two are bounded by the `H²` sum. -/
private lemma weakDerivNorm_le_H2 {D : C2Domain d} {u : E d → ℝ} {Du : Fin d → E d → ℝ}
    {D2u : Fin d → Fin d → E d → ℝ} (h : H1 D u Du) (h' : ∀ i, H1 D (Du i) (D2u i))
    {m : Fin d → ℕ} (hm : ∑ i, m i ≤ 2) :
    weakDerivNorm D.carrier 2 m u ≤ ENNReal.ofReal
      (n2 (om D) u + ∑ i, n2 (om D) (Du i) + ∑ i, ∑ j, n2 (om D) (D2u i j)) := by
  have hs1 (i : Fin d) := Finset.single_le_sum (f := fun i => n2 (om D) (Du i))
    (fun i _ => n2_nonneg _) (Finset.mem_univ i)
  have hs2 (i j : Fin d) : n2 (om D) (D2u i j) ≤ ∑ i, ∑ j, n2 (om D) (D2u i j) :=
    (Finset.single_le_sum (f := fun j => n2 (om D) (D2u i j))
      (fun i _ => n2_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, n2 (om D) (D2u i j))
      (fun i _ => Finset.sum_nonneg fun j _ => n2_nonneg _) (Finset.mem_univ i))
  have p0 := n2_nonneg (μ := om D) u
  have p1 : 0 ≤ ∑ i, n2 (om D) (Du i) := Finset.sum_nonneg fun i _ => n2_nonneg _
  have p2 : 0 ≤ ∑ i, ∑ j, n2 (om D) (D2u i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => n2_nonneg _
  suffices H : ∃ g, MemLp g 2 (om D) ∧ n2 (om D) g ≤ n2 (om D) u + ∑ i, n2 (om D) (Du i) +
      ∑ i, ∑ j, n2 (om D) (D2u i j) ∧ ∀ ψ, IsTestFunctionOn D.carrier ψ →
        ∫ x in D.carrier, u x * mixedDeriv m ψ x =
          (-1) ^ (∑ i, m i) * ∫ x in D.carrier, g x * ψ x by
    obtain ⟨g, hg, hgn, hgw⟩ := H
    refine (iInf₂_le g ⟨hg.aestronglyMeasurable, memLp_locInt h.mem, memLp_locInt hg, hgw⟩).trans ?_
    rw [eLpNorm_eq_n2 hg]
    exact ENNReal.ofReal_le_ofReal hgn
  obtain ⟨w, hw, hφ⟩ := mixed_list m
  rw [← hw] at hm ⊢
  simp only [hφ]
  match w, hm with
  | [], _ => exact ⟨u, h.mem, by linarith, fun ψ _ => by simp⟩
  | [i], _ => exact ⟨Du i, h.memD i, by linarith [hs1 i], fun ψ hψ => by simpa using h.weak i ψ hψ⟩
  | [i, j], _ =>
    refine ⟨D2u i j, (h' i).memD j, by linarith [hs2 i j], fun ψ hψ => ?_⟩
    have e1 := h.weak i _ (test_pd hψ j)
    have e2 := (h' i).weak j ψ hψ
    simp only [List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil]
    rw [e1, e2]
    ring
  | _ :: _ :: _ :: _, hm => simp at hm

/-- **`H²(Ω) ⊂ L^∞(Ω)`** for a `C²` domain in dimension two or three. -/
private lemma sup_le_H2 (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C, 0 ≤ C ∧
    ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ) (D2u : Fin d → Fin d → E d → ℝ),
      H1 D u Du → (∀ i, H1 D (Du i) (D2u i)) →
      ∀ᵐ x ∂om D, |u x| ≤ C * (n2 (om D) u + ∑ i, n2 (om D) (Du i) +
        ∑ i, ∑ j, n2 (om D) (D2u i j)) := by
  have hreg : (d : ℝ≥0∞) / 2 < (2 : ℕ) := by
    rw [ENNReal.div_lt_iff (by simp) (by simp)]
    have : d < 2 * 2 := by omega
    exact_mod_cast this
  obtain ⟨-, C, -, hC, -, hbound⟩ := sobolev_embedding_continuous d (by omega) D.carrier
    (isBoundedLipschitzDomain_of_C2 D) D.isConnected.nonempty 2 (by norm_num) 2 (by norm_num)
    (.inr ⟨by norm_num, hreg⟩)
  set N := (multiIndices d 2).card
  refine ⟨C.toReal * N, by positivity, fun u Du D2u h h' => ?_⟩
  set S := n2 (om D) u + ∑ i, n2 (om D) (Du i) + ∑ i, ∑ j, n2 (om D) (D2u i j)
  have hS : sobolevNorm 2 2 D.carrier u ≤ N * ENNReal.ofReal S := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_).trans (nsmul_eq_mul _ _).le
    exact weakDerivNorm_le_H2 h h' (Finset.mem_filter.mp hm).2
  have hSt : (N : ℝ≥0∞) * ENNReal.ofReal S < ⊤ := by finiteness
  have h1 := (eLpNormEssSup_le_eLpNorm_top.trans (hbound u ⟨h.mem, hS.trans_lt hSt⟩)).trans
    (mul_le_mul_right hS C)
  have h2 : C * (N * ENNReal.ofReal S) = ENNReal.ofReal (C.toReal * N * S) := by
    rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hS0 : 0 ≤ S := by
    have hn := fun f : E d → ℝ => n2_nonneg (μ := om D) f
    exact add_nonneg (add_nonneg (hn _) (Finset.sum_nonneg fun i _ => hn _))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn _)
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := om D)] with x hx
  have := (hx.trans h1).trans h2.le
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this

end LipschitzPart

/-! ### Density of smooth functions

Mollification in inward directions and a partition of unity show that smooth functions with
compact support in `ℝᵈ` are dense in `H¹(Ω)`. -/

section DensityPart

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal ContDiff Convolution Manifold
open ContinuousLinearMap (lsmul)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)
open MathlibExt.Analysis.PDE.WeakMollification
variable {d : ℕ} {D : C2Domain d}

/-- the first order mixed derivative along one coordinate -/
private lemma mixed_single (i : Fin d) (φ : E d → ℝ) :
    mixedDeriv (Pi.single i 1 : Fin d → ℕ) φ = partialDeriv i φ := by
  have key : ∀ l : List (Fin d), l.Nodup →
      multiWord (Pi.single i 1 : Fin d → ℕ) l = if i ∈ l then [i] else [] := by
    intro l hl
    induction l with
    | nil => simp [multiWord]
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      have h := ih hl.2
      simp only [multiWord, List.flatMap_cons, List.mem_cons] at h ⊢
      rw [h]
      by_cases hj : j = i
      · subst hj; simp [hl.1]
      · simp [hj, Ne.symm hj]
  rw [← word_mixed, key _ (List.nodup_finRange d), ite_eq_left (List.mem_finRange i)]
  rfl

/-- multiplication of an `L²(Ω)`-convergent sequence by a continuous function -/
private lemma L2Lim.mul_C {f : ℕ → E d → ℝ} {g c : E d → ℝ} (hc : Continuous c)
    (h : L2Lim (om D) f g) :
    L2Lim (om D) (fun n x => c x * f n x) fun x => c x * g x := by
  obtain ⟨C, -, hC⟩ := cont_bdd D hc
  exact L2Lim.mul_bdd (fun _ => hc.aestronglyMeasurable) (fun _ => hC)
    (.of_forall fun _ => tendsto_const_nhds) h

/-- **Density**: `H¹(Ω)` functions are limits of smooth compactly supported functions. -/
private lemma H1.approx {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) :
    Approx D univ u Du := by
  classical
  obtain ⟨I, r, a, δ, hcov, hI⟩ := finite_cone_cover (isBoundedLipschitzDomain_of_C2 D)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E d) isClosed_closure
    (fun b : I => ball (b : E d) (r b)) (fun _ => isOpen_ball) (by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb⟩)
  have hχs (b) : ContDiff ℝ 1 (χ b) := (χ b).contMDiff.contDiff.of_le (by simp)
  have hχc (b) : HasCompactSupport (χ b) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      ((hχ b).trans ball_subset_closedBall)
  have hχ1 : ∀ x ∈ D.carrier, ∑ b, χ b x = 1 := fun x hx => by
    rw [← finsum_eq_sum_of_fintype]; exact χ.sum_eq_one (subset_closure hx)
  choose ψ p1 p2 p3 p4 p5 using fun b : I => unit_mass_in_ball (a b) (hI b b.2).2.1
  let e (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹
  have he (n) := (scale_sequence.1 n)
  have hK (b n) := inward_kernel_properties (p1 b) (p2 b) (p3 b) (p4 b) (he n).1
  have hm {f : E d → ℝ} (hf : MemLp f 2 (om D)) : MemLp (D.carrier.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict D.isOpen.measurableSet.nullMeasurableSet).mpr hf
  let S (b : I) (f : E d → ℝ) (n : ℕ) : E d → ℝ :=
    D.carrier.indicator f ⋆[lsmul ℝ ℝ] inward_kernel (ψ b) (e n)
  have hS (b n) {f : E d → ℝ} (hf : MemLp f 2 (om D)) : ContDiff ℝ 1 (S b f n) :=
    ((hK b n).2.1.contDiff_convolution_right _ ((hm hf).locallyIntegrable (by norm_num))
      (hK b n).1).of_le (by simp)
  have hSl (b) {f : E d → ℝ} (hf : MemLp f 2 (om D)) : L2Lim (om D) (S b f) f := by
    refine L2Lim.of_eLpNorm (fun n => cont_memLp D (hS b n hf).continuous) hf ?_
    have h1 := (smooth_tendsto (by norm_num) (by norm_num) (hm hf) (p1 b) (p2 b) (p3 b) (p4 b)
      (p5 b)).comp scale_sequence.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _
      Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    simp only [Pi.sub_apply, indicator_of_mem hx]; rfl
  have hSd (b : I) (n) (i : Fin d) {x : E d} (hx : x ∈ D.carrier) (hxb : x ∈ ball (b : E d) (r b)) :
      partialDeriv i (S b u n) x = S b (Du i) n x := by
    have hw : IsWeakDerivOn D.carrier (Pi.single i 1) u (Du i) := by
      refine ⟨memLp_locInt h.mem, memLp_locInt (h.memD i), fun φ hφ => ?_⟩
      rw [mixed_single, Finset.sum_pi_single' i 1, ite_eq_left (Finset.mem_univ i), pow_one,
        neg_one_mul]
      exact h.weak i φ hφ
    rw [← mixed_single]
    exact smooth_weak_mollification D.isOpen (by norm_num) h.mem hw (hK b n).1 (hK b n).2.1 x
      (inward_kernel_supported (he n).1 (fun w hw =>
        (hI b b.2).2.2 x ⟨subset_closure hx, hxb⟩ w hw _
        ⟨(he n).1, (he n).2.trans (by norm_num)⟩) (p5 b))
  refine ⟨fun n x => ∑ b, χ b x * S b u n x, fun n => ⟨ContDiff.sum fun b _ =>
    (hχs b).mul (hS b n h.mem), ?_, subset_univ _⟩, ?_, fun i => ?_⟩
  · have : (fun x => ∑ b, χ b x * S b u n x) = ∑ b, fun x => χ b x * S b u n x := by
      ext x; simp
    change HasCompactSupport fun x => ∑ b, χ b x * S b u n x
    rw [this]
    refine Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
      HasCompactSupport.zero fun b _ => (hχc b).mul_right
  · refine (L2Lim.sum Finset.univ fun b _ => L2Lim.mul_C (hχs b).continuous (hSl b h.mem)).congr
      (fun _ => .rfl) ?_
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [← Finset.sum_mul, hχ1 x hx, one_mul]
  · refine (L2Lim.sum Finset.univ fun b _ => (L2Lim.mul_C (pd_cont (hχs b) i) (hSl b h.mem)).add
      (L2Lim.mul_C (hχs b).continuous (hSl b (h.memD i)))).congr (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      rw [pd_sum _ fun b _ => (hχs b).mul (hS b n h.mem)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pd_mul (hχs b) (hS b n h.mem)]
      by_cases hxb : x ∈ tsupport (χ b)
      · rw [hSd b n i hx (hχ b hxb)]
      · rw [image_eq_zero_of_notMem_tsupport hxb, zero_mul, zero_mul]
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      have h0 : ∑ b, partialDeriv i (χ b) x = 0 := by
        rw [← pd_sum _ fun b _ => hχs b]
        have : (fun y => ∑ b, χ b y) =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [D.isOpen.mem_nhds hx] with y hy using hχ1 y hy
        rw [partialDeriv, this.fderiv_eq]; simp
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0, hχ1 x hx]; ring

end DensityPart

/-! ### Chain and product rules

The chain rule for `C¹` functions with bounded derivative, and the product rule for a bounded
factor. -/

section ChainPart

variable {d : ℕ} {D : C2Domain d}

private lemma contDiff_pi_comp {m : ℕ} {G : (Fin m → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    {η : Fin m → E d → ℝ} (hη : ∀ k, ContDiff ℝ 1 (η k)) : ContDiff ℝ 1 fun x => G fun k => η k x :=
  hG.comp (contDiff_pi.mpr hη)

private lemma pd_comp {m : ℕ} {G : (Fin m → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    {η : Fin m → E d → ℝ} (hη : ∀ k, ContDiff ℝ 1 (η k)) (i : Fin d) (x : E d) :
    partialDeriv i (fun x => G fun k => η k x) x =
      ∑ k, fderiv ℝ G (fun k => η k x) (Pi.single k 1) * partialDeriv i (η k) x := by
  have h1 : HasFDerivAt (fun x => fun k => η k x)
      (ContinuousLinearMap.pi fun k => fderiv ℝ (η k) x) x :=
    hasFDerivAt_pi.mpr fun k => ((hη k).differentiable one_ne_zero x).hasFDerivAt
  have h2 := ((hG.differentiable one_ne_zero (fun k => η k x)).hasFDerivAt.comp x h1).fderiv
  change fderiv ℝ (G ∘ fun x => fun k => η k x) x _ = _
  rw [h2]
  set v : Fin m → ℝ := fun k => partialDeriv i (η k) x with hv
  change fderiv ℝ G (fun k => η k x) v = _
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (Pi.single k (v k) : Fin m → ℝ) = v k • Pi.single k 1 := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, mul_comm]

private lemma fderiv_single_le {m : ℕ} {G : (Fin m → ℝ) → ℝ} {C : ℝ} (hC : ∀ p, ‖fderiv ℝ G p‖ ≤ C)
    (p : Fin m → ℝ) (k : Fin m) : |fderiv ℝ G p (Pi.single k 1)| ≤ C := by
  have := (fderiv ℝ G p).le_opNorm (Pi.single k 1)
  rw [Pi.norm_single, norm_one, mul_one] at this
  exact this.trans (hC p)

/-- chain rule in `H¹(Ω)` for a `C¹` function with bounded derivative -/
private lemma H1.chain {m : ℕ} {G : (Fin m → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) {C : ℝ}
    (hC : ∀ p, ‖fderiv ℝ G p‖ ≤ C) {u : Fin m → E d → ℝ} {Du : Fin m → Fin d → E d → ℝ}
    (h : ∀ k, H1 D (u k) (Du k)) :
    H1 D (fun x => G fun k => u k x)
      (fun i x => ∑ k, fderiv ℝ G (fun k => u k x) (Pi.single k 1) * Du k i x) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  choose η hη h0 h1 using fun k => (h k).approx
  obtain ⟨φ, hφ, hae⟩ := L2Lim.exists_ae_fin h0
  have hcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hsm (n : ℕ) : ContDiff ℝ 1 fun x => G fun k => η k (φ n) x :=
    contDiff_pi_comp hG fun k => (hη k _).smooth
  refine H1.of_lim (u := fun n x => G fun k => η k (φ n) x)
    (Du := fun n i x => ∑ k, fderiv ℝ G (fun k => η k (φ n) x) (Pi.single k 1) *
      partialDeriv i (η k (φ n)) x) (fun n => ?_) ?_ fun i => ?_
  · refine (H1.of_smooth (hsm n)).congr .rfl fun i => .of_forall fun x => ?_
    exact pd_comp hG (fun k => (hη k _).smooth) i x
  · have hum : AEStronglyMeasurable (fun x => fun k => u k x) (om D) :=
      (AEMeasurable.of_eval fun k =>
        (h k).mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hlip : ∀ p q, |G p - G q| ≤ C * ‖p - q‖ := fun p q => by
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := G) (C := C)
        (fun x _ => hG.differentiable one_ne_zero x) (fun x _ => hC x) convex_univ
        (mem_univ q) (mem_univ p)
      simpa using this
    have hsum : MemLp (fun x => |G 0| + ∑ k, C * |u k x|) 2 (om D) :=
      (memLp_const _).add (memLp_finsetSum _ fun k _ => (h k).mem.abs.const_mul C)
    have hle : ∀ p : Fin m → ℝ, ‖p‖ ≤ ∑ k, |p k| := fun p => by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)).mpr fun k => ?_
      exact Finset.single_le_sum (f := fun k => |p k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
    have hGu : MemLp (fun x => G fun k => u k x) 2 (om D) := by
      refine hsum.mono (hG.continuous.comp_aestronglyMeasurable hum) (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      have := hlip (fun k => u k x) 0
      rw [sub_zero] at this
      have h3 := mul_le_mul_of_nonneg_left (hle fun k => u k x) hC0
      rw [Finset.mul_sum] at h3
      have h4 := abs_sub_abs_le_abs_sub (G fun k => u k x) (G 0)
      linarith
    refine ⟨fun n => cont_memLp D (hsm n).continuous, hGu, ?_⟩
    have hs := (tendsto_finsetSum Finset.univ fun k _ =>
      (((h0 k).comp hφ.tendsto_atTop).lim.const_mul C))
    simp only [mul_zero, Finset.sum_const_zero] at hs
    refine squeeze_zero (fun n => n2_nonneg _) (fun n => ?_) hs
    have hm (k : Fin m) : MemLp (fun x => C * |η k (φ n) x - u k x|) 2 (om D) :=
      (((h0 k).mem _).sub (h0 k).mem_lim).abs.const_mul C
    refine (n2_le_of_ae (memLp_finsetSum Finset.univ fun k _ => hm k)
      (.of_forall fun x => ?_)).trans ((n2_sum_le _ fun k _ => hm k).trans
        (Finset.sum_le_sum fun k _ => ?_))
    · refine le_trans ((hlip _ _).trans (mul_le_mul_of_nonneg_left (hle _) hC0)) ?_
      rw [Finset.mul_sum]
      exact le_abs_self _
    · rw [n2_const_mul, abs_of_nonneg hC0]
      refine mul_le_mul_of_nonneg_left (n2_le_of_ae (((h0 k).mem _).sub (h0 k).mem_lim)
        (.of_forall fun x => ?_)) hC0
      simp
  · refine L2Lim.sum _ fun k _ => ?_
    refine L2Lim.mul_bdd (C := C) (fun n => ?_) (fun n => .of_forall fun x =>
      fderiv_single_le hC _ _) ?_ ((h1 k i).comp hφ.tendsto_atTop)
    · exact ((hcont.comp (continuous_pi fun k => (hη k _).smooth.continuous)).clm_apply
        continuous_const).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      exact ((hcont.clm_apply continuous_const).tendsto _).comp (tendsto_pi_nhds.mpr hx)

/-- Product rule: `b` bounded in `H¹`, `e` in `H¹`, with `e ∇b ∈ L²`. -/
private lemma H1.mul_bdd {b e : E d → ℝ} {Db De : Fin d → E d → ℝ} (hb : H1 D b Db) (he : H1 D e De)
    {M : ℝ} (hM : ∀ᵐ x ∂om D, |b x| ≤ M) (hL : ∀ i, MemLp (fun x => Db i x * e x) 2 (om D)) :
    H1 D (fun x => b x * e x) (fun i x => Db i x * e x + b x * De i x) := by
  have hbe : MemLp (fun x => b x * e x) 2 (om D) :=
    memLp_mul_bdd hb.mem.aestronglyMeasurable hM he.mem
  have hbD (i : Fin d) : MemLp (fun x => b x * De i x) 2 (om D) :=
    memLp_mul_bdd hb.mem.aestronglyMeasurable hM (he.memD i)
  refine ⟨hbe, fun i => (hL i).add (hbD i), fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  obtain ⟨η, hη, h0, h1⟩ := he.approx
  obtain ⟨Cψ, hCψ⟩ := hψ'.compact.exists_bound_of_continuous hψ'.smooth.continuous
  obtain ⟨Cp, hCp⟩ := (hψ'.pd_compact i).exists_bound_of_continuous (pd_cont hψ'.smooth i)
  -- test the equation of `b` with `η k * ψ`
  have key (k : ℕ) : (∫ x in D.carrier, b x * (partialDeriv i (η k) x * ψ x)) +
      (∫ x in D.carrier, b x * (η k x * partialDeriv i ψ x)) =
      -∫ x in D.carrier, Db i x * (η k x * ψ x) := by
    have := hb.test (hψ'.mul_left (hη k).smooth) i
    simp only [pd_mul (hη k).smooth hψ'.smooth, mul_add] at this
    rw [← this, integral_add]
    · exact imul hb.mem (cont_memLp D ((pd_cont (hη k).smooth i).mul hψ'.smooth.continuous))
    · exact imul hb.mem (cont_memLp D ((hη k).smooth.continuous.mul (pd_cont hψ'.smooth i)))
  have hψb : MemLp (fun x => b x * ψ x) 2 (om D) :=
    memLp_mul_bdd hb.mem.aestronglyMeasurable hM (hψ'.memLp _)
  have hpb : MemLp (fun x => b x * partialDeriv i ψ x) 2 (om D) :=
    memLp_mul_bdd hb.mem.aestronglyMeasurable hM (hψ'.memLp_pd i _)
  have hDb : MemLp (fun x => ψ x * Db i x) 2 (om D) :=
    memLp_mul_bdd hψ'.smooth.continuous.aestronglyMeasurable (.of_forall fun x => hCψ x) (hb.memD i)
  have l1 := (L2Lim.const hψb).integral_mul (h1 i)
  have l2 := (L2Lim.const hpb).integral_mul h0
  have l3 := (L2Lim.const hDb).integral_mul h0
  have := tendsto_nhds_unique ((l1.add l2).congr fun k => by
    rw [show (∫ x, b x * ψ x * partialDeriv i (η k) x ∂om D) =
      ∫ x in D.carrier, b x * (partialDeriv i (η k) x * ψ x) by congr 1; ext x; ring,
      show (∫ x, b x * partialDeriv i ψ x * η k x ∂om D) =
      ∫ x in D.carrier, b x * (η k x * partialDeriv i ψ x) by congr 1; ext x; ring, key k,
      show (∫ x in D.carrier, Db i x * (η k x * ψ x)) =
      ∫ x, ψ x * Db i x * η k x ∂om D by congr 1; ext x; ring]) l3.neg
  simp only [add_mul]
  rw [integral_add (imul (hL i) (hψ'.memLp _)) (imul (hbD i) (hψ'.memLp _))]
  have e1 : ∫ x, b x * ψ x * De i x ∂om D = ∫ x in D.carrier, b x * De i x * ψ x := by
    congr 1; ext x; ring
  have e2 : ∫ x, b x * partialDeriv i ψ x * e x ∂om D =
      ∫ x in D.carrier, b x * e x * partialDeriv i ψ x := by congr 1; ext x; ring
  have e3 : ∫ x, ψ x * Db i x * e x ∂om D = ∫ x in D.carrier, Db i x * e x * ψ x := by
    congr 1; ext x; ring
  linarith

end ChainPart

/-! ### Boundary layers

The integral over `Ω` of the divergence of `F X` is the limit of integrals over the layers `{-2
/ n < ρ < -1 / n}`. -/

section LayerPart

variable {d : ℕ} {D : C2Domain d}

/-- `θ = 1` on `(-∞,-2]`, `θ = 0` on `[-1,∞)`, decreasing. -/
private noncomputable def θ (s : ℝ) : ℝ := Real.smoothTransition (-1 - s)

private lemma θ_smooth : ContDiff ℝ 1 θ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private lemma θ_one {s : ℝ} (h : s ≤ -2) : θ s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
private lemma θ_zero {s : ℝ} (h : -1 ≤ s) : θ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private lemma θ_nonneg (s : ℝ) : 0 ≤ θ s := Real.smoothTransition.nonneg _
private lemma θ_le_one (s : ℝ) : θ s ≤ 1 := Real.smoothTransition.le_one _

private lemma θ_anti : Antitone θ := fun a b h => Real.smoothTransition.monotone (by linarith)

private lemma θ'_nonpos (s : ℝ) : deriv θ s ≤ 0 := θ_anti.deriv_nonpos

private lemma θ'_eq_zero_of_lt {s : ℝ} (h : s < -2) : deriv θ s = 0 := by
  have : θ =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds h] with r hr
    exact θ_one (le_of_lt hr)
  rw [this.deriv_eq]; simp

private lemma θ'_eq_zero_of_gt {s : ℝ} (h : -1 < s) : deriv θ s = 0 := by
  have : θ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds h] with r hr
    exact θ_zero (le_of_lt hr)
  rw [this.deriv_eq]; simp

private lemma θ'_bound : ∃ C, 0 ≤ C ∧ ∀ s, |deriv θ s| ≤ C := by
  have hc : HasCompactSupport (deriv θ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := -1)) fun s hs => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    exact hs.elim θ'_eq_zero_of_lt θ'_eq_zero_of_gt
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous (θ_smooth.continuous_deriv le_rfl)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private lemma rho_C1 (D : C2Domain d) : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)

/-- interior cutoff `ζ_n(x) = θ (n ρ(x))` -/
private noncomputable def ζ (D : C2Domain d) (n : ℕ) (x : E d) : ℝ := θ (n * D.ρ x)

/-- layer density `L_n = - n θ'(n ρ)` -/
private noncomputable def lay (D : C2Domain d) (n : ℕ) (x : E d) : ℝ := -(n * deriv θ (n * D.ρ x))

private lemma lay_nonneg (n : ℕ) (x : E d) : 0 ≤ lay D n x := by
  have := θ'_nonpos (n * D.ρ x)
  rw [lay, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this

private lemma lay_cont (D : C2Domain d) (n : ℕ) : Continuous (lay D n) :=
  (continuous_const.mul ((θ_smooth.continuous_deriv le_rfl).comp
    (continuous_const.mul (rho_C1 D).continuous))).neg

private lemma ζ_smooth (D : C2Domain d) (n : ℕ) : ContDiff ℝ 1 (ζ D n) :=
  θ_smooth.comp (contDiff_const.mul (rho_C1 D))

private lemma ζ_pd (D : C2Domain d) (n : ℕ) (i : Fin d) (x : E d) :
    partialDeriv i (ζ D n) x = -(lay D n x * partialDeriv i D.ρ x) := by
  have h1 : HasFDerivAt (fun x => (n : ℝ) * D.ρ x) ((n : ℝ) • fderiv ℝ D.ρ x) x :=
    ((rho_C1 D).differentiable one_ne_zero x).hasFDerivAt.const_mul _
  have h2 := ((θ_smooth.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x h1).fderiv
  change fderiv ℝ (θ ∘ fun x => (n : ℝ) * D.ρ x) x _ = _
  rw [h2]
  simp [lay, partialDeriv]; ring

/-- `ζ_n` is supported in the domain. -/
private lemma ζ_c1c (D : C2Domain d) (n : ℕ) {η : E d → ℝ} (h : ContDiff ℝ 1 η) :
    C1c D.carrier (fun x => ζ D (n + 1) x * η x * D.carrier.indicator (fun _ => 1) x) := by
  have hK : IsCompact {x | x ∈ closure D.carrier ∧ (n + 1 : ℝ) * D.ρ x ≤ -1} :=
    D.isBounded.isCompact_closure.inter_right
      (isClosed_le (continuous_const.mul (rho_C1 D).continuous) continuous_const)
  have hKs : {x | x ∈ closure D.carrier ∧ (n + 1 : ℝ) * D.ρ x ≤ -1} ⊆ D.carrier := by
    rintro x ⟨-, hx⟩
    rw [D.carrier_eq]
    change D.ρ x < 0
    by_contra! h
    have : 0 ≤ (n + 1 : ℝ) * D.ρ x := by positivity
    linarith
  have hsub : Function.support (fun x => ζ D (n + 1) x * η x * D.carrier.indicator (fun _ => 1) x) ⊆
      {x | x ∈ closure D.carrier ∧ (n + 1 : ℝ) * D.ρ x ≤ -1} := by
    intro x hx
    rw [Function.mem_support] at hx
    have h1 : x ∈ D.carrier := by
      by_contra h
      exact hx (by simp [h])
    refine ⟨subset_closure h1, ?_⟩
    by_contra! h2
    apply hx
    rw [ζ, θ_zero (by push_cast; exact h2.le)]; simp
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hK hsub,
    (closure_minimal hsub hK.isClosed).trans hKs⟩
  -- smoothness: near a point of the domain the indicator is `1`; elsewhere the function vanishes
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ D.carrier
  · have : (fun x => ζ D (n + 1) x * η x * D.carrier.indicator (fun _ => 1) x) =ᶠ[𝓝 x]
        fun x => ζ D (n + 1) x * η x := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      simp [hy]
    exact (((ζ_smooth D (n + 1)).mul h).contDiffAt).congr_of_eventuallyEq this
  · have hx' : x ∈ {x | x ∈ closure D.carrier ∧ (n + 1 : ℝ) * D.ρ x ≤ -1}ᶜ := fun h => hx (hKs h)
    have : (fun x => ζ D (n + 1) x * η x * D.carrier.indicator (fun _ => 1) x) =ᶠ[𝓝 x]
        fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx'] with y hy
      by_contra h
      exact hy (hsub h)
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- divergence of `F X` -/
private noncomputable def divF (X : Fin d → E d → ℝ) (F : E d → ℝ) (x : E d) : ℝ :=
  ∑ i, (partialDeriv i F x * X i x + F x * partialDeriv i (X i) x)

/-- `X · ∇ρ` -/
private noncomputable def dotρ (D : C2Domain d) (X : Fin d → E d → ℝ) (x : E d) : ℝ :=
  ∑ i, X i x * partialDeriv i D.ρ x

private lemma divF_cont {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i)) {F : E d → ℝ}
    (hF : ContDiff ℝ 1 F) : Continuous (divF X F) :=
  continuous_finsetSum _ fun i _ => ((pd_cont hF i).mul (hX i).continuous).add
    (hF.continuous.mul (pd_cont (hX i) i))

private lemma dotρ_cont (D : C2Domain d) {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i)) :
    Continuous (dotρ D X) :=
  continuous_finsetSum _ fun i _ => (hX i).continuous.mul (pd_cont (rho_C1 D) i)

/-- **Divergence as a boundary-layer limit.** -/
private lemma layer_limit {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i)) {F : E d → ℝ}
    (hF : ContDiff ℝ 1 F) :
    Tendsto (fun n : ℕ => ∫ x in D.carrier, lay D (n + 1) x * dotρ D X x * F x) atTop
      (𝓝 (∫ x in D.carrier, divF X F x)) := by
  have hd := divF_cont hX hF
  -- the identity for every `n`
  have key (n : ℕ) : ∫ x in D.carrier, lay D (n + 1) x * dotρ D X x * F x =
      ∫ x in D.carrier, ζ D (n + 1) x * divF X F x := by
    have hz (i : Fin d) := integral_pd_zero_dom (ζ_c1c D n (hF.mul (hX i))) i
    have hz' (i : Fin d) : ∫ x in D.carrier, (partialDeriv i (ζ D (n + 1)) x * (F x * X i x) +
        ζ D (n + 1) x * (partialDeriv i F x * X i x + F x * partialDeriv i (X i) x)) = 0 := by
      rw [← hz i]
      refine setIntegral_congr_fun D.isOpen.measurableSet fun x hx => ?_
      have : (fun x => ζ D (n + 1) x * (F x * X i x) * D.carrier.indicator (fun _ => 1) x) =ᶠ[𝓝 x]
          fun x => ζ D (n + 1) x * (F x * X i x) := by
        filter_upwards [D.isOpen.mem_nhds hx] with y hy
        simp [hy]
      rw [show partialDeriv i (fun x => ζ D (n + 1) x * (F x * X i x) *
        D.carrier.indicator (fun _ => 1) x) x = partialDeriv i
        (fun x => ζ D (n + 1) x * (F x * X i x)) x from by rw [partialDeriv, this.fderiv_eq]; rfl]
      rw [pd_mul (ζ_smooth D _) (hF.mul (hX i)), pd_mul hF (hX i)]
    have hs := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => hz' i
    rw [← integral_finsetSum] at hs
    · have : ∫ x in D.carrier, (ζ D (n + 1) x * divF X F x - lay D (n + 1) x * dotρ D X x * F x) =
          0 := by
        rw [← hs]
        congr 1; ext x
        rw [divF, dotρ, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ζ_pd]; ring
      rw [integral_sub] at this
      · linarith
      · exact (cont_memLp D ((ζ_smooth D _).continuous.mul hd)).integrable (by norm_num)
      · exact (cont_memLp D (((lay_cont D _).mul (dotρ_cont D hX)).mul hF.continuous)).integrable
          (by norm_num)
    · intro i _
      exact (cont_memLp D (((pd_cont (ζ_smooth D _) i).mul
        (hF.continuous.mul (hX i).continuous)).add ((ζ_smooth D _).continuous.mul
          (((pd_cont hF i).mul (hX i).continuous).add
          (hF.continuous.mul (pd_cont (hX i) i)))))).integrable (by norm_num)
  simp_rw [key]
  refine tendsto_integral_of_dominated_convergence (fun x => |divF X F x|)
    (fun n => ((ζ_smooth D _).continuous.mul hd).aestronglyMeasurable)
    ((cont_memLp D hd.abs).integrable (by norm_num)) (fun n => .of_forall fun x => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [ζ, abs_of_nonneg (θ_nonneg _)]
    exact θ_le_one _
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have hρ : D.ρ x < 0 := by rw [D.carrier_eq] at hx; exact hx
    have h1 : ∀ᶠ n : ℕ in atTop, ζ D (n + 1) x = 1 := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / -D.ρ x))]
        with n hn
      apply θ_one
      rw [div_le_iff₀ (by linarith)] at hn
      push_cast
      nlinarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with n hn
    rw [hn, one_mul]

/-- fields with `X·∇ρ = b ρ` on the domain have no boundary contribution -/
private lemma integral_div_tangent {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i))
    {b : E d → ℝ}
    (hb : Continuous b) (hXb : ∀ x ∈ D.carrier, dotρ D X x = b x * D.ρ x) {F : E d → ℝ}
    (hF : ContDiff ℝ 1 F) : ∫ x in D.carrier, divF X F x = 0 := by
  refine tendsto_nhds_unique (layer_limit hX hF) ?_
  obtain ⟨C, hC0, hC⟩ := θ'_bound
  rw [show (0 : ℝ) = ∫ x in D.carrier, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun x => 2 * C * |b x * F x|)
    (fun n => (((lay_cont D _).mul (dotρ_cont D hX)).mul hF.continuous).aestronglyMeasurable)
    ((cont_memLp D ((hb.mul hF.continuous).abs.const_mul _)).integrable (by norm_num))
    (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have hρ : D.ρ x < 0 := by rw [D.carrier_eq] at hx; exact hx
    rw [hXb x hx, Real.norm_eq_abs]
    have : lay D (n + 1) x * (b x * D.ρ x) * F x =
        -(deriv θ (↑(n + 1) * D.ρ x) * (↑(n + 1) * D.ρ x)) * (b x * F x) := by rw [lay]; ring
    rw [this, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_neg, abs_mul]
    set s := (↑(n + 1) : ℝ) * D.ρ x
    have hs0 : s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hρ.le
    by_cases hs : s < -2
    · rw [θ'_eq_zero_of_lt hs, abs_zero, zero_mul]; positivity
    · rw [mul_comm]
      refine mul_le_mul ?_ (hC s) (abs_nonneg _) (by norm_num)
      rw [abs_le]; constructor <;> linarith [not_lt.mp hs]
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have hρ : D.ρ x < 0 := by rw [D.carrier_eq] at hx; exact hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / -D.ρ x))]
      with n hn
    rw [div_lt_iff₀ (by linarith)] at hn
    rw [lay, θ'_eq_zero_of_lt (by push_cast; nlinarith)]; simp

/-- positivity of the boundary functional -/
private lemma integral_div_nonneg {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i))
    (hXn : ∀ x ∈ D.carrier, 0 ≤ dotρ D X x) {F : E d → ℝ}
    (hF : ContDiff ℝ 1 F) (hF0 : ∀ x ∈ D.carrier, 0 ≤ F x) : 0 ≤ ∫ x in D.carrier, divF X F x := by
  refine ge_of_tendsto' (layer_limit hX hF) fun n => ?_
  exact setIntegral_nonneg D.isOpen.measurableSet fun x hx =>
    mul_nonneg (mul_nonneg (lay_nonneg _ _) (hXn x hx)) (hF0 x hx)

end LayerPart

/-! ### Flows of tangential fields

The flow of a `C¹` field `X` with compact support and `X · ∇ρ = b ρ` maps `Ω` onto itself.
Bounded difference quotients along it give a weak derivative in the direction `X`. -/

section FlowPart

variable {d : ℕ} {D : C2Domain d}

/-- The flow `Θ` of a field `X` tangent to `∂Ω`, with the constant `K` for `|h| ≤ 1`. -/
private structure TFlow (D : C2Domain d) (X : Fin d → E d → ℝ) (Θ : ℝ → E d → E d) (K : ℝ) :
    Prop where
  K_nonneg : 0 ≤ K
  smooth : ∀ h, ContDiff ℝ 1 (Θ h)
  zero : ∀ x, Θ 0 x = x
  inv : ∀ h x, Θ (-h) (Θ h x) = x
  maps : ∀ h x, Θ h x ∈ D.carrier ↔ x ∈ D.carrier
  cont : Continuous fun p : ℝ × E d => Θ p.1 p.2
  curve : ∀ x h k, HasDerivAt (fun s => Θ s x k) (X k (Θ h x)) h
  jac : ∀ h, |h| ≤ 1 → ∀ x i k,
    |partialDeriv i (fun y => Θ h y k) x - if k = i then 1 else 0| ≤ K * |h|
  det : ∀ h, |h| ≤ 1 → ∀ x, |(fderiv ℝ (Θ h) x).det - 1| ≤ K * |h|

/-- A linear map on `E d` applied to a vector, in coordinates. -/
private lemma tf_apply_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E d →L[ℝ] F)
    (v : E d) : L v = ∑ k, v k • L (EuclideanSpace.single k 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp

/-- `|v k| ≤ ‖v‖`. -/
private lemma tf_abs_coord_le (v : E d) (k : Fin d) : |v k| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v k

/-- Partial derivatives of the components of a differentiable map. -/
private lemma tf_pd_comp {f : E d → E d} {x : E d} (hf : DifferentiableAt ℝ f x) (i k : Fin d) :
    partialDeriv i (fun y => f y k) x = fderiv ℝ f x (EuclideanSpace.single i 1) k := by
  have := ((PiLp.proj 2 (fun _ : Fin d => ℝ) k : E d →L[ℝ] ℝ).hasFDerivAt.comp x
    hf.hasFDerivAt).fderiv
  change fderiv ℝ (⇑(PiLp.proj 2 (fun _ : Fin d => ℝ) k : E d →L[ℝ] ℝ) ∘ f) x _ = _
  rw [this]; rfl

/-- Linear Grönwall bound for forward and backward times. -/
private lemma tf_gronwall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w w' : ℝ → F}
    {M : ℝ}
    (hw : ∀ s, HasDerivAt w (w' s) s) (hb : ∀ s, ‖w' s‖ ≤ M * ‖w s‖) (s : ℝ) :
    ‖w s‖ ≤ ‖w 0‖ * Real.exp (M * |s|) := by
  have key : ∀ {v v' : ℝ → F}, (∀ s, HasDerivAt v (v' s) s) → (∀ s, ‖v' s‖ ≤ M * ‖v s‖) →
      ∀ s, 0 ≤ s → ‖v s‖ ≤ ‖v 0‖ * Real.exp (M * s) := by
    intro v v' hv hb s hs
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := v) (f' := v') (a := 0) (b := s)
      (K := M) (ε := 0) (fun r _ => (hv r).continuousAt.continuousWithinAt)
      (fun r _ => (hv r).hasDerivWithinAt) le_rfl (fun r _ => by simpa using hb r) s ⟨hs, le_rfl⟩
    simpa [gronwallBound_ε0] using this
  rcases le_total 0 s with hs | hs
  · simpa [abs_of_nonneg hs] using key hw hb s hs
  · have hd (r : ℝ) : HasDerivAt (fun r => w (-r)) (-w' (-r)) r := by
      simpa [Function.comp_def] using (hw (-r)).scomp r (hasDerivAt_neg r)
    simpa [abs_of_nonpos hs] using key hd (fun r => by simpa using hb (-r)) (-s) (by linarith)

/-- The determinant is locally Lipschitz on the space of operators. -/
private lemma tf_det_lip (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ A : E d →L[ℝ] E d, ‖A - 1‖ ≤ R →
    |A.det - 1| ≤ L * ‖A - 1‖ := by
  classical
  have hdet : ContDiff ℝ 1 fun A : E d →L[ℝ] E d => A.det := by
    have h1 (A : E d →L[ℝ] E d) : A.det = ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (EuclideanSpace.single i 1) (σ i) := by
      rw [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Matrix.det_apply']
      simp [LinearMap.toMatrix_apply]
    simp_rw [h1]
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
    exact contDiff_euclidean.mp (contDiff_id.clm_apply contDiff_const) _
  have hloc : LocallyLipschitzOn (Metric.closedBall (1 : E d →L[ℝ] E d) |R|)
      fun A : E d →L[ℝ] E d => A.det := hdet.locallyLipschitz.locallyLipschitzOn
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  refine ⟨L, L.2, fun A hA => ?_⟩
  have := hL.dist_le_mul A (by simpa [dist_eq_norm] using hA.trans (le_abs_self R)) 1
    (by simp)
  simpa [Real.dist_eq, dist_eq_norm, ContinuousLinearMap.det] using this

/-- **Flow of a tangent field.** -/
private lemma exists_flow {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i))
    (hXc : ∀ i, HasCompactSupport (X i)) {b : E d → ℝ} (hb : Continuous b)
    (hXb : ∀ x, dotρ D X x = b x * D.ρ x) : ∃ Θ K, TFlow D X Θ K := by
  classical
  let V : E d → E d := fun x => WithLp.toLp 2 fun i => X i x
  have hV : ContDiff ℝ 1 V := contDiff_euclidean.mpr hX
  have hVc : HasCompactSupport V := by
    refine HasCompactSupport.intro (isCompact_iUnion fun i => (hXc i).isCompact) fun x hx => ?_
    ext i
    exact image_eq_zero_of_notMem_tsupport (f := X i) fun h => hx (mem_iUnion.mpr ⟨i, h⟩)
  obtain ⟨B, hB⟩ := hVc.exists_bound_of_continuous hV.continuous
  obtain ⟨M, hM⟩ := (hVc.fderiv ℝ).exists_bound_of_continuous (hV.continuous_fderiv one_ne_zero)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨φ, h0, hd, hadd⟩ := ODE.exists_global_flow_of_bounded hV.locallyLipschitz hB
  let θ : ℝ × E d → E d := fun p => φ p.1 p.2
  have hm : MapsTo θ (univ ×ˢ univ) univ := mapsTo_univ _ _
  have hi : ∀ x ∈ (univ : Set (E d)), θ (0, x) = x := fun x _ => h0 x
  have hs : ∀ x ∈ (univ : Set (E d)), IsIntegralCurveOn (fun s => θ (s, x))
      (fun _ => V) univ := fun x _ s _ => (hd x s).hasDerivWithinAt
  have hθ : ContDiff ℝ 1 θ := by
    have := ODE.contDiffOn_one_solutions isOpen_univ isOpen_univ isOpen_univ ordConnected_univ
      hV.contDiffOn hm hi hs (mem_univ 0)
    rwa [univ_prod_univ, contDiffOn_univ] at this
  have hsm (h : ℝ) : ContDiff ℝ 1 (φ h) := hθ.comp (contDiff_prodMk_right h)
  have hvar (x v : E d) (t : ℝ) : HasDerivAt (fun s => fderiv ℝ (φ s) x v)
      (fderiv ℝ V (φ t x) (fderiv ℝ (φ t) x v)) t :=
    ODE.hasDerivAt_fderiv_solutions_apply isOpen_univ isOpen_univ isOpen_univ ordConnected_univ
      hV.contDiffOn hm hi hs (mem_univ 0) (mem_univ t) (mem_univ x) v
  have hid (x : E d) : fderiv ℝ (φ 0) x = 1 := by
    rw [show φ 0 = id from funext h0, fderiv_id]; rfl
  set K₁ := M * Real.exp M with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hW (h : ℝ) (hh : |h| ≤ 1) (x : E d) : ‖fderiv ℝ (φ h) x - 1‖ ≤ K₁ * |h| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hg (s : ℝ) := tf_gronwall (hvar x v) (M := M) (fun s =>
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM _)) s
    have hmem : ∀ s ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ V (φ s x) (fderiv ℝ (φ s) x v)‖ ≤ K₁ * ‖v‖ := by
      intro s hs
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 : ‖fderiv ℝ (φ s) x v‖ ≤ ‖v‖ * Real.exp M := by
        refine (hg s).trans ?_
        rw [hid]
        simp only [one_apply_eq_self]
        gcongr
        exact mul_le_of_le_one_right hM0 (abs_le.mpr hs)
      calc _ ≤ M * (‖v‖ * Real.exp M) := by gcongr; exact hM _
        _ = _ := by rw [hK₁]; ring
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hvar x v s).hasDerivWithinAt) hmem (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by simp)
      (abs_le.mp hh)
    rw [hid] at this
    simpa [mul_right_comm] using this
  obtain ⟨L, hL0, hL⟩ := tf_det_lip (d := d) K₁
  refine ⟨φ, max K₁ (L * K₁), le_max_of_le_left hK₁0, hsm, h0, fun h x => ?_, fun h x => ?_,
    hθ.continuous, fun x h k => ?_, fun h hh x i k => ?_, fun h hh x => ?_⟩
  · rw [← hadd, neg_add_cancel, h0]
  · -- `r = ρ ∘ φ(·, x)` solves `r' = b r`
    have hc : Continuous fun s => b (φ s x) :=
      hb.comp (hθ.continuous.comp (continuous_id.prodMk continuous_const))
    let β : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, b (φ t x)
    have hβ (s : ℝ) : HasDerivAt β (b (φ s x)) s :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hr (s : ℝ) : HasDerivAt (fun s => D.ρ (φ s x)) (b (φ s x) * D.ρ (φ s x)) s := by
      have := ((rho_C1 D).differentiable one_ne_zero (φ s x)).hasFDerivAt.comp_hasDerivAt s
        (hd x s)
      rw [← hXb, dotρ]
      rwa [tf_apply_sum] at this
    have hz (s : ℝ) : HasDerivAt (fun s => D.ρ (φ s x) * Real.exp (-β s)) 0 s :=
      ((hr s).mul (hβ s).neg.exp).congr_deriv (by ring)
    have hcst := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) h 0
    have hβ0 : β 0 = 0 := intervalIntegral.integral_same
    simp only [h0, hβ0, neg_zero, Real.exp_zero, mul_one] at hcst
    rw [D.carrier_eq, mem_ofPred_eq, mem_ofPred_eq, ← hcst]
    simp [mul_neg_iff, Real.exp_pos, (Real.exp_pos _).not_gt]
  · have := (PiLp.proj 2 (fun _ : Fin d => ℝ) k : E d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt h
      (hd x h)
    exact this
  · rw [tf_pd_comp ((hsm h).differentiable one_ne_zero x)]
    have h1 := tf_abs_coord_le ((fderiv ℝ (φ h) x - 1) (EuclideanSpace.single i 1)) k
    have h2 := (fderiv ℝ (φ h) x - 1).le_opNorm (EuclideanSpace.single i 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h2
    have h3 := h1.trans (h2.trans (hW h hh x))
    simp only [sub_apply, one_apply_eq_self, PiLp.sub_apply, PiLp.single_apply] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h))
  · have h1 := hW h hh x
    refine (hL _ (h1.trans (mul_le_of_le_one_right hK₁0 hh))).trans ?_
    calc _ ≤ L * (K₁ * |h|) := by gcongr
      _ = L * K₁ * |h| := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

variable {X : Fin d → E d → ℝ} {Θ : ℝ → E d → E d} {K : ℝ}

/-- `Θ h` inverts `Θ (-h)`. -/
private lemma TFlow.inv' (hT : TFlow D X Θ K) (h : ℝ) (x : E d) : Θ h (Θ (-h) x) = x := by
  simpa using hT.inv (-h) x

/-- The Fréchet derivative of the time maps. -/
private lemma TFlow.hasFDerivAt (hT : TFlow D X Θ K) (h : ℝ) (x : E d) :
    HasFDerivAt (Θ h) (fderiv ℝ (Θ h) x) x :=
  ((hT.smooth h).differentiable one_ne_zero x).hasFDerivAt

/-- The Jacobian determinant is continuous in space. -/
private lemma TFlow.det_cont (hT : TFlow D X Θ K) (h : ℝ) :
    Continuous fun x => (fderiv ℝ (Θ h) x).det :=
  ContinuousLinearMap.continuous_det.comp ((hT.smooth h).continuous_fderiv one_ne_zero)

/-- The time maps preserve the domain. -/
private lemma TFlow.image_eq (hT : TFlow D X Θ K) (h : ℝ) : Θ h '' D.carrier = D.carrier := by
  ext y
  refine ⟨?_, fun hy => ⟨Θ (-h) y, (hT.maps _ _).mpr hy, hT.inv' h y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact (hT.maps _ _).mpr hx

/-- The time maps push Lebesgue measure on `Ω` to at most a multiple of itself. -/
private lemma TFlow.map_le (hT : TFlow D X Θ K) (h : ℝ) {C : ℝ≥0}
    (hC : ∀ x ∈ D.carrier, |(fderiv ℝ (Θ (-h)) x).det| ≤ C) :
    (om D).map (Θ h) ≤ (C : ℝ≥0∞) • om D := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply (hT.smooth h).continuous.measurable hs, smul_apply,
    Measure.restrict_apply ((hT.smooth h).continuous.measurable hs), Measure.restrict_apply hs]
  have hm : MeasurableSet (s ∩ D.carrier) := hs.inter D.isOpen.measurableSet
  have he : Θ h ⁻¹' s ∩ D.carrier = Θ (-h) '' (s ∩ D.carrier) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Θ h x, ⟨h1, (hT.maps _ _).mpr h2⟩, hT.inv h x⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨by rwa [mem_preimage, hT.inv'], (hT.maps _ _).mpr h2⟩
  rw [he, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hm
    (fun x _ => (hT.hasFDerivAt (-h) x).hasFDerivWithinAt)
    (Function.LeftInverse.injective (hT.inv' h)).injOn, smul_eq_mul, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx => ?_
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using hC x hx.2)

/-- Composition with a time map on `L²(Ω)`. -/
private lemma TFlow.comp_aux (hT : TFlow D X Θ K) (h : ℝ) {C : ℝ≥0}
    (hC : ∀ x ∈ D.carrier, |(fderiv ℝ (Θ (-h)) x).det| ≤ C) {f : E d → ℝ}
    (hf : MemLp f 2 (om D)) :
    eLpNorm (fun x => f (Θ h x)) 2 (om D) ≤ (C : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 (om D) := by
  have hle := hT.map_le h hC
  have h1 : AEStronglyMeasurable f ((om D).map (Θ h)) :=
    (hf.aestronglyMeasurable.smul_measure (C : ℝ≥0∞)).mono_measure hle
  have h2 := eLpNorm_map_measure (p := 2) h1 (hT.smooth h).continuous.measurable.aemeasurable
  change eLpNorm (f ∘ Θ h) 2 (om D) ≤ _
  rw [← h2]
  refine (eLpNorm_mono_measure f hle).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) f _ hf.aestronglyMeasurable]
  simp

/-- Composition with a time map preserves `L²(Ω)`. -/
private lemma TFlow.memLp_comp (hT : TFlow D X Θ K) (h : ℝ) {f : E d → ℝ} (hf : MemLp f 2 (om D)) :
    MemLp (fun x => f (Θ h x)) 2 (om D) := by
  obtain ⟨C, hC⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (hT.det_cont (-h)).continuousOn
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (hT.comp_aux h (C := C.toNNReal) (fun x hx => (hC x (subset_closure hx)).trans
      (Real.le_coe_toNNReal C)) hf).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp))
    hf.eLpNorm_lt_top

/-- Change of variables along the flow. -/
private lemma TFlow.cov (hT : TFlow D X Θ K) (h : ℝ) (f : E d → ℝ) :
    ∫ x in D.carrier, f x = ∫ x in D.carrier, f (Θ h x) * |(fderiv ℝ (Θ h) x).det| := by
  have := integral_image_eq_integral_abs_det_fderiv_smul volume D.isOpen.measurableSet
    (fun x _ => (hT.hasFDerivAt h x).hasFDerivWithinAt)
    (Function.LeftInverse.injective (hT.inv h)).injOn f
  rw [hT.image_eq] at this
  rw [this]
  simp only [smul_eq_mul, mul_comm]

/-- Composition with a time map is bounded on `L²(Ω)`, uniformly for small times. -/
private lemma TFlow.n2_comp_le (hT : TFlow D X Θ K) {h : ℝ} (hh : |h| ≤ 1) (hK : K * |h| ≤ 1 / 2)
    {f : E d → ℝ} (hf : MemLp f 2 (om D)) :
    n2 (om D) (fun x => f (Θ h x)) ≤ 2 * n2 (om D) f := by
  have hC : ∀ x ∈ D.carrier, |(fderiv ℝ (Θ (-h)) x).det| ≤ (4 : ℝ≥0) := fun x _ => by
    have h1 := (hT.det (-h) (by rwa [abs_neg]) x).trans (le_of_eq (by rw [abs_neg]))
    rw [abs_le] at h1 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2]
  have := ENNReal.toReal_mono (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (by simp)) hf.eLpNorm_lt_top).ne (hT.comp_aux h hC hf)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at this
  refine this.trans (le_of_eq ?_)
  rw [n2, show ((4 : ℝ≥0) : ℝ≥0∞).toReal = 2 ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `L²(Ω)` limits are preserved by composition with a time map. -/
private lemma TFlow.l2Lim_comp (hT : TFlow D X Θ K) {h : ℝ} (hh : |h| ≤ 1) (hK : K * |h| ≤ 1 / 2)
    {f : ℕ → E d → ℝ} {g : E d → ℝ} (H : L2Lim (om D) f g) :
    L2Lim (om D) (fun k x => f k (Θ h x)) (fun x => g (Θ h x)) := by
  refine ⟨fun k => hT.memLp_comp h (H.mem k), hT.memLp_comp h H.mem_lim, ?_⟩
  have := H.lim.const_mul 2
  rw [mul_zero] at this
  exact squeeze_zero (fun k => n2_nonneg _)
    (fun k => hT.n2_comp_le hh hK ((H.mem k).sub H.mem_lim)) this

/-- Chain rule for the composition with a time map. -/
private lemma TFlow.pd_comp (hT : TFlow D X Θ K) (h : ℝ) {η : E d → ℝ} (hη : ContDiff ℝ 1 η)
    (i : Fin d) (x : E d) :
    partialDeriv i (fun x => η (Θ h x)) x =
      ∑ k, partialDeriv k η (Θ h x) * partialDeriv i (fun y => Θ h y k) x := by
  have h1 := ((hη.differentiable one_ne_zero (Θ h x)).hasFDerivAt.comp x
    (hT.hasFDerivAt h x)).fderiv
  change fderiv ℝ (η ∘ Θ h) x _ = _
  rw [h1, ContinuousLinearMap.comp_apply, tf_apply_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tf_pd_comp ((hT.smooth h).differentiable one_ne_zero x), smul_eq_mul, mul_comm]
  rfl

/-- Composition with a time map preserves `C¹_c(ℝᵈ)` and `C¹_c(Ω)`. -/
private lemma TFlow.c1c (hT : TFlow D X Θ K) (h : ℝ) {W : Set (E d)} (hW : W = univ ∨ W = D.carrier)
    {η : E d → ℝ} (hη : C1c W η) : C1c W (fun x => η (Θ h x)) := by
  have hs : tsupport (fun x => η (Θ h x)) ⊆ Θ h ⁻¹' tsupport η :=
    closure_minimal (fun x hx => subset_tsupport η hx)
      ((isClosed_tsupport η).preimage (hT.smooth h).continuous)
  have hc : IsCompact (Θ h ⁻¹' tsupport η) := by
    have : Θ h ⁻¹' tsupport η = Θ (-h) '' tsupport η := by
      ext x
      constructor
      · exact fun hx => ⟨Θ h x, hx, hT.inv h x⟩
      · rintro ⟨y, hy, rfl⟩
        rwa [mem_preimage, hT.inv']
    rw [this]
    exact hη.compact.isCompact.image (hT.smooth (-h)).continuous
  refine ⟨hη.smooth.comp (hT.smooth h), hc.of_isClosed_subset (isClosed_tsupport _) hs,
    fun x hx => ?_⟩
  rcases hW with rfl | rfl
  · trivial
  · exact (hT.maps h x).mp (hη.supp (hs hx))

/-- Transport of `H¹(Ω)`-limits along the flow. -/
private lemma TFlow.approx_comp (hT : TFlow D X Θ K) {W : Set (E d)} (hW : W = univ ∨ W = D.carrier)
    {v : E d → ℝ} {Dv : Fin d → E d → ℝ} (hv : Approx D W v Dv) {h : ℝ} (hh : |h| ≤ 1)
    (hK : K * |h| ≤ 1 / 2) :
    Approx D W (fun x => v (Θ h x))
      (fun i x => ∑ k, Dv k (Θ h x) * partialDeriv i (fun y => Θ h y k) x) := by
  obtain ⟨η, hη, h0, h1⟩ := hv
  refine ⟨fun k x => η k (Θ h x), fun k => hT.c1c h hW (hη k), hT.l2Lim_comp hh hK h0,
    fun i => ?_⟩
  have hs : L2Lim (om D) (fun n x => ∑ k, partialDeriv k (η n) (Θ h x) *
      partialDeriv i (fun y => Θ h y k) x)
      (fun x => ∑ k, Dv k (Θ h x) * partialDeriv i (fun y => Θ h y k) x) := by
    refine L2Lim.sum _ fun k _ => ?_
    have hc : Continuous (partialDeriv i fun y => Θ h y k) :=
      pd_cont (contDiff_euclidean.mp (hT.smooth h) k) i
    obtain ⟨C, _, hC⟩ := cont_bdd D hc
    have := L2Lim.mul_bdd (a := fun _ => partialDeriv i fun y => Θ h y k)
      (fun _ => hc.aestronglyMeasurable) (fun _ => hC) (.of_forall fun x => tendsto_const_nhds)
      (hT.l2Lim_comp hh hK (h1 k))
    simpa only [mul_comm] using this
  exact hs.congr (fun n => .of_forall fun x => (hT.pd_comp h (hη n).smooth i x).symm) .rfl

/-- Derivative of a `C¹` function along the flow. -/
private lemma TFlow.hasDerivAt_comp (hT : TFlow D X Θ K) {η : E d → ℝ} (hη : ContDiff ℝ 1 η)
    (x : E d)
    (s : ℝ) : HasDerivAt (fun s => η (Θ s x))
      (∑ k, X k (Θ s x) * partialDeriv k η (Θ s x)) s := by
  have h1 : HasDerivAt (fun s => Θ s x) (WithLp.toLp 2 fun k => X k (Θ s x)) s := by
    rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    exact fun k => (hT.curve x s k).hasFDerivAt.hasFDerivWithinAt.congr_fderiv (by ext; simp)
  have := (hη.differentiable one_ne_zero (Θ s x)).hasFDerivAt.comp_hasDerivAt s h1
  rw [tf_apply_sum] at this
  exact this

/-- The derivative along the field of a `C¹_c` function is continuous and bounded. -/
private lemma tf_dir_bdd (hX : ∀ i, Continuous (X i)) {W : Set (E d)} {η : E d → ℝ} (hη : C1c W η) :
    Continuous (fun x => ∑ k, X k x * partialDeriv k η x) ∧
      ∃ B, 0 ≤ B ∧ ∀ x, |∑ k, X k x * partialDeriv k η x| ≤ B := by
  have hc : Continuous fun x => ∑ k, X k x * partialDeriv k η x :=
    continuous_finsetSum _ fun k _ => (hX k).mul (pd_cont hη.smooth k)
  have hs : HasCompactSupport fun x => ∑ k, X k x * partialDeriv k η x := by
    refine HasCompactSupport.intro hη.compact.isCompact fun x hx => ?_
    exact Finset.sum_eq_zero fun k _ => by rw [pd_eq_zero k hx, mul_zero]
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
  exact ⟨hc, B, (norm_nonneg _).trans (hB 0), hB⟩

/-- Difference along the flow of a `C¹_c` function. -/
private lemma TFlow.diff_le_C1c (hT : TFlow D X Θ K) (hX : ∀ i, Continuous (X i)) {W : Set (E d)}
    {η : E d → ℝ} (hη : C1c W η) {h : ℝ} (hh : |h| ≤ 1) (hK : K * |h| ≤ 1 / 2) :
    n2 (om D) (fun x => η (Θ h x) - η x) ≤
      |h| * (2 * n2 (om D) fun x => ∑ k, X k x * partialDeriv k η x) := by
  obtain ⟨hgc, B, hB0, hB⟩ := tf_dir_bdd hX hη
  set g : E d → ℝ := fun x => ∑ k, X k x * partialDeriv k η x
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hν : ν univ = 1 := by simp [ν]
  have : IsProbabilityMeasure ν := ⟨hν⟩
  have hGc : Continuous fun p : ℝ × E d => g (Θ (h * p.1) p.2) :=
    hgc.comp (hT.cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  have hGx (x : E d) : Continuous fun t => g (Θ (h * t) x) :=
    hGc.comp (continuous_id.prodMk continuous_const)
  -- integral representation
  have hrep (x : E d) : η (Θ h x) - η x = h * ∫ t, g (Θ (h * t) x) ∂ν := by
    have hd (t : ℝ) : HasDerivAt (fun t => η (Θ (h * t) x)) (h * g (Θ (h * t) x)) t := by
      have := (hT.hasDerivAt_comp hη.smooth x (h * t)).comp t ((hasDerivAt_id t).const_mul h)
      simpa only [mul_one, id, mul_comm] using! this
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t)
      ((continuous_const.mul (hGx x)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one] at this
    simpa [hT.zero] using this.symm
  simp_rw [hrep]
  rw [n2_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
  have hgm : MemLp g 2 (om D) := cont_memLp D hgc
  have hint : Integrable (uncurry fun (t : ℝ) (x : E d) => g (Θ (h * t) x) ^ 2)
      (ν.prod (om D)) := by
    refine Integrable.of_bound (hGc.pow 2).aestronglyMeasurable (B ^ 2) (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, uncurry, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
  have hmI : MemLp (fun x => ∫ t, g (Θ (h * t) x) ∂ν) 2 (om D) := by
    refine cont_memLp D ?_
    refine continuous_of_dominated (bound := fun _ => B)
      (fun x => (hGx x).aestronglyMeasurable) (fun x => .of_forall fun t => hB _)
      (integrable_const B) (.of_forall fun t => ?_)
    exact hGc.comp (continuous_const.prodMk continuous_id)
  refine n2_le_of_sq_le hmI (by have := n2_nonneg (μ := om D) g; positivity) ?_
  have hCS (x : E d) : (∫ t, g (Θ (h * t) x) ∂ν) ^ 2 ≤ ∫ t, g (Θ (h * t) x) ^ 2 ∂ν := by
    have hm : MemLp (fun t => g (Θ (h * t) x)) 2 ν :=
      (memLp_const B).mono (hGx x).aestronglyMeasurable
        (.of_forall fun t => (hB _).trans (le_abs_self B))
    have h1 := abs_integral_mul_le hm (memLp_const (μ := ν) (p := 2) (1 : ℝ))
    rw [n2_const] at h1
    simp only [mul_one, abs_one, probReal_univ, Real.sqrt_one] at h1
    rw [← n2_sq hm, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∫ x in D.carrier, (∫ t, g (Θ (h * t) x) ∂ν) ^ 2
      ≤ ∫ x in D.carrier, ∫ t, g (Θ (h * t) x) ^ 2 ∂ν :=
        integral_mono hmI.integrable_sq hint.integral_prod_right hCS
    _ = ∫ t, (∫ x in D.carrier, g (Θ (h * t) x) ^ 2) ∂ν := (integral_integral_swap hint).symm
    _ ≤ ∫ _, (2 * n2 (om D) g) ^ 2 ∂ν := by
        refine integral_mono_ae hint.integral_prod_left (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht' : |h * t| ≤ |h| := by
          rw [abs_mul, abs_of_pos ht.1]
          exact mul_le_of_le_one_right (abs_nonneg h) ht.2
        change ∫ x in D.carrier, g (Θ (h * t) x) ^ 2 ≤ _
        rw [← n2_sq (hT.memLp_comp (h * t) hgm)]
        exact pow_le_pow_left₀ (n2_nonneg _) (hT.n2_comp_le (ht'.trans hh)
          ((mul_le_mul_of_nonneg_left ht' hT.K_nonneg).trans hK) hgm) 2
    _ = _ := by simp

/-- **Difference quotients along the flow** of an `H¹(Ω)` function. -/
private lemma TFlow.diff_le (hT : TFlow D X Θ K) (hX : ∀ i, Continuous (X i)) :
    ∃ C, 0 ≤ C ∧ ∀ u Du, H1 D u Du → ∀ h, |h| ≤ 1 → K * |h| ≤ 1 / 2 →
      n2 (om D) (fun x => u (Θ h x) - u x) ≤ C * |h| * ∑ k, n2 (om D) (Du k) := by
  choose B hB0 hB using fun k => cont_bdd D (hX k)
  set M := ∑ k, B k
  have hBM (k : Fin d) : B k ≤ M := Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ k)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => hB0 j
  refine ⟨2 * M, by positivity, fun u Du hu h hh hK => ?_⟩
  obtain ⟨η, hη, h0, h1⟩ := hu.approx
  refine le_of_tendsto_of_tendsto' ((hT.l2Lim_comp hh hK h0).sub h0).n2
    ((tendsto_finsetSum _ fun k _ => (h1 k).n2).const_mul _) fun n => ?_
  refine (hT.diff_le_C1c hX (hη n) hh hK).trans ?_
  have hm (k : Fin d) : MemLp (partialDeriv k (η n)) 2 (om D) := (hη n).memLp_pd k _
  calc |h| * (2 * n2 (om D) fun x => ∑ k, X k x * partialDeriv k (η n) x)
      ≤ |h| * (2 * ∑ k, M * n2 (om D) (partialDeriv k (η n))) := by
        gcongr
        refine (n2_sum_le _ fun k _ => memLp_mul_bdd (hX k).aestronglyMeasurable (hB k)
          (hm k)).trans (Finset.sum_le_sum fun k _ => ?_)
        exact n2_mul_le hM ((hB k).mono fun x hx => hx.trans (hBM k)) (hm k)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- `C¹_c(ℝᵈ)` functions are dense in `L²(Ω)`. -/
private lemma tf_dense {f : E d → ℝ} (hf : MemLp f 2 (om D)) :
    ∃ g : ℕ → E d → ℝ, (∀ k, C1c univ (g k)) ∧ L2Lim (om D) g f := by
  have h (k : ℕ) : ∃ g, C1c univ g ∧ n2 (om D) (fun x => g x - f x) ≤ 1 / ((k : ℝ) + 1) := by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, hgc, hgs, hg⟩ := hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hk
    refine ⟨g, ⟨hgs.of_le (by simp), hgc, subset_univ _⟩, ?_⟩
    rw [n2_sub_comm]
    exact ENNReal.toReal_le_of_le_ofReal hk.le hg
  choose g hg hgn using h
  exact ⟨g, hg, fun k => (hg k).memLp _, hf,
    squeeze_zero (fun k => n2_nonneg _) hgn tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- The adjoint of the time-`h` difference, applied to `ψ`. -/
private noncomputable def tfAdj (Θ : ℝ → E d → E d) (ψ : E d → ℝ) (h : ℝ) (x : E d) : ℝ :=
  ψ (Θ (-h) x) * |(fderiv ℝ (Θ (-h)) x).det| - ψ x

/-- The adjoint difference is in `L²(Ω)`. -/
private lemma TFlow.adj_memLp (hT : TFlow D X Θ K) {ψ : E d → ℝ} (hψ : ContDiff ℝ 1 ψ) (h : ℝ) :
    MemLp (tfAdj Θ ψ h) 2 (om D) :=
  cont_memLp D (((hψ.continuous.comp (hT.smooth (-h)).continuous).mul (hT.det_cont (-h)).abs).sub
    hψ.continuous)

/-- Moving the difference along the flow onto the test function. -/
private lemma TFlow.integral_diff_mul (hT : TFlow D X Θ K) {f ψ : E d → ℝ} (hf : MemLp f 2 (om D))
    (hψ : ContDiff ℝ 1 ψ) (h : ℝ) :
    ∫ x in D.carrier, (f (Θ h x) - f x) * ψ x = ∫ x in D.carrier, f x * tfAdj Θ ψ h x := by
  have hψ2 := cont_memLp D hψ.continuous
  have h1 := hT.cov (-h) fun x => f (Θ h x) * ψ x
  simp only [hT.inv'] at h1
  simp only [tfAdj, sub_mul, mul_sub]
  rw [integral_sub (imul (hT.memLp_comp h hf) hψ2) (imul hf hψ2), h1, integral_sub _
    (imul hf hψ2)]
  · simp only [mul_assoc]
  · exact imul hf (cont_memLp D ((hψ.continuous.comp (hT.smooth (-h)).continuous).mul
      (hT.det_cont (-h)).abs))

/-- The adjoint difference is `O(h)` in `L²(Ω)`. -/
private lemma TFlow.adj_le (hT : TFlow D X Θ K) (hX : ∀ i, Continuous (X i)) {ψ : E d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) : ∃ C, 0 ≤ C ∧ ∀ h, |h| ≤ 1 → K * |h| ≤ 1 / 2 →
      n2 (om D) (tfAdj Θ ψ h) ≤ C * |h| := by
  obtain ⟨C, hC0, hC⟩ := hT.diff_le hX
  set S := ∑ k, n2 (om D) (partialDeriv k ψ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => n2_nonneg _
  have hψ0 := n2_nonneg (μ := om D) ψ
  have hK0 := hT.K_nonneg
  have hψ2 := cont_memLp D hψ.continuous
  refine ⟨2 * (C * S) + K * n2 (om D) ψ, by positivity, fun h hh hK => ?_⟩
  have hh' : |-h| ≤ 1 := by rwa [abs_neg]
  have h1 := hC ψ _ (H1.of_smooth hψ) (-h) hh' (by rwa [abs_neg])
  have hd (x : E d) := hT.det (-h) hh' x
  rw [abs_neg] at h1
  simp only [abs_neg] at hd
  have hd1 (x : E d) : |(|(fderiv ℝ (Θ (-h)) x).det|)| ≤ 2 := by
    have := abs_le.mp ((hd x).trans hK)
    rw [abs_abs, abs_le]
    constructor <;> linarith [this.1, this.2]
  have hd2 (x : E d) : |(|(fderiv ℝ (Θ (-h)) x).det| - 1)| ≤ K * |h| := by
    refine le_trans ?_ (hd x)
    simpa using abs_abs_sub_abs_le (fderiv ℝ (Θ (-h)) x).det 1
  have hdiff : MemLp (fun x => ψ (Θ (-h) x) - ψ x) 2 (om D) := (hT.memLp_comp (-h) hψ2).sub hψ2
  have hc := (hT.det_cont (-h)).abs
  have e : tfAdj Θ ψ h = fun x => |(fderiv ℝ (Θ (-h)) x).det| * (ψ (Θ (-h) x) - ψ x) +
      (|(fderiv ℝ (Θ (-h)) x).det| - 1) * ψ x := by
    ext x; rw [tfAdj]; ring
  rw [e]
  refine (n2_add_le (memLp_mul_bdd hc.aestronglyMeasurable (.of_forall hd1) hdiff)
    (memLp_mul_bdd (hc.sub continuous_const).aestronglyMeasurable (.of_forall hd2) hψ2)).trans ?_
  have h2 := n2_mul_le (μ := om D) zero_le_two (.of_forall hd1) hdiff
  have h3 := n2_mul_le (μ := om D) (by positivity) (.of_forall hd2) hψ2
  have h4 : n2 (om D) (fun x => ψ (Θ (-h) x) - ψ x) ≤ C * |h| * S := h1
  calc _ ≤ 2 * (C * |h| * S) + K * |h| * n2 (om D) ψ :=
        add_le_add (h2.trans (by gcongr)) h3
    _ = _ := by ring

/-- Integration by parts for the derivative along the field. -/
private lemma tf_ibp (hX : ∀ i, ContDiff ℝ 1 (X i)) {g ψ : E d → ℝ} (hg : ContDiff ℝ 1 g)
    (hψ : C1c D.carrier ψ) :
    ∫ x in D.carrier, (∑ k, X k x * partialDeriv k g x) * ψ x =
      -∫ x in D.carrier, g x * divF X ψ x := by
  have hψ' (k : Fin d) : C1c D.carrier fun x => ψ x * X k x := hψ.mul_right (hX k)
  have h1 (k : Fin d) := (H1.of_smooth (D := D) hg).test (hψ' k) k
  simp only [divF, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have := h1 k
    simp only [pd_mul hψ.smooth (hX k)] at this
    rw [this, neg_neg]
    congr 1; ext x; ring
  · exact fun k _ => (cont_memLp D (hg.continuous.mul (((pd_cont hψ.smooth k).mul
      (hX k).continuous).add (hψ.smooth.continuous.mul (pd_cont (hX k) k))))).integrable
      (by norm_num)
  · exact fun k _ => (cont_memLp D (((hX k).continuous.mul (pd_cont hg k)).mul
      hψ.smooth.continuous)).integrable (by norm_num)

/-- Limit of difference quotients along the flow for `C¹_c` functions, tested with `ψ`. -/
private lemma TFlow.tendsto_quot (hT : TFlow D X Θ K) (hX : ∀ i, ContDiff ℝ 1 (X i)) {g ψ : E d → ℝ}
    (hg : C1c univ g) (hψ : C1c D.carrier ψ) :
    Tendsto (fun h => h⁻¹ * ∫ x in D.carrier, (g (Θ h x) - g x) * ψ x) (𝓝[>] 0)
      (𝓝 (-∫ x in D.carrier, g x * divF X ψ x)) := by
  obtain ⟨-, B, hB0, hB⟩ := tf_dir_bdd (fun i => (hX i).continuous) hg
  rw [← tf_ibp hX hg.smooth hψ]
  simp_rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => B * |ψ x|)
    (.of_forall fun h => ?_) ?_ ((hψ.memLp (om D)).abs.const_mul B |>.integrable (by norm_num))
    (.of_forall fun x => ?_)
  · exact (continuous_const.mul (((hg.smooth.continuous.comp (hT.smooth h).continuous).sub
      hg.smooth.continuous).mul hψ.smooth.continuous)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : 0 < h := hh
    refine .of_forall fun x => ?_
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := h)
      (fun s _ => (hT.hasDerivAt_comp hg.smooth x s).hasDerivWithinAt) (fun s _ => hB (Θ s x))
      (mem_univ _) (mem_univ _)
    rw [hT.zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh] at this
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rwa [inv_mul_le_iff₀ hh, mul_comm h]
  · have := (hT.hasDerivAt_comp hg.smooth x 0).tendsto_slope.mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun y hy => (mem_Ioi.mp hy).ne'))
    simp only [hT.zero] at this
    refine (this.mul_const (ψ x)).congr fun h => ?_
    rw [slope_def_field, sub_zero, hT.zero]; ring

/-- Bound for the weak derivative along the field, tested with `ψ`. -/
private lemma TFlow.weak_bound (hT : TFlow D X Θ K) (hX : ∀ i, ContDiff ℝ 1 (X i)) {f : E d → ℝ}
    (hf : MemLp f 2 (om D)) {C h₀ : ℝ} (hh₀ : 0 < h₀)
    (hb : ∀ h, 0 < h → h ≤ h₀ → n2 (om D) (fun x => f (Θ h x) - f x) ≤ C * h)
    {ψ : E d → ℝ} (hψ : C1c D.carrier ψ) :
    |∫ x in D.carrier, f x * divF X ψ x| ≤ C * n2 (om D) ψ := by
  obtain ⟨C', _, hC'⟩ := hT.adj_le (fun i => (hX i).continuous) hψ.smooth
  have hψ2 := hψ.memLp (om D)
  have hdiv : MemLp (divF X ψ) 2 (om D) := cont_memLp D (divF_cont hX hψ.smooth)
  have hK0 := hT.K_nonneg
  set I := ∫ x in D.carrier, f x * divF X ψ x
  -- comparison with a `C¹_c` function
  have key (g : E d → ℝ) (hg : C1c univ g) : |I| ≤ C * n2 (om D) ψ +
      n2 (om D) (fun x => g x - f x) * (C' + n2 (om D) (divF X ψ)) := by
    have hg2 := hg.memLp (om D)
    have hgf : MemLp (fun x => g x - f x) 2 (om D) := hg2.sub hf
    set G := ∫ x in D.carrier, g x * divF X ψ x
    have hG : |-G| ≤ C * n2 (om D) ψ + n2 (om D) (fun x => g x - f x) * C' := by
      refine le_of_tendsto (hT.tendsto_quot hX hg hψ).abs ?_
      filter_upwards [Ioc_mem_nhdsGT (show 0 < min h₀ (min 1 (1 / (2 * (K + 1)))) by positivity)]
        with h hh
      have hp : 0 < h := hh.1
      obtain ⟨h1, h2, h3⟩ := (le_min_iff.trans (and_congr_right' le_min_iff)).mp hh.2
      have hK : K * |h| ≤ 1 / 2 := by
        rw [abs_of_pos hp]
        rw [le_div_iff₀ (by positivity)] at h3
        nlinarith
      have e1 := hC' h (by rwa [abs_of_pos hp]) hK
      rw [abs_of_pos hp] at e1
      have hm := hT.adj_memLp hψ.smooth h
      have e2 : ∫ x in D.carrier, (g (Θ h x) - g x) * ψ x =
          (∫ x in D.carrier, (f (Θ h x) - f x) * ψ x) +
            ∫ x in D.carrier, (g x - f x) * tfAdj Θ ψ h x := by
        rw [hT.integral_diff_mul hg2 hψ.smooth, hT.integral_diff_mul hf hψ.smooth,
          ← integral_add (imul hf hm) (imul hgf hm)]
        congr 1; ext x; ring
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, e2]
      refine (abs_add_le _ _).trans ?_
      have e3 := abs_integral_mul_le ((hT.memLp_comp h hf).sub hf) hψ2
      have e4 := abs_integral_mul_le hgf hm
      have e5 := mul_le_mul_of_nonneg_right (hb h hp h1) (n2_nonneg (μ := om D) ψ)
      have e6 := mul_le_mul_of_nonneg_left e1 (n2_nonneg (μ := om D) fun x => g x - f x)
      have e7 := e3.trans e5
      simp only [Pi.sub_apply] at e7
      linarith
    have hI : I = G - ∫ x in D.carrier, (g x - f x) * divF X ψ x := by
      rw [← integral_sub (imul hg2 hdiv) (imul hgf hdiv)]
      exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
    have e4 := abs_integral_mul_le hgf hdiv
    rw [abs_neg] at hG
    rw [hI]
    refine (abs_sub _ _).trans ?_
    linarith
  obtain ⟨g, hg, hlim⟩ := tf_dense hf
  have := (hlim.lim.mul_const (C' + n2 (om D) (divF X ψ))).const_add (C * n2 (om D) ψ)
  rw [zero_mul, add_zero] at this
  exact ge_of_tendsto' this fun n => key (g n) (hg n)

/-- The space of `C¹_c(Ω)` functions. -/
private def tfTest (D : C2Domain d) : Submodule ℝ (E d → ℝ) where
  carrier := {ψ | C1c D.carrier ψ}
  add_mem' h h' := h.add h'
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' c _ h := h.mul_left contDiff_const

/-- **Weak derivative along the field from difference quotients.** -/
private lemma TFlow.weak_of_bound (hT : TFlow D X Θ K) (hX : ∀ i, ContDiff ℝ 1 (X i)) {f : E d → ℝ}
    (hf : MemLp f 2 (om D)) {C h₀ : ℝ} (hC : 0 ≤ C) (hh₀ : 0 < h₀)
    (hb : ∀ h, 0 < h → h ≤ h₀ → n2 (om D) (fun x => f (Θ h x) - f x) ≤ C * h) :
    ∃ T, MemLp T 2 (om D) ∧ n2 (om D) T ≤ C ∧ ∀ ψ, C1c D.carrier ψ →
      ∫ x in D.carrier, f x * divF X ψ x = -∫ x in D.carrier, T x * ψ x := by
  have hm {ψ : E d → ℝ} (hψ : C1c D.carrier ψ) :
      Integrable (fun x => f x * divF X ψ x) (om D) :=
    imul hf (cont_memLp D (divF_cont hX hψ.smooth))
  let Λ : tfTest D →ₗ[ℝ] ℝ :=
    { toFun := fun ψ => -∫ x in D.carrier, f x * divF X ψ x
      map_add' := fun ψ φ => by
        have hψ : C1c D.carrier ψ := ψ.2
        have hφ : C1c D.carrier φ := φ.2
        rw [← neg_add, ← integral_add (hm hψ) (hm hφ)]
        congr 2; ext x
        rw [← mul_add, divF, divF, divF, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have := pd_add hψ.smooth hφ.smooth i x
        change partialDeriv i (fun y => ψ.1 y + φ.1 y) x * _ + (ψ.1 x + φ.1 x) * _ = _
        rw [this]; ring
      map_smul' := fun c ψ => by
        have hψ : C1c D.carrier ψ := ψ.2
        rw [RingHom.id_apply, smul_eq_mul, mul_neg, ← integral_const_mul]
        congr 2; ext x
        rw [divF, divF, mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := pd_const_mul hψ.smooth c i x
        change partialDeriv i (fun y => c * ψ.1 y) x * _ + (c * ψ.1 x) * _ = _
        rw [this]; ring }
  have hι (ψ : tfTest D) : MemLp ((tfTest D).subtype ψ) 2 (om D) :=
    C1c.memLp (W := D.carrier) ψ.2 _
  obtain ⟨T, hT2, hTn, hTi⟩ := riesz_of_bound (tfTest D).subtype hι Λ (C := C) (fun ψ => by
      change |-∫ x in D.carrier, f x * divF X ψ x| ≤ _
      rw [abs_neg]
      exact hT.weak_bound hX hf hh₀ hb ψ.2) hC
  refine ⟨T, hT2, hTn, fun ψ hψ => ?_⟩
  have : -∫ x in D.carrier, f x * divF X ψ x = ∫ x in D.carrier, T x * ψ x := hTi ⟨ψ, hψ⟩
  rw [← this, neg_neg]

end FlowPart

/-! ### Recovering a gradient from tangential derivatives

A symmetric gradient is determined by its products with `ρ`, its tangential combinations and a
strongly elliptic equation, with a bound that is uniform on the closure of `Ω`. -/

section RecoverPart

variable {d : ℕ} {D : C2Domain d}

/-- a homogeneous continuous family of functionals, positive off zero, is uniformly coercive -/
private lemma coercive_of_pos {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace X] {S : Set X} (hS : IsCompact S) (N : X → V → ℝ)
    (hN : Continuous fun q : X × V => N q.1 q.2) (hom : ∀ x c H, N x (c • H) = |c| * N x H)
    (pos : ∀ x ∈ S, ∀ H, H ≠ 0 → 0 < N x H) : ∃ κ > 0, ∀ x ∈ S, ∀ H, κ * ‖H‖ ≤ N x H := by
  have hK : IsCompact (S ×ˢ Metric.sphere (0 : V) 1) := hS.prod (isCompact_sphere _ _)
  have h0 : ∀ x, N x 0 = 0 := fun x => by simpa using hom x 0 0
  rcases (S ×ˢ Metric.sphere (0 : V) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx H => ?_⟩
    have : H = 0 := by
      by_contra hH
      have : (x, ‖H‖⁻¹ • H) ∈ S ×ˢ Metric.sphere (0 : V) 1 :=
        ⟨hx, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hH)]⟩
      simp [he] at this
    rw [this, h0]; simp
  · obtain ⟨⟨x₀, H₀⟩, ⟨hx₀, hH₀⟩, hmin⟩ := hK.exists_isMinOn hne hN.continuousOn
    have hH₀' : H₀ ≠ 0 := fun h => by simp [h] at hH₀
    refine ⟨N x₀ H₀, pos x₀ hx₀ H₀ hH₀', fun x hx H => ?_⟩
    by_cases hH : H = 0
    · rw [hH, h0]; simp
    have hn : 0 < ‖H‖ := norm_pos_iff.mpr hH
    have h1 := hmin (show (x, ‖H‖⁻¹ • H) ∈ S ×ˢ Metric.sphere (0 : V) 1 from
      ⟨hx, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩)
    change N x₀ H₀ ≤ N x (‖H‖⁻¹ • H) at h1
    rw [hom, abs_of_pos (inv_pos.mpr hn)] at h1
    calc N x₀ H₀ * ‖H‖ ≤ ‖H‖⁻¹ * N x H * ‖H‖ := by gcongr
      _ = N x H := by field_simp

/-- pure algebra: a symmetric array annihilated by all tangential combinations and by a strongly
elliptic trace vanishes -/
private lemma alg_zero {m : ℕ} {a : Fin m → Fin d → Fin m → Fin d → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (LH : ∀ (q : Fin m → ℝ) (p : Fin d → ℝ), c₀ * (∑ α, q α ^ 2) * (∑ i, p i ^ 2) ≤
      ∑ α, ∑ i, ∑ β, ∑ j, a α i β j * (q α * p i) * (q β * p j))
    {p : Fin d → ℝ} (hp : p ≠ 0) {H : Fin m → Fin d → Fin d → ℝ}
    (hs : ∀ α i j, H α i j = H α j i) (ht : ∀ α i k l, p k * H α i l = p l * H α i k)
    (he : ∀ α, ∑ i, ∑ β, ∑ j, a α i β j * H β j i = 0) : H = 0 := by
  set s := ∑ i, p i ^ 2 with hsdef
  have hs0 : 0 < s := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by
      have : p i ≠ 0 := hi
      positivity⟩
  let n (α : Fin m) (i : Fin d) := ∑ k, p k * H α i k
  let Q (α : Fin m) := ∑ l, p l * n α l
  have h1 (α i l) : s * H α i l = p l * n α i := by
    rw [hsdef, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := ht α i k l
    calc p k ^ 2 * H α i l = p k * (p k * H α i l) := by ring
      _ = _ := by rw [this]; ring
  have h2 (α i) : s * n α i = p i * Q α := by
    rw [hsdef, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e1 := h1 α i l
    have e2 := h1 α l i
    rw [hs α l i] at e2
    calc p l ^ 2 * n α i = p l * (p l * n α i) := by ring
      _ = _ := by rw [← e1, e2]; ring
  have h3 (α i l) : s ^ 2 * H α i l = p l * p i * Q α := by
    calc s ^ 2 * H α i l = s * (s * H α i l) := by ring
      _ = p l * (s * n α i) := by rw [h1]; ring
      _ = _ := by rw [h2]; ring
  have h4 (α) : ∑ i, ∑ β, ∑ j, a α i β j * (p i * p j * Q β) = 0 := by
    have := he α
    have := congrArg (s ^ 2 * ·) this
    simp only [mul_zero, Finset.mul_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have := h3 β j i
    rw [← this]; ring
  have h5 : ∑ α, ∑ i, ∑ β, ∑ j, a α i β j * (Q α * p i) * (Q β * p j) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have := congrArg (Q α * ·) (h4 α)
    simp only [mul_zero, Finset.mul_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have h6 := LH Q p
  rw [h5] at h6
  have h7 : ∑ α, Q α ^ 2 = 0 := by
    have hq : 0 ≤ ∑ α, Q α ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra hne
    have : 0 < ∑ α, Q α ^ 2 := lt_of_le_of_ne hq (Ne.symm hne)
    have : 0 < c₀ * (∑ α, Q α ^ 2) * s := by positivity
    linarith
  have h8 (α) : Q α = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h7 α (Finset.mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  funext α i l
  have := h3 α i l
  rw [h8, mul_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_pos hs0 2).ne'

/-- the pointwise lower bound on the closure of the domain -/
private lemma alg_coercive (D : C2Domain d) {m : ℕ} {a : Fin m → Fin d → Fin m → Fin d → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (LH : ∀ (q : Fin m → ℝ) (p : Fin d → ℝ), c₀ * (∑ α, q α ^ 2) * (∑ i, p i ^ 2) ≤
      ∑ α, ∑ i, ∑ β, ∑ j, a α i β j * (q α * p i) * (q β * p j)) :
    ∃ κ > 0, ∀ x ∈ closure D.carrier, ∀ H : Fin m → Fin d → Fin d → ℝ, κ * ‖H‖ ≤
      ∑ α, ∑ i, ∑ j, |D.ρ x * H α i j| + ∑ α, ∑ i, ∑ k, ∑ l,
        |partialDeriv k D.ρ x * H α i l - partialDeriv l D.ρ x * H α i k| +
      ∑ α, ∑ i, ∑ j, |H α i j - H α j i| + ∑ α, |∑ i, ∑ β, ∑ j, a α i β j * H β j i| := by
  have hpd (k : Fin d) := pd_cont (rho_C1 D) k
  have hρ := (rho_C1 D).continuous
  refine coercive_of_pos D.isBounded.isCompact_closure _ ?_ ?_ ?_
  · fun_prop
  · intro x c H
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, ← abs_mul]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by congr 1; ring
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by congr 1; ring
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by congr 1; ring
    · refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun j _ => by ring
  · intro x hx H hH
    have n1 : 0 ≤ ∑ α, ∑ i, ∑ j, |D.ρ x * H α i j| := by positivity
    have n2 : 0 ≤ ∑ α, ∑ i, ∑ k, ∑ l,
      |partialDeriv k D.ρ x * H α i l - partialDeriv l D.ρ x * H α i k| := by positivity
    have n3 : 0 ≤ ∑ α, ∑ i, ∑ j, |H α i j - H α j i| := by positivity
    have n4 : 0 ≤ ∑ α, |∑ i, ∑ β, ∑ j, a α i β j * H β j i| := by positivity
    by_contra! hle
    have e1 : ∑ α, ∑ i, ∑ j, |D.ρ x * H α i j| = 0 := by linarith
    have e2 : ∑ α, ∑ i, ∑ k, ∑ l,
      |partialDeriv k D.ρ x * H α i l - partialDeriv l D.ρ x * H α i k| = 0 := by linarith
    have e3 : ∑ α, ∑ i, ∑ j, |H α i j - H α j i| = 0 := by linarith
    have e4 : ∑ α, |∑ i, ∑ β, ∑ j, a α i β j * H β j i| = 0 := by linarith
    have z1 (α i j) : D.ρ x * H α i j = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp e1 α
        (Finset.mem_univ _)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp this i
        (Finset.mem_univ _)
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp this j
        (Finset.mem_univ _))
    have z2 (α i k l) :
        partialDeriv k D.ρ x * H α i l - partialDeriv l D.ρ x * H α i k = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp e2 α
        (Finset.mem_univ _)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp this i
        (Finset.mem_univ _)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp this k
        (Finset.mem_univ _)
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp this l
        (Finset.mem_univ _))
    have z3 (α i j) : H α i j - H α j i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp e3 α
        (Finset.mem_univ _)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp this i
        (Finset.mem_univ _)
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp this j
        (Finset.mem_univ _))
    have z4 (α) : ∑ i, ∑ β, ∑ j, a α i β j * H β j i = 0 :=
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp e4 α
        (Finset.mem_univ _))
    by_cases hr : D.ρ x = 0
    · have hp : (fun k => partialDeriv k D.ρ x) ≠ 0 := by
        intro h0
        apply D.fderiv_ne_zero x hr
        have hz : (fderiv ℝ D.ρ x : E d →ₗ[ℝ] ℝ) = 0 := by
          refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun k => ?_
          simpa [partialDeriv] using congrFun h0 k
        ext v
        exact congrArg (fun L : E d →ₗ[ℝ] ℝ => L v) hz
      exact hH (alg_zero hc₀ LH hp (fun α i j => sub_eq_zero.mp (z3 α i j))
        (fun α i k l => sub_eq_zero.mp (z2 α i k l)) z4)
    · apply hH
      funext α i j
      exact (mul_eq_zero.mp (z1 α i j)).resolve_left hr

/-- dividing a test function by the defining function -/
private lemma C1c.div_rho {ψ : E d → ℝ} (h : C1c D.carrier ψ) :
    C1c D.carrier fun x => ψ x / D.ρ x := by
  have hne : ∀ x ∈ D.carrier, D.ρ x ≠ 0 := fun x hx => by
    rw [D.carrier_eq] at hx
    exact (show D.ρ x < 0 from hx).ne
  refine ⟨?_, h.compact.mono' ?_, (closure_mono ?_).trans h.supp⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact h.smooth.contDiffAt.div (rho_C1 D).contDiffAt (hne x (h.supp hx))
    · have : (fun x => ψ x / D.ρ x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · intro x hx
    apply subset_tsupport
    exact fun h0 => hx (by simp [h0])
  · intro x hx h0
    exact hx (by simp [h0])

private lemma loc_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ}
    (h : ∀ i ∈ s, LocallyIntegrableOn (f i) D.carrier) :
    LocallyIntegrableOn (fun x => ∑ i ∈ s, f i x) D.carrier := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (locallyIntegrable_zero (μ := volume)).locallyIntegrableOn D.carrier
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private lemma n2_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) :
    n2 μ (fun x => |f x|) = n2 μ f :=
  le_antisymm (n2_le_of_ae hf (by simp)) (n2_le_of_ae hf.abs (by simp))

/-- Recovering the full weak gradient of `F` from `ρ`-weighted and tangential derivatives, the
symmetry of the gradient and a strongly elliptic equation. -/
private lemma recover (D : C2Domain d) {m : ℕ} {a : Fin m → Fin d → Fin m → Fin d → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (LH : ∀ (q : Fin m → ℝ) (p : Fin d → ℝ), c₀ * (∑ α, q α ^ 2) * (∑ i, p i ^ 2) ≤
      ∑ α, ∑ i, ∑ β, ∑ j, a α i β j * (q α * p i) * (q β * p j)) :
    ∃ C, 0 ≤ C ∧ ∀ (F : Fin m → Fin d → E d → ℝ) (T : Fin m → Fin d → Fin d → E d → ℝ)
      (S : Fin m → Fin d → Fin d → Fin d → E d → ℝ) (q : Fin m → E d → ℝ),
      (∀ α i, MemLp (F α i) 2 (om D)) → (∀ α i j, MemLp (T α i j) 2 (om D)) →
      (∀ α i k l, MemLp (S α i k l) 2 (om D)) → (∀ α, MemLp (q α) 2 (om D)) →
      (∀ α i j ψ, C1c D.carrier ψ →
        ∫ x in D.carrier, F α i x * partialDeriv j (fun y => ψ y * D.ρ y) x =
          -∫ x in D.carrier, T α i j x * ψ x) →
      (∀ α i k l ψ, C1c D.carrier ψ →
        ∫ x in D.carrier, F α i x * (partialDeriv l (fun y => ψ y * partialDeriv k D.ρ y) x -
          partialDeriv k (fun y => ψ y * partialDeriv l D.ρ y) x) =
          -∫ x in D.carrier, S α i k l x * ψ x) →
      (∀ α i j ψ, IsTestFunctionOn D.carrier ψ →
        ∫ x in D.carrier, F α i x * partialDeriv j ψ x =
          ∫ x in D.carrier, F α j x * partialDeriv i ψ x) →
      (∀ α ψ, IsTestFunctionOn D.carrier ψ →
        ∫ x in D.carrier, ∑ i, (∑ β, ∑ j, a α i β j * F β j x) * partialDeriv i ψ x =
          ∫ x in D.carrier, q α x * ψ x) →
      ∃ H : Fin m → Fin d → Fin d → E d → ℝ,
        (∀ α i j, MemLp (H α i j) 2 (om D) ∧
          IsWeakPartialDerivOn D.carrier j (F α i) (H α i j)) ∧
        ∀ α i j, n2 (om D) (H α i j) ≤ C * (∑ α, ∑ i, ∑ j, n2 (om D) (T α i j) +
          ∑ α, ∑ i, ∑ k, ∑ l, n2 (om D) (S α i k l) + ∑ α, n2 (om D) (q α)) := by
  obtain ⟨κ, hκ, hco⟩ := alg_coercive D hc₀ LH
  refine ⟨κ⁻¹, (inv_pos.mpr hκ).le, fun F T S q hF hTm hSm hqm hT hS hsym heq => ?_⟩
  have hne : ∀ x ∈ D.carrier, D.ρ x ≠ 0 := fun x hx => by
    rw [D.carrier_eq] at hx
    exact (show D.ρ x < 0 from hx).ne
  let H (α : Fin m) (i j : Fin d) (x : E d) := T α i j x / D.ρ x
  have hHm (α i j) : AEStronglyMeasurable (H α i j) (om D) :=
    ((hTm α i j).aestronglyMeasurable.aemeasurable.div
      (rho_C1 D).continuous.measurable.aemeasurable).aestronglyMeasurable
  have hloc (α i j) : LocallyIntegrableOn (H α i j) D.carrier := by
    have h2 := (memLp_locInt (hTm α i j)).continuousOn_mul (g := fun x => (D.ρ x)⁻¹)
      ((rho_C1 D).continuous.continuousOn.inv₀ hne) D.isOpen.isLocallyClosed
    refine h2.congr (.of_forall fun x => ?_)
    simp only [H, div_eq_inv_mul]
  have hHi (α i j) {ψ : E d → ℝ} (hψ : C1c D.carrier ψ) :
      Integrable (fun x => H α i j x * ψ x) (om D) := by
    refine (imul (hTm α i j) (hψ.div_rho.memLp (om D))).congr (.of_forall fun x => ?_)
    simp only [H]; ring
  -- weak derivative against `C¹_c(Ω)`
  have hw (α i j) {ψ : E d → ℝ} (hψ : C1c D.carrier ψ) :
      ∫ x in D.carrier, F α i x * partialDeriv j ψ x = -∫ x in D.carrier, H α i j x * ψ x := by
    have := hT α i j _ hψ.div_rho
    have e : (fun y => ψ y / D.ρ y * D.ρ y) = ψ := by
      ext y
      by_cases hy : y ∈ D.carrier
      · exact div_mul_cancel₀ _ (hne y hy)
      · rw [hψ.eq_zero hy]; simp
    rw [e] at this
    rw [this]
    congr 2; ext x; simp only [H]; ring
  have hpk (k : Fin d) : ContDiff ℝ 1 (partialDeriv k D.ρ) :=
    (D.contDiff_ρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hlocC {f : E d → ℝ} {g : E d → ℝ} (hf : LocallyIntegrableOn f D.carrier)
      (hg : Continuous g) : LocallyIntegrableOn (fun x => g x * f x) D.carrier :=
    hf.continuousOn_mul hg.continuousOn D.isOpen.isLocallyClosed
  -- tangential combinations
  have htan (α i k l) : (fun x => partialDeriv k D.ρ x * H α i l x -
      partialDeriv l D.ρ x * H α i k x) =ᵐ[om D] S α i k l := by
    have hz := ae_zero_of_test (D := D)
      (((hlocC (hloc α i l) (hpk k).continuous).sub (hlocC (hloc α i k) (hpk l).continuous)).sub
        (memLp_locInt (hSm α i k l))) fun ψ hψ => by
      have hψ' := C1c.of_test hψ
      have h1 := hS α i k l ψ hψ'
      have h2 := hw α i l (hψ'.mul_right (hpk k))
      have h3 := hw α i k (hψ'.mul_right (hpk l))
      simp only [mul_sub] at h1
      rw [integral_sub (imul (hF α i) ((hψ'.mul_right (hpk k)).memLp_pd l _))
        (imul (hF α i) ((hψ'.mul_right (hpk l)).memLp_pd k _)), h2, h3] at h1
      have i1 := hHi α i l (hψ'.mul_right (hpk k))
      have i2 := hHi α i k (hψ'.mul_right (hpk l))
      have i3 := imul (hSm α i k l) (hψ'.memLp (om D))
      have : ∫ x in D.carrier, ((fun x => partialDeriv k D.ρ x * H α i l x) -
          (fun x => partialDeriv l D.ρ x * H α i k x) - S α i k l) x * ψ x =
          ∫ x in D.carrier, (H α i l x * (ψ x * partialDeriv k D.ρ x) -
            H α i k x * (ψ x * partialDeriv l D.ρ x) - S α i k l x * ψ x) := by
        congr 1; ext x; simp only [Pi.sub_apply]; ring
      rw [this, integral_sub (i1.sub' i2) i3, integral_sub i1 i2]
      linarith
    filter_upwards [hz] with x hx
    simp only [Pi.sub_apply, Pi.zero_apply] at hx
    linarith
  -- symmetry
  have hsy (α i j) : (fun x => H α i j x - H α j i x) =ᵐ[om D] 0 := by
    refine ae_zero_of_test ((hloc α i j).sub (hloc α j i)) fun ψ hψ => ?_
    have hψ' := C1c.of_test hψ
    have h1 := hsym α i j ψ hψ
    rw [hw α i j hψ', hw α j i hψ'] at h1
    simp only [sub_mul]
    rw [integral_sub (hHi α i j hψ') (hHi α j i hψ')]
    linarith
  -- the equation
  have heqa (α) : (fun x => ∑ i, ∑ β, ∑ j, a α i β j * H β j i x) =ᵐ[om D] fun x => -q α x := by
    have hsl : LocallyIntegrableOn (fun x => ∑ i, ∑ β, ∑ j, a α i β j * H β j i x) D.carrier :=
      loc_sum _ fun i _ => loc_sum _ fun β _ => loc_sum _ fun j _ =>
        hlocC (hloc β j i) continuous_const
    have hz := ae_zero_of_test (hsl.add (memLp_locInt (hqm α))) fun ψ hψ => by
      have hψ' := C1c.of_test hψ
      have h1 := heq α ψ hψ
      have i1 (i β j) : Integrable (fun x => a α i β j * (F β j x * partialDeriv i ψ x)) (om D) :=
        (imul (hF β j) (hψ'.memLp_pd i _)).const_mul _
      have i2 (i β j) : Integrable (fun x => a α i β j * (H β j i x * ψ x)) (om D) :=
        (hHi β j i hψ').const_mul _
      have e1 : ∫ x in D.carrier, ∑ i, (∑ β, ∑ j, a α i β j * F β j x) * partialDeriv i ψ x =
          ∑ i, ∑ β, ∑ j, a α i β j * ∫ x in D.carrier, F β j x * partialDeriv i ψ x := by
        simp only [Finset.sum_mul, mul_assoc]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun β _ =>
          integrable_finsetSum _ fun j _ => i1 i β j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun β _ => integrable_finsetSum _ fun j _ => i1 i β j]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [integral_finsetSum _ fun j _ => i1 i β j]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      have e2 : ∫ x in D.carrier, (∑ i, ∑ β, ∑ j, a α i β j * H β j i x) * ψ x =
          ∑ i, ∑ β, ∑ j, a α i β j * ∫ x in D.carrier, H β j i x * ψ x := by
        simp only [Finset.sum_mul, mul_assoc]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun β _ =>
          integrable_finsetSum _ fun j _ => i2 i β j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun β _ => integrable_finsetSum _ fun j _ => i2 i β j]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [integral_finsetSum _ fun j _ => i2 i β j]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      have i3 : Integrable (fun x => (∑ i, ∑ β, ∑ j, a α i β j * H β j i x) * ψ x) (om D) := by
        simp only [Finset.sum_mul, mul_assoc]
        exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun β _ =>
          integrable_finsetSum _ fun j _ => i2 i β j
      rw [e1] at h1
      simp only [Pi.add_apply, add_mul]
      rw [integral_add i3 (imul (hqm α) (hψ'.memLp _)), e2, ← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hw β j i hψ']; ring
    filter_upwards [hz] with x hx
    simp only [Pi.add_apply, Pi.zero_apply] at hx
    linarith
  -- the pointwise bound
  let B (x : E d) := ∑ α, ∑ i, ∑ j, |T α i j x| + ∑ α, ∑ i, ∑ k, ∑ l, |S α i k l x| +
    ∑ α, |q α x|
  have b1 : MemLp (fun x => ∑ α, ∑ i, ∑ j, |T α i j x|) 2 (om D) :=
    memLp_finsetSum _ fun α _ => memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      (hTm α i j).abs
  have b2 : MemLp (fun x => ∑ α, ∑ i, ∑ k, ∑ l, |S α i k l x|) 2 (om D) :=
    memLp_finsetSum _ fun α _ => memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ =>
      memLp_finsetSum _ fun l _ => (hSm α i k l).abs
  have b3 : MemLp (fun x => ∑ α, |q α x|) 2 (om D) := memLp_finsetSum _ fun α _ => (hqm α).abs
  have hB : MemLp B 2 (om D) := (b1.add b2).add b3
  have hBn : n2 (om D) B ≤ ∑ α, ∑ i, ∑ j, n2 (om D) (T α i j) +
      ∑ α, ∑ i, ∑ k, ∑ l, n2 (om D) (S α i k l) + ∑ α, n2 (om D) (q α) := by
    refine (n2_add_le (b1.add b2) b3).trans (add_le_add ((n2_add_le b1 b2).trans
      (add_le_add ?_ ?_)) ?_)
    · refine (n2_sum_le _ fun α _ => memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
        (hTm α i j).abs).trans (Finset.sum_le_sum fun α _ => ?_)
      refine (n2_sum_le _ fun i _ => memLp_finsetSum _ fun j _ =>
        (hTm α i j).abs).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (n2_sum_le _ fun j _ => (hTm α i j).abs).trans
        (Finset.sum_le_sum fun j _ => (n2_abs (hTm α i j)).le)
    · refine (n2_sum_le _ fun α _ => memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ =>
        memLp_finsetSum _ fun l _ => (hSm α i k l).abs).trans (Finset.sum_le_sum fun α _ => ?_)
      refine (n2_sum_le _ fun i _ => memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ =>
        (hSm α i k l).abs).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (n2_sum_le _ fun k _ => memLp_finsetSum _ fun l _ =>
        (hSm α i k l).abs).trans (Finset.sum_le_sum fun k _ => ?_)
      exact (n2_sum_le _ fun l _ => (hSm α i k l).abs).trans
        (Finset.sum_le_sum fun l _ => (n2_abs (hSm α i k l)).le)
    · exact (n2_sum_le _ fun α _ => (hqm α).abs).trans
        (Finset.sum_le_sum fun α _ => (n2_abs (hqm α)).le)
  have hpt : ∀ᵐ x ∂om D, ∀ α i j, |H α i j x| ≤ |κ⁻¹ * B x| := by
    have e1 : ∀ᵐ x ∂om D, ∀ α i k l, partialDeriv k D.ρ x * H α i l x -
        partialDeriv l D.ρ x * H α i k x = S α i k l x := by
      simp only [ae_all_iff]; exact fun α i k l => htan α i k l
    have e2 : ∀ᵐ x ∂om D, ∀ α i j, H α i j x - H α j i x = 0 := by
      simp only [ae_all_iff]; exact fun α i j => hsy α i j
    have e3 : ∀ᵐ x ∂om D, ∀ α, ∑ i, ∑ β, ∑ j, a α i β j * H β j i x = -q α x := by
      simp only [ae_all_iff]; exact heqa
    filter_upwards [e1, e2, e3, ae_restrict_mem D.isOpen.measurableSet] with x e1 e2 e3 hx α i j
    have h := hco x (subset_closure hx) fun α i j => H α i j x
    simp only [e1, e2, e3, abs_zero, Finset.sum_const_zero, add_zero, abs_neg] at h
    have h' : ∀ α i j, D.ρ x * H α i j x = T α i j x := fun α i j => mul_div_cancel₀ _ (hne x hx)
    simp only [h'] at h
    have h1 : |H α i j x| ≤ ‖fun α i j => H α i j x‖ :=
      ((norm_le_pi_norm (fun j => H α i j x) j).trans
        (norm_le_pi_norm (fun i j => H α i j x) i)).trans
        (norm_le_pi_norm (fun α i j => H α i j x) α)
    refine le_trans ?_ (le_abs_self _)
    rw [inv_mul_eq_div, le_div_iff₀ hκ, mul_comm]
    exact (mul_le_mul_of_nonneg_left h1 hκ.le).trans h
  have hκB := hB.const_mul κ⁻¹
  refine ⟨H, fun α i j => ⟨hκB.mono (hHm α i j) (hpt.mono fun x hx => hx α i j), fun ψ hψ =>
    hw α i j (C1c.of_test hψ)⟩, fun α i j => ?_⟩
  refine (n2_le_of_ae hκB (hpt.mono fun x hx => hx α i j)).trans ?_
  rw [n2_const_mul, abs_of_pos (inv_pos.mpr hκ)]
  exact mul_le_mul_of_nonneg_left hBn (inv_pos.mpr hκ).le

end RecoverPart

/-! ### Second derivatives up to the boundary

The `H²(Ω)` estimate for strongly elliptic systems with constant coefficients, for the natural
and for the Dirichlet boundary condition. -/

section EllipticPart

variable {d : ℕ} {D : C2Domain d} {m : ℕ}

/-- total `L²` norm of an array of functions -/
private noncomputable def nA (D : C2Domain d) (P : Fin m → Fin d → E d → ℝ) : ℝ :=
  ∑ α, ∑ i, n2 (om D) (P α i)

private lemma nA_nonneg (P : Fin m → Fin d → E d → ℝ) : 0 ≤ nA D P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _

private lemma n2_le_nA (P : Fin m → Fin d → E d → ℝ) (α : Fin m) (i : Fin d) :
    n2 (om D) (P α i) ≤ nA D P :=
  (Finset.single_le_sum (f := fun i => n2 (om D) (P α i)) (fun _ _ => n2_nonneg _)
    (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun α => ∑ i, n2 (om D) (P α i))
      (fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _) (Finset.mem_univ α))

private lemma nA_le {P : Fin m → Fin d → E d → ℝ} {c : ℝ} (h : ∀ α i, n2 (om D) (P α i) ≤ c) :
    nA D P ≤ m * d * c := by
  refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => h α i).trans ?_
  simp [mul_assoc]

/-- pairing of arrays -/
private lemma pair_le {P Q : Fin m → Fin d → E d → ℝ} (hP : ∀ α i, MemLp (P α i) 2 (om D))
    (hQ : ∀ α i, MemLp (Q α i) 2 (om D)) :
    |∫ x in D.carrier, ∑ α, ∑ i, P α i x * Q α i x| ≤ nA D P * nA D Q := by
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => imul (hP α i) (hQ α i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [nA, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [integral_finsetSum _ fun i _ => imul (hP α i) (hQ α i), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (abs_integral_mul_le (hP α i) (hQ α i)).trans ?_
  exact mul_le_mul_of_nonneg_left (n2_le_nA Q α i) (n2_nonneg _)

private lemma pair_integrable {P Q : Fin m → Fin d → E d → ℝ} (hP : ∀ α i, MemLp (P α i) 2 (om D))
    (hQ : ∀ α i, MemLp (Q α i) 2 (om D)) :
    Integrable (fun x => ∑ α, ∑ i, P α i x * Q α i x) (om D) :=
  integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => imul (hP α i) (hQ α i)

/-- the flux array -/
private noncomputable def fl (a : Fin m → Fin d → Fin m → Fin d → ℝ) (P : Fin m → Fin d → E d → ℝ)
    (α : Fin m) (i : Fin d) (x : E d) : ℝ := ∑ β, ∑ j, a α i β j * P β j x

private lemma fl_memLp (a : Fin m → Fin d → Fin m → Fin d → ℝ) {P : Fin m → Fin d → E d → ℝ}
    (hP : ∀ α i, MemLp (P α i) 2 (om D)) (α : Fin m) (i : Fin d) : MemLp (fl a P α i) 2 (om D) :=
  memLp_finsetSum _ fun β _ => memLp_finsetSum _ fun j _ => (hP β j).const_mul _

/-- crude norm of the coefficient tensor -/
private noncomputable def cA (a : Fin m → Fin d → Fin m → Fin d → ℝ) : ℝ :=
  ∑ α, ∑ i, ∑ β, ∑ j, |a α i β j|

private lemma cA_nonneg (a : Fin m → Fin d → Fin m → Fin d → ℝ) : 0 ≤ cA a := by
  unfold cA; positivity

private lemma le_cA (a : Fin m → Fin d → Fin m → Fin d → ℝ) (α i) (β : Fin m) (j : Fin d) :
    |a α i β j| ≤ cA a := by
  refine (Finset.single_le_sum (f := fun j => |a α i β j|) (fun _ _ => by positivity)
    (Finset.mem_univ j)).trans ?_
  refine (Finset.single_le_sum (f := fun β => ∑ j, |a α i β j|) (fun _ _ => by positivity)
    (Finset.mem_univ β)).trans ?_
  refine (Finset.single_le_sum (f := fun i => ∑ β, ∑ j, |a α i β j|) (fun _ _ => by positivity)
    (Finset.mem_univ i)).trans ?_
  exact Finset.single_le_sum (f := fun α => ∑ i, ∑ β, ∑ j, |a α i β j|)
    (fun _ _ => by positivity) (Finset.mem_univ α)

private lemma fl_n2 (a : Fin m → Fin d → Fin m → Fin d → ℝ) {P : Fin m → Fin d → E d → ℝ}
    (hP : ∀ α i, MemLp (P α i) 2 (om D)) (α : Fin m) (i : Fin d) :
    n2 (om D) (fl a P α i) ≤ cA a * nA D P := by
  refine (n2_sum_le _ fun β _ => memLp_finsetSum _ fun j _ => (hP β j).const_mul _).trans ?_
  rw [nA, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [Finset.mul_sum]
  refine (n2_sum_le _ fun j _ => (hP β j).const_mul _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [n2_const_mul]
  exact mul_le_mul_of_nonneg_right (le_cA a α i β j) (n2_nonneg _)

/-- multiplication of the gradient index by a bounded matrix -/
private lemma mat_memLp {P : Fin d → E d → ℝ} (hP : ∀ i, MemLp (P i) 2 (om D)) {M : Fin d → E d → ℝ}
    {ε : ℝ} (hM : ∀ k, AEStronglyMeasurable (M k) (om D)) (hMb : ∀ k x, |M k x| ≤ ε) :
    MemLp (fun x => ∑ k, P k x * M k x) 2 (om D) := by
  refine memLp_finsetSum _ fun k _ => ?_
  simpa only [mul_comm] using memLp_mul_bdd (hM k) (.of_forall (hMb k)) (hP k)

private lemma mat_n2 {P : Fin d → E d → ℝ} (hP : ∀ i, MemLp (P i) 2 (om D)) {M : Fin d → E d → ℝ}
    {ε : ℝ}
    (hε : 0 ≤ ε) (hM : ∀ k, AEStronglyMeasurable (M k) (om D)) (hMb : ∀ k x, |M k x| ≤ ε) :
    n2 (om D) (fun x => ∑ k, P k x * M k x) ≤ ε * ∑ k, n2 (om D) (P k) := by
  have h1 (k) : MemLp (fun x => P k x * M k x) 2 (om D) := by
    simpa only [mul_comm] using memLp_mul_bdd (hM k) (.of_forall (hMb k)) (hP k)
  refine (n2_sum_le _ fun k _ => h1 k).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  simpa only [mul_comm] using n2_mul_le hε (.of_forall (hMb k)) (hP k)

private lemma quad_le {y p q : ℝ} (hq : 0 ≤ q) (h : y ^ 2 ≤ p * y + q ^ 2) (hp : 0 ≤ p) :
    y ≤ p + q := by
  by_contra! hlt
  nlinarith

private lemma Approx.sub {W : Set (E d)} {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ}
    (h : Approx D W u Du) (h' : Approx D W v Dv) :
    Approx D W (fun x => u x - v x) (fun i x => Du i x - Dv i x) := by
  obtain ⟨η, hη, h0, h1⟩ := h
  obtain ⟨ξ, hξ, h0', h1'⟩ := h'
  have hc : ContDiff ℝ 1 fun _ : E d => (-1 : ℝ) := contDiff_const
  refine ⟨fun k x => η k x + (-1) * ξ k x, fun k => (hη k).add ((hξ k).mul_left hc), ?_,
    fun i => ?_⟩
  · exact (h0.sub h0').congr (fun k => .of_forall fun x => by ring) .rfl
  · refine ((h1 i).sub (h1' i)).congr (fun k => .of_forall fun x => ?_) .rfl
    change _ = partialDeriv i (fun x => η k x + (-1) * ξ k x) x
    rw [pd_add (hη k).smooth ((hξ k).mul_left hc).smooth, pd_const_mul (hξ k).smooth]
    ring

/-- **Tangential difference quotients of the gradient** of a weak solution of a constant
coefficient system `-∂ᵢ(a ∂v) = g - ∂ᵢ Gᵢ` with natural or Dirichlet boundary condition. -/
private lemma diff_grad {X : Fin d → E d → ℝ} {Θ : ℝ → E d → E d} {K : ℝ} (hT : TFlow D X Θ K)
    (hX : ∀ i, ContDiff ℝ 1 (X i)) (a : Fin m → Fin d → Fin m → Fin d → ℝ) {W : Set (E d)}
    (hW : W = univ ∨ W = D.carrier)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (coer : ∀ (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ),
      (∀ α, Approx D W (w α) (Dw α)) → c₀ * ∑ α, ∑ i, n2 (om D) (Dw α i) ^ 2 ≤
        (∫ x in D.carrier, ∑ α, ∑ i, fl a Dw α i x * Dw α i x) +
          C₀ * ∑ α, n2 (om D) (w α) ^ 2) :
    ∃ C h₀, 0 ≤ C ∧ 0 < h₀ ∧ ∀ (v : Fin m → E d → ℝ) (Dv : Fin m → Fin d → E d → ℝ)
      (g : Fin m → E d → ℝ) (G : Fin m → Fin d → E d → ℝ) (DG : Fin m → Fin d → Fin d → E d → ℝ),
      (∀ α, Approx D W (v α) (Dv α)) → (∀ α, MemLp (g α) 2 (om D)) →
      (∀ α i, H1 D (G α i) (DG α i)) →
      (∀ η : Fin m → E d → ℝ, (∀ α, C1c W (η α)) →
        ∫ x in D.carrier, ∑ α, ∑ i, fl a Dv α i x * partialDeriv i (η α) x =
          (∫ x in D.carrier, ∑ α, g α x * η α x) +
            ∫ x in D.carrier, ∑ α, ∑ i, G α i x * partialDeriv i (η α) x) →
      ∀ h, 0 < h → h ≤ h₀ → ∀ α i, n2 (om D) (fun x => Dv α i (Θ h x) - Dv α i x) ≤
        C * (nA D Dv + ∑ α, n2 (om D) (g α) + nA D G + ∑ α, nA D (DG α)) * h := by
  obtain ⟨C₁, hC₁, hdiff⟩ := hT.diff_le fun i => (hX i).continuous
  have hK := hT.K_nonneg
  have hcA := cA_nonneg a
  set N : ℝ := m * d * cA a with hN
  have hN0 : 0 ≤ N := by positivity
  set C₂ : ℝ := C₁ + 6 * d * K * (N + 1) + C₁ + N * (2 * d * K) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C₃ : ℝ := m * d / c₀ * C₂ + √(m * d * C₀ / c₀) * C₁ with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨C₃ + 2 * d * K, 1 / (2 * (K + 1)), by positivity, by positivity,
    fun v Dv g G DG hv hg hG heq h hh hh₀ => ?_⟩
  have hh1 : |h| ≤ 1 := by
    rw [abs_of_pos hh]
    refine hh₀.trans ?_
    rw [div_le_one (by positivity)]; linarith
  have hh1' : |-h| ≤ 1 := by rwa [abs_neg]
  have hKh : K * |h| ≤ 1 / 2 := by
    rw [abs_of_pos hh]
    refine (mul_le_mul_of_nonneg_left hh₀ hK).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hKh' : K * |-h| ≤ 1 / 2 := by rwa [abs_neg]
  have hKh0 : 0 ≤ K * h := by positivity
  have hKhh : K * h ≤ 1 / 2 := by rwa [abs_of_pos hh] at hKh
  have hDv (α i) : MemLp (Dv α i) 2 (om D) := (hv α).h1.memD i
  have hGm (α i) : MemLp (G α i) 2 (om D) := (hG α i).mem
  set KK : ℝ := nA D Dv + ∑ α, n2 (om D) (g α) + nA D G + ∑ α, nA D (DG α) with hKK
  have k1 : 0 ≤ nA D Dv := nA_nonneg _
  have k2 : 0 ≤ ∑ α, n2 (om D) (g α) := Finset.sum_nonneg fun _ _ => n2_nonneg _
  have k3 : 0 ≤ nA D G := nA_nonneg _
  have k4 : 0 ≤ ∑ α, nA D (DG α) := Finset.sum_nonneg fun _ _ => nA_nonneg _
  have hKK0 : 0 ≤ KK := by positivity
  -- Jacobian factors
  let δ (k i : Fin d) : ℝ := if k = i then 1 else 0
  let J (k i : Fin d) (x : E d) := partialDeriv i (fun y => Θ h y k) x
  let J' (k i : Fin d) (x : E d) := partialDeriv i (fun y => Θ (-h) y k) (Θ h x)
  let dt (x : E d) := |(fderiv ℝ (Θ h) x).det|
  have hΘc (s : ℝ) (k : Fin d) : ContDiff ℝ 1 fun y => Θ s y k :=
    (contDiff_piLp 2).mp (hT.smooth s) k
  have hJc (k i) : Continuous (J k i) := pd_cont (hΘc h k) i
  have hJ'c (k i) : Continuous (J' k i) := (pd_cont (hΘc (-h) k) i).comp (hT.smooth h).continuous
  have hdtc : Continuous dt :=
    (ContinuousLinearMap.continuous_det.comp ((hT.smooth h).continuous_fderiv one_ne_zero)).abs
  have hJ (k i x) : |J k i x - δ k i| ≤ K * h := by
    have := hT.jac h hh1 x i k
    rwa [abs_of_pos hh] at this
  have hJ' (k i x) : |J' k i x - δ k i| ≤ K * h := by
    have := hT.jac (-h) hh1' (Θ h x) i k
    rwa [abs_neg, abs_of_pos hh] at this
  have hdt (x) : |dt x - 1| ≤ K * h := by
    have h1 := hT.det h hh1 x
    rw [abs_of_pos hh] at h1
    have h2 := abs_abs_sub_abs_le (fderiv ℝ (Θ h) x).det 1
    rw [abs_one] at h2
    exact h2.trans h1
  let Md (k i : Fin d) (x : E d) := J' k i x * dt x - δ k i
  have hMdc (k i) : Continuous (Md k i) := ((hJ'c k i).mul hdtc).sub continuous_const
  have hMd (k i x) : |Md k i x| ≤ 3 * (K * h) := by
    have e : Md k i x = (J' k i x - δ k i) * dt x + δ k i * (dt x - 1) := by simp only [Md]; ring
    have h1 : |dt x| ≤ 3 / 2 := by
      have := abs_le.mp (hdt x)
      rw [abs_le]; constructor <;> linarith
    have h2 : |δ k i| ≤ 1 := by simp only [δ]; split_ifs <;> simp
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h3 := mul_le_mul (hJ' k i x) h1 (abs_nonneg _) hKh0
    have h4 := mul_le_mul h2 (hdt x) (abs_nonneg _) zero_le_one
    linarith
  -- the total flux
  let Z (α : Fin m) (i : Fin d) (x : E d) := fl a Dv α i x - G α i x
  have hZ (α i) : MemLp (Z α i) 2 (om D) := (fl_memLp a hDv α i).sub (hGm α i)
  have hZn : nA D Z ≤ (N + 1) * KK := by
    have h1 : nA D Z ≤ nA D (fl a Dv) + nA D G := by
      rw [nA, nA, nA, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun α _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => n2_sub_le (fl_memLp a hDv α i) (hGm α i)
    have h2 := nA_le (D := D) (P := fl a Dv) fun α i => fl_n2 a hDv α i
    have h3 : (m : ℝ) * d * (cA a * nA D Dv) = N * nA D Dv := by rw [hN]; ring
    rw [h3] at h2
    have h4 : N * nA D Dv ≤ N * KK := mul_le_mul_of_nonneg_left (by linarith) hN0
    linarith
  have hcomp {f : E d → ℝ} (hf : MemLp f 2 (om D)) := hT.memLp_comp h hf
  have hcompn {f : E d → ℝ} (hf : MemLp f 2 (om D)) := hT.n2_comp_le hh1 hKh hf
  have hEQ (η : Fin m → E d → ℝ) (hη : ∀ α, C1c W (η α)) :
      ∫ x in D.carrier, ∑ α, ∑ i, Z α i x * partialDeriv i (η α) x =
        ∫ x in D.carrier, ∑ α, g α x * η α x := by
    have h1 := heq η hη
    have hp (α i) : MemLp (partialDeriv i (η α)) 2 (om D) := (hη α).memLp_pd i _
    rw [← sub_eq_iff_eq_add, ← integral_sub (pair_integrable (fun α i => fl_memLp a hDv α i) hp)
      (pair_integrable hGm hp)] at h1
    rw [← h1]
    congr 1; ext x
    simp only [Z, sub_mul, Finset.sum_sub_distrib]
  -- Step A
  have stepA (η : Fin m → E d → ℝ) (hη : ∀ α, C1c W (η α)) :
      |∫ x in D.carrier, ∑ α, ∑ i, (Z α i (Θ h x) - Z α i x) * partialDeriv i (η α) x| ≤
        (C₁ + 6 * d * K * (N + 1)) * KK * h * nA D fun α i => partialDeriv i (η α) := by
    set y := nA D fun α i => partialDeriv i (η α) with hy
    have hy0 : 0 ≤ y := nA_nonneg _
    have hp (α i) : MemLp (partialDeriv i (η α)) 2 (om D) := (hη α).memLp_pd i _
    have hη' (α) : C1c W fun x => η α (Θ (-h) x) := hT.c1c (-h) hW (hη α)
    have e1 := hEQ η hη
    have e2 := hEQ _ hη'
    rw [hT.cov h _] at e2
    have hmm (α i) : MemLp (fun x => ∑ k, partialDeriv k (η α) x * Md k i x) 2 (om D) :=
      mat_memLp (fun k => hp α k) (fun k => (hMdc k i).aestronglyMeasurable) fun k x => hMd k i x
    have e3 : ∫ x in D.carrier, (∑ α, ∑ i, Z α i (Θ h x) *
          partialDeriv i (fun x => η α (Θ (-h) x)) (Θ h x)) * |(fderiv ℝ (Θ h) x).det| =
        (∫ x in D.carrier, ∑ α, ∑ i, Z α i (Θ h x) * partialDeriv i (η α) x) +
        ∫ x in D.carrier, ∑ α, ∑ i, Z α i (Θ h x) *
          ∑ k, partialDeriv k (η α) x * Md k i x := by
      rw [← integral_add (pair_integrable (fun α i => hcomp (hZ α i)) hp)
        (pair_integrable (fun α i => hcomp (hZ α i)) hmm)]
      congr 1; ext x
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hT.pd_comp _ (hη α).smooth, mul_assoc, ← mul_add]
      congr 1
      have hx : Θ (-h) (Θ h x) = x := hT.inv h x
      have hδ : partialDeriv i (η α) x = ∑ k, partialDeriv k (η α) x * δ k i := by simp [δ]
      rw [hx, Finset.sum_mul, hδ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Md, J', dt]; ring
    rw [e3] at e2
    have e4 : ∫ x in D.carrier, ∑ α, ∑ i, (Z α i (Θ h x) - Z α i x) * partialDeriv i (η α) x =
        (∫ x in D.carrier, ∑ α, g α x * (η α (Θ (-h) x) - η α x)) -
        ∫ x in D.carrier, ∑ α, ∑ i, Z α i (Θ h x) *
          ∑ k, partialDeriv k (η α) x * Md k i x := by
      have i1 : Integrable (fun x => ∑ α, g α x * η α (Θ (-h) x)) (om D) :=
        integrable_finsetSum _ fun α _ => imul (hg α) ((hη' α).memLp _)
      have i2 : Integrable (fun x => ∑ α, g α x * η α x) (om D) :=
        integrable_finsetSum _ fun α _ => imul (hg α) ((hη α).memLp _)
      have q1 : ∫ x in D.carrier, ∑ α, g α x * (η α (Θ (-h) x) - η α x) =
          (∫ x in D.carrier, ∑ α, g α x * η α (Θ (-h) x)) -
            ∫ x in D.carrier, ∑ α, g α x * η α x := by
        rw [← integral_sub i1 i2]
        congr 1; ext x
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun α _ => by ring
      have q2 : ∫ x in D.carrier, ∑ α, ∑ i, (Z α i (Θ h x) - Z α i x) * partialDeriv i (η α) x =
          (∫ x in D.carrier, ∑ α, ∑ i, Z α i (Θ h x) * partialDeriv i (η α) x) -
            ∫ x in D.carrier, ∑ α, ∑ i, Z α i x * partialDeriv i (η α) x := by
        rw [← integral_sub (pair_integrable (fun α i => hcomp (hZ α i)) hp)
          (pair_integrable hZ hp)]
        congr 1; ext x
        simp only [sub_mul, Finset.sum_sub_distrib]
      rw [q1, q2]; linarith
    rw [e4]
    refine (abs_sub _ _).trans ?_
    have b1 : |∫ x in D.carrier, ∑ α, g α x * (η α (Θ (-h) x) - η α x)| ≤ KK * (C₁ * h * y) := by
      have hdm (α) : MemLp (fun x => η α (Θ (-h) x) - η α x) 2 (om D) :=
        ((hη' α).memLp _).sub ((hη α).memLp _)
      rw [integral_finsetSum _ fun α _ => imul (hg α) (hdm α)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ α, |∫ x in D.carrier, g α x * (η α (Θ (-h) x) - η α x)| ≤
          n2 (om D) (g α) * (C₁ * h * y) := fun α => by
        refine (abs_integral_mul_le (hg α) (hdm α)).trans
          (mul_le_mul_of_nonneg_left ?_ (n2_nonneg _))
        have := hdiff _ _ (H1.of_smooth (D := D) (hη α).smooth) (-h) hh1' hKh'
        rw [abs_neg, abs_of_pos hh] at this
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact Finset.single_le_sum (f := fun α => ∑ i, n2 (om D) (partialDeriv i (η α)))
          (fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _) (Finset.mem_univ α)
      refine (Finset.sum_le_sum fun α _ => this α).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have b2 : |∫ x in D.carrier, ∑ α, ∑ i, Z α i (Θ h x) *
        ∑ k, partialDeriv k (η α) x * Md k i x| ≤
        (2 * ((N + 1) * KK)) * (d * (3 * (K * h)) * y) := by
      refine (pair_le (fun α i => hcomp (hZ α i)) hmm).trans (mul_le_mul ?_ ?_ (nA_nonneg _)
        (by positivity))
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left hZn zero_le_two)
        rw [nA, nA, Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hcompn (hZ α i)
      · rw [hy, nA, nA, Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ => ?_
        refine (Finset.sum_le_sum fun i _ => mat_n2 (fun k => hp α k) (by positivity)
          (fun k => (hMdc k i).aestronglyMeasurable) fun k x => hMd k i x).trans ?_
        simp [mul_assoc]
    refine (add_le_add b1 b2).trans (le_of_eq ?_)
    ring
  -- the gradient remainder
  let R (α : Fin m) (i : Fin d) (x : E d) := ∑ k, Dv α k (Θ h x) * (J k i x - δ k i)
  have hR (α i) : MemLp (R α i) 2 (om D) :=
    mat_memLp (fun k => hcomp (hDv α k))
      (fun k => ((hJc k i).sub continuous_const).aestronglyMeasurable) fun k x => hJ k i x
  have hRn : nA D R ≤ 2 * d * K * KK * h := by
    have h1 : nA D R ≤ ∑ α : Fin m, ∑ _i : Fin d, K * h * ∑ k, 2 * n2 (om D) (Dv α k) := by
      refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => ?_
      refine (mat_n2 (fun k => hcomp (hDv α k)) hKh0
        (fun k => ((hJc k i).sub continuous_const).aestronglyMeasurable)
        fun k x => hJ k i x).trans ?_
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hcompn (hDv α k)) hKh0
    refine h1.trans ?_
    have h2 : ∑ α : Fin m, ∑ _i : Fin d, K * h * ∑ k, 2 * n2 (om D) (Dv α k) =
        2 * d * K * h * nA D Dv := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nA,
        ← Finset.mul_sum]
      ring
    rw [h2]
    have : nA D Dv ≤ KK := by linarith
    calc 2 * d * K * h * nA D Dv ≤ 2 * d * K * h * KK :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  let Dδ (α : Fin m) (i : Fin d) (x : E d) := ∑ k, Dv α k (Θ h x) * J k i x - Dv α i x
  have hDδe (α i x) : Dδ α i x = Dv α i (Θ h x) - Dv α i x + R α i x := by
    have : Dv α i (Θ h x) = ∑ k, Dv α k (Θ h x) * δ k i := by simp [δ]
    simp only [Dδ, R, mul_sub, Finset.sum_sub_distrib]
    rw [← this]; ring
  let w (α : Fin m) (x : E d) := v α (Θ h x) - v α x
  have hw (α) : Approx D W (w α) (Dδ α) := (hT.approx_comp hW (hv α) hh1 hKh).sub (hv α)
  have hDδm (α i) : MemLp (Dδ α i) 2 (om D) := (hw α).h1.memD i
  have hGd (α i) : MemLp (fun x => G α i (Θ h x) - G α i x) 2 (om D) :=
    (hcomp (hGm α i)).sub (hGm α i)
  have hZd (α i) : MemLp (fun x => Z α i (Θ h x) - Z α i x) 2 (om D) :=
    (hcomp (hZ α i)).sub (hZ α i)
  -- Step B
  have stepB (η : Fin m → E d → ℝ) (hη : ∀ α, C1c W (η α)) :
      |∫ x in D.carrier, ∑ α, ∑ i, fl a Dδ α i x * partialDeriv i (η α) x| ≤
        C₂ * KK * h * nA D fun α i => partialDeriv i (η α) := by
    set y := nA D fun α i => partialDeriv i (η α) with hy
    have hy0 : 0 ≤ y := nA_nonneg _
    have hp (α i) : MemLp (partialDeriv i (η α)) 2 (om D) := (hη α).memLp_pd i _
    have e1 : ∫ x in D.carrier, ∑ α, ∑ i, fl a Dδ α i x * partialDeriv i (η α) x =
        (∫ x in D.carrier, ∑ α, ∑ i, (Z α i (Θ h x) - Z α i x) * partialDeriv i (η α) x) +
        (∫ x in D.carrier, ∑ α, ∑ i, (G α i (Θ h x) - G α i x) * partialDeriv i (η α) x) +
        ∫ x in D.carrier, ∑ α, ∑ i, fl a R α i x * partialDeriv i (η α) x := by
      have i12 : Integrable (fun x => (∑ α, ∑ i, (Z α i (Θ h x) - Z α i x) *
          partialDeriv i (η α) x) + ∑ α, ∑ i, (G α i (Θ h x) - G α i x) *
          partialDeriv i (η α) x) (om D) := (pair_integrable hZd hp).add (pair_integrable hGd hp)
      rw [← integral_add (pair_integrable hZd hp) (pair_integrable hGd hp),
        ← integral_add i12 (pair_integrable (fun α i => fl_memLp a hR α i) hp)]
      congr 1; ext x
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : fl a Dδ α i x = fl a Dv α i (Θ h x) - fl a Dv α i x + fl a R α i x := by
        simp only [fl, hDδe, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [this]; simp only [Z]; ring
    rw [e1]
    have b2 : |∫ x in D.carrier, ∑ α, ∑ i, (G α i (Θ h x) - G α i x) * partialDeriv i (η α) x| ≤
        (C₁ * h * KK) * y := by
      refine (pair_le hGd hp).trans (mul_le_mul_of_nonneg_right ?_ hy0)
      have : nA D (fun α i x => G α i (Θ h x) - G α i x) ≤ C₁ * h * ∑ α, nA D (DG α) := by
        rw [nA, Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ => ?_
        rw [nA, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have := hdiff _ _ (hG α i) h hh1 hKh
        rwa [abs_of_pos hh] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have b3 : |∫ x in D.carrier, ∑ α, ∑ i, fl a R α i x * partialDeriv i (η α) x| ≤
        (N * (2 * d * K * KK * h)) * y := by
      refine (pair_le (fun α i => fl_memLp a hR α i) hp).trans (mul_le_mul_of_nonneg_right ?_ hy0)
      refine (nA_le fun α i => fl_n2 a hR α i).trans ?_
      have : (m : ℝ) * d * (cA a * nA D R) = N * nA D R := by rw [hN]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hRn hN0
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (stepA η hη) b2)) b3).trans (le_of_eq ?_))
    rw [hC₂]; ring
  -- Step C: insert the difference itself
  have stepC : ∫ x in D.carrier, ∑ α, ∑ i, fl a Dδ α i x * Dδ α i x ≤
      C₂ * KK * h * nA D Dδ := by
    choose η hη _ hη1 using hw
    have l1 : Tendsto (fun n => ∫ x in D.carrier, ∑ α, ∑ i,
        fl a Dδ α i x * partialDeriv i (η α n) x) atTop
        (𝓝 (∫ x in D.carrier, ∑ α, ∑ i, fl a Dδ α i x * Dδ α i x)) := by
      have hf (α i) := fl_memLp a hDδm α i
      rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
        imul (hf α i) (hDδm α i)]
      refine (tendsto_finsetSum Finset.univ fun α _ => ?_).congr fun n => (integral_finsetSum _
        fun α _ => integrable_finsetSum _ fun i _ => imul (hf α i) ((hη1 α i).mem n)).symm
      rw [integral_finsetSum _ fun i _ => imul (hf α i) (hDδm α i)]
      refine (tendsto_finsetSum Finset.univ fun i _ => ?_).congr fun n => (integral_finsetSum _
        fun i _ => imul (hf α i) ((hη1 α i).mem n)).symm
      exact (L2Lim.const (hf α i)).integral_mul (hη1 α i)
    have l2 : Tendsto (fun n => C₂ * KK * h * nA D fun α i => partialDeriv i (η α n)) atTop
        (𝓝 (C₂ * KK * h * nA D Dδ)) :=
      (tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun i _ => (hη1 α i).n2).const_mul _
    exact le_of_tendsto_of_tendsto' l1 l2 fun n =>
      (le_abs_self _).trans (stepB (fun α => η α n) fun α => hη α n)
  -- Step D: coercivity
  have stepD : nA D Dδ ≤ C₃ * KK * h := by
    set y := nA D Dδ with hy
    have hy0 : 0 ≤ y := nA_nonneg _
    have h1 := coer w Dδ hw
    have h2 : ∑ α, n2 (om D) (w α) ^ 2 ≤ (C₁ * KK * h) ^ 2 := by
      have hwn (α) : n2 (om D) (w α) ≤ C₁ * h * ∑ k, n2 (om D) (Dv α k) := by
        have := hdiff _ _ (hv α).h1 h hh1 hKh
        rwa [abs_of_pos hh] at this
      refine (Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => n2_nonneg _).trans ?_
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => n2_nonneg _) ?_ 2
      refine (Finset.sum_le_sum fun α _ => hwn α).trans ?_
      rw [← Finset.mul_sum]
      change C₁ * h * nA D Dv ≤ _
      calc C₁ * h * nA D Dv ≤ C₁ * h * KK := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    have h3 : y ^ 2 ≤ m * d * ∑ α, ∑ i, n2 (om D) (Dδ α i) ^ 2 := by
      rw [hy, nA]
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [Finset.card_univ, Fintype.card_fin, mul_assoc, Finset.mul_sum (a := (d : ℝ))]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by positivity)
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
    have h4 : c₀ * ∑ α, ∑ i, n2 (om D) (Dδ α i) ^ 2 ≤ C₂ * KK * h * y + C₀ * (C₁ * KK * h) ^ 2 :=
      h1.trans (add_le_add stepC (mul_le_mul_of_nonneg_left h2 hC₀))
    have h5 : y ^ 2 ≤ m * d / c₀ * C₂ * KK * h * y + (√(m * d * C₀ / c₀) * C₁ * KK * h) ^ 2 := by
      have e : (√(m * d * C₀ / c₀) * C₁ * KK * h) ^ 2 = m * d * C₀ / c₀ * (C₁ * KK * h) ^ 2 := by
        rw [mul_assoc, mul_assoc, mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc C₁]
      rw [e]
      have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ m * d / c₀ by positivity)
      refine h3.trans ((le_of_eq ?_).trans (h6.trans (le_of_eq ?_)))
      · field_simp
      · field_simp
    refine (quad_le (by positivity) h5 (by positivity)).trans (le_of_eq ?_)
    rw [hC₃]; ring
  intro α i
  have e : (fun x => Dv α i (Θ h x) - Dv α i x) = fun x => Dδ α i x - R α i x := by
    ext x; rw [hDδe]; ring
  rw [e]
  refine (n2_sub_le (hDδm α i) (hR α i)).trans ?_
  refine (add_le_add ((n2_le_nA Dδ α i).trans stepD) ((n2_le_nA R α i).trans hRn)).trans
    (le_of_eq ?_)
  ring

/-- second partial derivatives commute -/
private lemma pd_comm {ψ : E d → ℝ} (h : ContDiff ℝ 2 ψ) (i j : Fin d) :
    partialDeriv i (partialDeriv j ψ) = partialDeriv j (partialDeriv i ψ) := by
  ext x
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have e (k l : Fin d) : partialDeriv k (partialDeriv l ψ) x =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    change fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single l 1)) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- a smooth cutoff equal to `1` near the closure of the domain -/
private lemma exists_cut (D : C2Domain d) : ∃ χ : E d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∃ U, IsOpen U ∧ closure D.carrier ⊆ U ∧ ∀ x ∈ U, χ x = 1 := by
  obtain ⟨r, hr⟩ := D.isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : E d) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x => ⟨b.nonneg, b.le_one⟩,
    Metric.ball 0 (|r| + 1), Metric.isOpen_ball, ?_, fun x hx =>
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)⟩
  refine (closure_minimal hr Metric.isClosed_closedBall).trans fun x hx => ?_
  rw [Metric.mem_closedBall] at hx
  rw [Metric.mem_ball]
  linarith [le_abs_self r]

/-- strongly elliptic systems with a coercive form: data of the regularity theorem -/
private structure EllForm (D : C2Domain d) (m : ℕ) (a : Fin m → Fin d → Fin m → Fin d → ℝ)
    (W : Set (E d)) (c₀ C₀ : ℝ) : Prop where
  pos : 0 < c₀
  nonneg : 0 ≤ C₀
  W_eq : W = univ ∨ W = D.carrier
  coer : ∀ (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ),
    (∀ α, Approx D W (w α) (Dw α)) → c₀ * ∑ α, ∑ i, n2 (om D) (Dw α i) ^ 2 ≤
      (∫ x in D.carrier, ∑ α, ∑ i, fl a Dw α i x * Dw α i x) + C₀ * ∑ α, n2 (om D) (w α) ^ 2
  LH : ∀ (q : Fin m → ℝ) (p : Fin d → ℝ), c₀ * (∑ α, q α ^ 2) * (∑ i, p i ^ 2) ≤
    ∑ α, ∑ i, ∑ β, ∑ j, a α i β j * (q α * p i) * (q β * p j)

/-- the weak equation `∫ a ∂v · ∂η = ∫ g η + ∫ G · ∂η` for test functions `C¹_c(W)` -/
private def WeakEq (D : C2Domain d) (a : Fin m → Fin d → Fin m → Fin d → ℝ) (W : Set (E d))
    (Dv : Fin m → Fin d → E d → ℝ) (g : Fin m → E d → ℝ) (G : Fin m → Fin d → E d → ℝ) : Prop :=
  ∀ η : Fin m → E d → ℝ, (∀ α, C1c W (η α)) →
    ∫ x in D.carrier, ∑ α, ∑ i, fl a Dv α i x * partialDeriv i (η α) x =
      (∫ x in D.carrier, ∑ α, g α x * η α x) +
        ∫ x in D.carrier, ∑ α, ∑ i, G α i x * partialDeriv i (η α) x

/-- total size of the data in the regularity theorem -/
private noncomputable def nD (D : C2Domain d) (Dv : Fin m → Fin d → E d → ℝ) (g : Fin m → E d → ℝ)
    (G : Fin m → Fin d → E d → ℝ) (DG : Fin m → Fin d → Fin d → E d → ℝ) : ℝ :=
  nA D Dv + ∑ α, n2 (om D) (g α) + nA D G + ∑ α, nA D (DG α)

/-- weak derivative of the gradient of a solution along one admissible field -/
private lemma field_deriv {a : Fin m → Fin d → Fin m → Fin d → ℝ} {W : Set (E d)} {c₀ C₀ : ℝ}
    (hE : EllForm D m a W c₀ C₀) {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i))
    (hXc : ∀ i, HasCompactSupport (X i)) {b : E d → ℝ} (hb : Continuous b)
    (hXb : ∀ x, dotρ D X x = b x * D.ρ x) :
    ∃ C, 0 ≤ C ∧ ∀ (v : Fin m → E d → ℝ) (Dv : Fin m → Fin d → E d → ℝ)
      (g : Fin m → E d → ℝ) (G : Fin m → Fin d → E d → ℝ) (DG : Fin m → Fin d → Fin d → E d → ℝ),
      (∀ α, Approx D W (v α) (Dv α)) → (∀ α, MemLp (g α) 2 (om D)) →
      (∀ α i, H1 D (G α i) (DG α i)) → WeakEq D a W Dv g G →
      ∀ α i, ∃ T, MemLp T 2 (om D) ∧ n2 (om D) T ≤ C * nD D Dv g G DG ∧
        ∀ ψ, C1c D.carrier ψ →
          ∫ x in D.carrier, Dv α i x * divF X ψ x = -∫ x in D.carrier, T x * ψ x := by
  obtain ⟨Θ, K, hT⟩ := exists_flow hX hXc hb hXb
  obtain ⟨C, h₀, hC, hh₀, H⟩ := diff_grad hT hX a hE.W_eq hE.pos hE.nonneg hE.coer
  refine ⟨C, hC, fun v Dv g G DG hv hg hG heq α i => ?_⟩
  refine hT.weak_of_bound hX ((hv α).h1.memD i) (h₀ := h₀) ?_ hh₀ fun h hh hle =>
    H v Dv g G DG hv hg hG heq h hh hle α i
  have k2 : 0 ≤ ∑ α, n2 (om D) (g α) := Finset.sum_nonneg fun _ _ => n2_nonneg _
  have k4 : 0 ≤ ∑ α, nA D (DG α) := Finset.sum_nonneg fun _ _ => nA_nonneg _
  have := nA_nonneg (D := D) Dv
  have := nA_nonneg (D := D) G
  unfold nD
  positivity

/-- **`H²` regularity up to the boundary.** -/
private lemma H2reg {a : Fin m → Fin d → Fin m → Fin d → ℝ} {W : Set (E d)} {c₀ C₀ : ℝ}
    (hE : EllForm D m a W c₀ C₀) :
    ∃ C, 0 ≤ C ∧ ∀ (v : Fin m → E d → ℝ) (Dv : Fin m → Fin d → E d → ℝ)
      (g : Fin m → E d → ℝ) (G : Fin m → Fin d → E d → ℝ) (DG : Fin m → Fin d → Fin d → E d → ℝ),
      (∀ α, Approx D W (v α) (Dv α)) → (∀ α, MemLp (g α) 2 (om D)) →
      (∀ α i, H1 D (G α i) (DG α i)) → WeakEq D a W Dv g G →
      ∃ D2v : Fin m → Fin d → Fin d → E d → ℝ, (∀ α i, H1 D (Dv α i) (D2v α i)) ∧
        ∀ α i j, n2 (om D) (D2v α i j) ≤ C * nD D Dv g G DG := by
  obtain ⟨χ, hχ, hχc, -, U, hU, hUD, hχU⟩ := exists_cut D
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hpk (k : Fin d) : ContDiff ℝ 1 (partialDeriv k D.ρ) :=
    (D.contDiff_ρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hρ := rho_C1 D
  -- on the domain the cutoff is invisible
  have hloc {f g : E d → ℝ} (hfg : ∀ x ∈ U, f x = g x) {x : E d} (hx : x ∈ D.carrier) (i : Fin d) :
      partialDeriv i f x = partialDeriv i g x := by
    have : f =ᶠ[𝓝 x] g := by
      filter_upwards [hU.mem_nhds (hUD (subset_closure hx))] with y hy using hfg y hy
    rw [partialDeriv, partialDeriv, this.fderiv_eq]
  -- the fields `ρ eⱼ`
  let X₁ (j k : Fin d) (x : E d) : ℝ := (if k = j then 1 else 0) * (χ x * D.ρ x)
  have hX₁ (j k) : ContDiff ℝ 1 (X₁ j k) := contDiff_const.mul (hχ1.mul hρ)
  have hX₁c (j k) : HasCompactSupport (X₁ j k) := (hχc.mul_right (f' := D.ρ)).mul_left
  have hX₁b (j x) : dotρ D (X₁ j) x = χ x * partialDeriv j D.ρ x * D.ρ x := by
    simp [dotρ, X₁]; ring
  have hX₁d (j) {ψ : E d → ℝ} (hψ : C1c D.carrier ψ) {x : E d} (hx : x ∈ D.carrier) :
      divF (X₁ j) ψ x = partialDeriv j (fun y => ψ y * D.ρ y) x := by
    rw [pd_mul hψ.smooth hρ, divF, Finset.sum_eq_single j]
    · have e : partialDeriv j (X₁ j j) x = partialDeriv j D.ρ x :=
        hloc (fun y hy => by simp [X₁, hχU y hy]) hx j
      rw [e]; simp [X₁, hχU x (hUD (subset_closure hx))]
    · intro k _ hk
      have e : partialDeriv k (X₁ j k) x = partialDeriv k (fun _ => (0 : ℝ)) x :=
        hloc (fun y _ => by simp [X₁, hk]) hx k
      rw [e]; simp [X₁, hk, partialDeriv]
    · simp
  -- the fields `∂ₖρ e_l - ∂_lρ eₖ`
  let X₂ (k l i : Fin d) (x : E d) : ℝ := χ x * (partialDeriv k D.ρ x * (if i = l then 1 else 0) -
    partialDeriv l D.ρ x * (if i = k then 1 else 0))
  have hX₂ (k l i) : ContDiff ℝ 1 (X₂ k l i) :=
    hχ1.mul (((hpk k).mul contDiff_const).sub ((hpk l).mul contDiff_const))
  have hX₂c (k l i) : HasCompactSupport (X₂ k l i) := hχc.mul_right
  have hX₂b (k l x) : dotρ D (X₂ k l) x = 0 * D.ρ x := by
    have e1 : ∑ i, χ x * (partialDeriv k D.ρ x * (if i = l then 1 else 0)) *
        partialDeriv i D.ρ x = χ x * partialDeriv k D.ρ x * partialDeriv l D.ρ x := by simp
    have e2 : ∑ i, χ x * (partialDeriv l D.ρ x * (if i = k then 1 else 0)) *
        partialDeriv i D.ρ x = χ x * partialDeriv l D.ρ x * partialDeriv k D.ρ x := by simp
    simp only [dotρ, X₂, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [e1, e2]; ring
  have hX₂d (k l) {ψ : E d → ℝ} (hψ : C1c D.carrier ψ) {x : E d} (hx : x ∈ D.carrier) :
      divF (X₂ k l) ψ x = partialDeriv l (fun y => ψ y * partialDeriv k D.ρ y) x -
        partialDeriv k (fun y => ψ y * partialDeriv l D.ρ y) x := by
    have e (i) : partialDeriv i (X₂ k l i) x = partialDeriv i (partialDeriv k D.ρ) x *
        (if i = l then 1 else 0) - partialDeriv i (partialDeriv l D.ρ) x *
        (if i = k then 1 else 0) := by
      have e1 : partialDeriv i (X₂ k l i) x = partialDeriv i (fun x =>
          (if i = l then (1 : ℝ) else 0) * partialDeriv k D.ρ x +
          -(if i = k then (1 : ℝ) else 0) * partialDeriv l D.ρ x) x :=
        hloc (fun y hy => by simp only [X₂, hχU y hy]; ring) hx i
      rw [e1, pd_add (contDiff_const.mul (hpk k)) (contDiff_const.mul (hpk l)),
        pd_const_mul (hpk k), pd_const_mul (hpk l)]
      ring
    rw [pd_mul hψ.smooth (hpk k), pd_mul hψ.smooth (hpk l), divF]
    have e2 (i) : partialDeriv i ψ x * X₂ k l i x + ψ x * partialDeriv i (X₂ k l i) x =
        (partialDeriv i ψ x * partialDeriv k D.ρ x + ψ x * partialDeriv i (partialDeriv k D.ρ) x) *
          (if i = l then 1 else 0) -
        (partialDeriv i ψ x * partialDeriv l D.ρ x + ψ x * partialDeriv i (partialDeriv l D.ρ) x) *
          (if i = k then 1 else 0) := by
      rw [e]; simp only [X₂, hχU x (hUD (subset_closure hx))]; ring
    simp only [e2, Finset.sum_sub_distrib]
    simp
  choose C₁ hC₁ F₁ using fun j => field_deriv hE (hX₁ j) (hX₁c j)
    (b := fun x => χ x * partialDeriv j D.ρ x) (hχ1.continuous.mul (hpk j).continuous) (hX₁b j)
  choose C₂ hC₂ F₂ using fun k l => field_deriv hE (hX₂ k l) (hX₂c k l) continuous_const (hX₂b k l)
  obtain ⟨C, hC, hrec⟩ := recover D hE.pos hE.LH
  set S₁ : ℝ := ∑ _α : Fin m, ∑ _i : Fin d, ∑ j, C₁ j with hS₁
  set S₂ : ℝ := ∑ _α : Fin m, ∑ _i : Fin d, ∑ k, ∑ l, C₂ k l with hS₂
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun j _ => hC₁ j
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hC₂ k l
  refine ⟨C * (S₁ + S₂ + 1), by positivity, fun v Dv g G DG hv hg hG heq => ?_⟩
  choose T hTm hTn hT using fun α i j => F₁ j v Dv g G DG hv hg hG heq α i
  choose S hSm hSn hS using fun α i k l => F₂ k l v Dv g G DG hv hg hG heq α i
  have hDv (α i) : MemLp (Dv α i) 2 (om D) := (hv α).h1.memD i
  have hWD : D.carrier ⊆ W := by rcases hE.W_eq with h | h <;> simp [h]
  set q : Fin m → E d → ℝ := fun α x => g α x - ∑ i, DG α i i x with hq
  have hqm (α) : MemLp (q α) 2 (om D) :=
    (hg α).sub (memLp_finsetSum _ fun i _ => (hG α i).memD i)
  obtain ⟨H, hH, hHn⟩ := hrec Dv T S q hDv hTm hSm hqm
    (fun α i j ψ hψ => by
      rw [← hT α i j ψ hψ]
      exact setIntegral_congr_fun D.isOpen.measurableSet fun x hx => by
        simp only [hX₁d j hψ hx])
    (fun α i k l ψ hψ => by
      rw [← hS α i k l ψ hψ]
      exact setIntegral_congr_fun D.isOpen.measurableSet fun x hx => by
        simp only [hX₂d k l hψ hx])
    (fun α i j ψ hψ => by
      have h1 := (hv α).h1.weak i _ (test_pd hψ j)
      have h2 := (hv α).h1.weak j _ (test_pd hψ i)
      have h3 := pd_comm (hψ.1.of_le (by simp)) i j
      rw [h3] at h1
      linarith)
    (fun α ψ hψ => by
      have hψ' := C1c.of_test hψ
      have hz : C1c W fun _ : E d => (0 : ℝ) :=
        ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
      have h1 := heq (fun β => if β = α then ψ else fun _ => 0) fun β => by
        split_ifs with h
        · exact hψ'.mono hWD
        · exact hz
      have hp0 (i : Fin d) : partialDeriv i (fun _ : E d => (0 : ℝ)) = fun _ => 0 := by
        ext x; simp [partialDeriv]
      have r1 (P : Fin m → Fin d → E d → ℝ) (x : E d) : ∑ β, ∑ i, P β i x *
          partialDeriv i (if β = α then ψ else fun _ => 0) x =
          ∑ i, P α i x * partialDeriv i ψ x := by
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβ; simp [hβ, hp0]
        · simp
      have r2 (x : E d) : ∑ β, g β x * (if β = α then ψ else fun _ => 0) x = g α x * ψ x := by
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβ; simp [hβ]
        · simp
      simp only [r1, r2] at h1
      have h2 : ∫ x in D.carrier, ∑ i, G α i x * partialDeriv i ψ x =
          -∫ x in D.carrier, (∑ i, DG α i i x) * ψ x := by
        rw [integral_finsetSum _ fun i _ => imul (hG α i).mem (hψ'.memLp_pd i _)]
        simp only [Finset.sum_mul]
        rw [integral_finsetSum _ fun i _ => imul ((hG α i).memD i) (hψ'.memLp _),
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => (hG α i).weak i ψ hψ
      change ∫ x in D.carrier, ∑ i, fl a Dv α i x * partialDeriv i ψ x = _
      rw [h1, h2, ← sub_eq_add_neg, ← integral_sub (imul (hg α) (hψ'.memLp _))
        (imul (memLp_finsetSum _ fun i _ => (hG α i).memD i) (hψ'.memLp _))]
      congr 1; ext x; simp only [hq]; ring)
  refine ⟨H, fun α i => ⟨hDv α i, fun j => (hH α i j).1, fun j => (hH α i j).2⟩, fun α i j => ?_⟩
  refine (hHn α i j).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have t1 : ∑ α, ∑ i, ∑ j, n2 (om D) (T α i j) ≤ S₁ * nD D Dv g G DG := by
    rw [hS₁]; simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      hTn α i j
  have t2 : ∑ α, ∑ i, ∑ k, ∑ l, n2 (om D) (S α i k l) ≤ S₂ * nD D Dv g G DG := by
    rw [hS₂]; simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum fun l _ => hSn α i k l
  have t3 : ∑ α, n2 (om D) (q α) ≤ nD D Dv g G DG := by
    have : ∑ α, n2 (om D) (q α) ≤ ∑ α, n2 (om D) (g α) + ∑ α, nA D (DG α) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun α _ => ?_
      refine (n2_sub_le (hg α) (memLp_finsetSum _ fun i _ => (hG α i).memD i)).trans ?_
      refine add_le_add le_rfl ((n2_sum_le _ fun i _ => (hG α i).memD i).trans ?_)
      exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (f := fun j => n2 (om D) (DG α i j)) (fun _ _ => n2_nonneg _) (Finset.mem_univ i)
    have h1 := nA_nonneg (D := D) Dv
    have h2 := nA_nonneg (D := D) G
    unfold nD; linarith
  linarith

end EllipticPart

/-! ### The surface measure

A covering argument bounds the integral of `F ≥ 0` over the surface by the integral of the
divergence of `F N` over `Ω`. -/

section SurfacePart

open MeasureTheory Set Filter Metric
variable {d : ℕ} {D : C2Domain d}

/-- The boundary is compact. -/
private lemma sm_K_compact (D : C2Domain d) : IsCompact (frontier D.carrier) :=
  D.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- The defining function vanishes on the boundary. -/
private lemma sm_rho_zero {y : E d} (hy : y ∈ frontier D.carrier) : D.ρ y = 0 := by
  have h := D.carrier_eq
  rw [h] at hy
  exact frontier_lt_subset_eq (rho_C1 D).continuous continuous_const hy

/-- A continuous function is uniformly continuous at the points of the boundary. -/
private lemma sm_unif {F : Type*} [PseudoMetricSpace F] {f : E d → F} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y ∈ frontier D.carrier, ∀ x, dist x y < δ →
      dist (f x) (f y) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp
    ((sm_K_compact D).uniformContinuousAt_of_continuousAt f (fun _ _ => hf.continuousAt)
      (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun y hy x hx => ?_⟩
  rw [dist_comm] at hx ⊢
  exact h hx hy

/-- Uniform first-order expansion of the defining function at the boundary. -/
private lemma sm_expand {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ frontier D.carrier, ∀ x, dist x y < δ →
    |D.ρ x - fderiv ℝ D.ρ y (x - y)| ≤ ε * ‖x - y‖ := by
  obtain ⟨δ, hδ, h⟩ := sm_unif (D := D) ((rho_C1 D).continuous_fderiv one_ne_zero) hε
  refine ⟨δ, hδ, fun y hy x hx => ?_⟩
  have := (convex_ball y δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := D.ρ)
    (φ := fderiv ℝ D.ρ y) (C := ε) (fun z _ => (rho_C1 D).differentiable one_ne_zero z)
    (fun z hz => by rw [← dist_eq_norm]; exact (h y hy z hz).le) (mem_ball_self hδ) hx
  simpa [sm_rho_zero hy, Real.norm_eq_abs] using this

/-- A bounded choice of vectors `v` with `Dρ(y) v = 1` on the boundary. -/
private lemma sm_dir (D : C2Domain d) : ∃ M > 0, ∀ y ∈ frontier D.carrier,
    ‖fderiv ℝ D.ρ y‖ ≤ M ∧ ∃ v : E d, ‖v‖ ≤ M ∧ fderiv ℝ D.ρ y v = 1 := by
  have hc : Continuous (fderiv ℝ D.ρ) := (rho_C1 D).continuous_fderiv one_ne_zero
  obtain ⟨m, hm, hm'⟩ := (sm_K_compact D).exists_forall_le' hc.norm.continuousOn (a := 0)
    fun y hy => norm_pos_iff.mpr (D.fderiv_ne_zero y (sm_rho_zero hy))
  obtain ⟨M, hM⟩ := (sm_K_compact D).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M (1 / m), lt_max_of_lt_right (by positivity), fun y hy =>
    ⟨(hM y hy).trans (le_max_left _ _), ?_⟩⟩
  have hg : ‖gradient D.ρ y‖ = ‖fderiv ℝ D.ρ y‖ := by simp [gradient]
  have hp : 0 < ‖gradient D.ρ y‖ := by rw [hg]; exact hm.trans_le (hm' y hy)
  refine ⟨(‖gradient D.ρ y‖ ^ 2)⁻¹ • gradient D.ρ y, le_max_of_le_right ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_pow, norm_norm, one_div, hg]
    rw [hg] at hp
    rw [show (‖fderiv ℝ D.ρ y‖ ^ 2)⁻¹ * ‖fderiv ℝ D.ρ y‖ = ‖fderiv ℝ D.ρ y‖⁻¹ by field_simp]
    exact inv_anti₀ hm (hm' y hy)
  · have : fderiv ℝ D.ρ y (gradient D.ρ y) = ‖gradient D.ρ y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact InnerProductSpace.toDual_symm_apply.symm
    rw [map_smul, this, smul_eq_mul, inv_mul_cancel₀ (by positivity)]

/-- The profile derivative is bounded away from zero on some interval. -/
private lemma sm_theta : ∃ s₀ ∈ Icc (-2 : ℝ) (-1), ∃ c > 0, ∃ τ > 0, ∀ s, |s - s₀| < τ →
    c < -deriv θ s := by
  obtain ⟨s₀, hs, h⟩ := exists_deriv_eq_slope θ (show (-2 : ℝ) < -1 by norm_num)
    θ_smooth.continuous.continuousOn (θ_smooth.differentiable one_ne_zero).differentiableOn
  rw [θ_one le_rfl, θ_zero le_rfl] at h
  refine ⟨s₀, Ioo_subset_Icc_self hs, 1 / 2, by norm_num, ?_⟩
  obtain ⟨τ, hτ, h'⟩ := Metric.continuous_iff.mp
    (θ_smooth.continuous_deriv le_rfl) s₀ (1 / 2) (by norm_num)
  refine ⟨τ, hτ, fun s hs => ?_⟩
  have := h' s hs
  rw [h, Real.dist_eq, abs_lt] at this
  norm_num at this
  linarith [this.2]

/-- Near each boundary point some ball of radius `κ/n` carries layer density at least `n c`. -/
private lemma sm_ball {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    (hN1 : ∀ x ∈ frontier D.carrier, 0 < dotρ D N x) :
    ∃ c > 0, ∃ κ > 0, ∃ R > 0, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → ∀ y ∈ frontier D.carrier,
      ∃ p, ball p (κ / n) ⊆ ball y (R / n) ∩ D.carrier ∧
        ∀ x ∈ ball p (κ / n), n * c ≤ lay D n x * dotρ D N x := by
  obtain ⟨M, hM, hdir⟩ := sm_dir D
  obtain ⟨s₀, hs₀, c₁, hc₁, τ, hτ, hθ⟩ := sm_theta
  obtain ⟨c₂, hc₂, hdot⟩ := (sm_K_compact D).exists_forall_le' (dotρ_cont D hN).continuousOn hN1
  obtain ⟨δ₁, hδ₁, h₁⟩ := sm_unif (D := D) (dotρ_cont D hN) (half_pos hc₂)
  set κ := τ / (4 * M) with hκ
  have hκ0 : 0 < κ := by positivity
  set R := 2 * M + κ with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨δ₂, hδ₂, h₂⟩ := sm_expand (D := D) (ε := τ / (4 * R)) (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (R / min δ₁ δ₂)
  refine ⟨c₁ * (c₂ / 2), by positivity, κ, hκ0, R, hR0, n₀, fun n hn hn0 y hy => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hRn : R / n < min δ₁ δ₂ := by
    have h3 : R / min δ₁ δ₂ < n := hn₀.trans_le (by exact_mod_cast hn)
    rwa [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hn'] at h3
  obtain ⟨hL, v, hv, hLv⟩ := hdir y hy
  have hsv : ‖(s₀ / n) • v‖ ≤ 2 * M / n := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn', div_mul_eq_mul_div]
    gcongr
    rw [abs_le]
    exact ⟨hs₀.1, by linarith [hs₀.2]⟩
  -- the ball lies near `y`
  have hsub : ∀ x ∈ ball (y + (s₀ / n) • v) (κ / n), dist x y < R / n := by
    intro x hx
    calc dist x y ≤ dist x (y + (s₀ / n) • v) + dist (y + (s₀ / n) • v) y := dist_triangle _ _ _
      _ < κ / n + 2 * M / n := add_lt_add_of_lt_of_le hx (by simpa using hsv)
      _ = R / n := by rw [hR]; ring
  -- there `n ρ` is close to `s₀`
  have hρ : ∀ x ∈ ball (y + (s₀ / n) • v) (κ / n), |n * D.ρ x - s₀| < τ := by
    intro x hx
    have h3 := h₂ y hy x ((hsub x hx).trans (hRn.trans_le (min_le_right _ _)))
    have h4 : ‖x - y‖ < R / n := by rw [← dist_eq_norm]; exact hsub x hx
    have h5 : fderiv ℝ D.ρ y (x - y) = s₀ / n + fderiv ℝ D.ρ y (x - (y + (s₀ / n) • v)) := by
      rw [← sub_sub, map_sub _ (x - y), map_smul, hLv]; simp
    have h6 : |fderiv ℝ D.ρ y (x - (y + (s₀ / n) • v))| ≤ M * (κ / n) := by
      refine ((fderiv ℝ D.ρ y).le_opNorm _).trans ?_
      gcongr
      rw [← dist_eq_norm]; exact hx.le
    have h7 : |D.ρ x - fderiv ℝ D.ρ y (x - y)| ≤ τ / (4 * R) * (R / n) :=
      h3.trans (by gcongr)
    have h8 : n * D.ρ x - s₀ = n * (D.ρ x - fderiv ℝ D.ρ y (x - y) +
        fderiv ℝ D.ρ y (x - (y + (s₀ / n) • v))) := by rw [h5]; field_simp; ring
    rw [h8, abs_mul, abs_of_pos hn']
    calc n * |D.ρ x - fderiv ℝ D.ρ y (x - y) + fderiv ℝ D.ρ y (x - (y + (s₀ / n) • v))|
        ≤ n * (τ / (4 * R) * (R / n) + M * (κ / n)) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add h7 h6)
      _ = τ / 2 := by rw [hκ]; field_simp; ring
      _ < τ := half_lt_self hτ
  refine ⟨y + (s₀ / n) • v, fun x hx => ⟨hsub x hx, ?_⟩, fun x hx => ?_⟩
  · rw [D.carrier_eq]
    change D.ρ x < 0
    by_contra! h
    have h3 := hθ _ (hρ x hx)
    rw [θ'_eq_zero_of_gt (by have : 0 ≤ (n : ℝ) * D.ρ x := by positivity
                             linarith)] at h3
    linarith
  · have h3 := hθ _ (hρ x hx)
    have h4 := h₁ y hy x ((hsub x hx).trans (hRn.trans_le (min_le_left _ _)))
    rw [Real.dist_eq, abs_lt] at h4
    have h5 : c₂ / 2 ≤ dotρ D N x := by linarith [hdot y hy, h4.1]
    have h6 : n * c₁ ≤ lay D n x := by rw [lay, ← mul_neg]; gcongr
    calc n * (c₁ * (c₂ / 2)) = n * c₁ * (c₂ / 2) := by ring
      _ ≤ _ := mul_le_mul h6 h5 (by positivity) (lay_nonneg _ _)

/-- The layer measures `L_{n+1} (N · ∇ρ) dx` on the domain. -/
private noncomputable def layM (D : C2Domain d) (N : Fin d → E d → ℝ) (n : ℕ) : Measure (E d) :=
  (volume.restrict D.carrier).withDensity
    fun x => ENNReal.ofReal (lay D (n + 1) x * dotρ D N x)

/-- Lower bound for the layer mass of small balls centred on the boundary. -/
private lemma sm_mass (hd : 2 ≤ d) {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    (hN1 : ∀ x ∈ frontier D.carrier, 0 < dotρ D N x) :
    ∃ c : ℝ≥0, 0 < c ∧ ∃ R : ℝ≥0, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ y ∈ frontier D.carrier,
      ((c * (1 / ((n : ℝ≥0) + 1)) ^ (d - 1) : ℝ≥0) : ℝ≥0∞) ≤
        layM D N n (ball y (R / ((n : ℝ≥0) + 1) : ℝ≥0)) := by
  obtain ⟨c, hc, κ, hκ, R, hR, n₀, h⟩ := sm_ball hN hN1
  lift c to ℝ≥0 using hc.le
  lift κ to ℝ≥0 using hκ.le
  lift R to ℝ≥0 using hR.le
  have hv0 : volume (ball (0 : E d) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hvt : volume (ball (0 : E d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ≥0∞) = volume (ball (0 : E d) 1) :=
    ⟨_, ENNReal.coe_toNNReal hvt⟩
  have hv' : 0 < v := by
    rw [pos_iff_ne_zero]; rintro rfl; exact hv0 (by simpa using hv.symm)
  refine ⟨c * κ ^ d * v, by have : 0 < c := by exact_mod_cast hc
                            have : 0 < κ := by exact_mod_cast hκ
                            positivity, R, by exact_mod_cast hR, ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn y hy
  obtain ⟨p, hp, hp'⟩ := h (n + 1) (by omega) (by omega) y hy
  have hpd : ball p (κ / (n + 1 : ℕ)) ⊆ D.carrier := fun x hx => (hp hx).2
  have hpb : ball p (κ / (n + 1 : ℕ)) ⊆ ball y (R / ((n : ℝ≥0) + 1) : ℝ≥0) := fun x hx => by
    simpa using (hp hx).1
  refine le_trans ?_ (measure_mono hpb)
  have hn' : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [layM, withDensity_apply _ measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    inter_eq_self_of_subset_left hpd]
  refine le_trans ?_ (setLIntegral_mono' (f := fun _ => ENNReal.ofReal ((n + 1 : ℕ) * c))
    measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal (hp' x hx))
  rw [setLIntegral_const, Measure.addHaar_ball_of_pos _ _ (by positivity), ← hv,
    finrank_euclideanSpace_fin]
  have e1 : ENNReal.ofReal ((n + 1 : ℕ) * c) = (((n : ℝ≥0) + 1) * c : ℝ≥0) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  have e2 : ENNReal.ofReal ((κ / (n + 1 : ℕ) : ℝ) ^ d) = ((κ / ((n : ℝ≥0) + 1)) ^ d : ℝ≥0) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  rw [e1, e2, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  apply le_of_eq
  rw [Nat.add_sub_cancel, div_pow, div_pow, one_pow, pow_succ ((n : ℝ≥0) + 1)]
  field_simp

/-- Comparison of the surface measure of a set with the layer measures of a neighbourhood. -/
private lemma sm_set (hd : 2 ≤ d) {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    (hN1 : ∀ x ∈ frontier D.carrier, 0 < dotρ D N x) :
    ∃ C : ℝ≥0, ∀ A T : Set (E d), (∃ δ > 0, ∀ y ∈ A ∩ frontier D.carrier, ball y δ ⊆ T) →
      D.surface A ≤ C * liminf (fun n => layM D N n T) atTop := by
  obtain ⟨c, hc, R, hR, h⟩ := sm_mass hd hN hN1
  have hw : volume (ball (0 : E (d - 1)) 1) / 2 ^ (d - 1) ≠ ⊤ :=
    ENNReal.div_ne_top measure_ball_lt_top.ne (by simp)
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ≥0∞) = volume (ball (0 : E (d - 1)) 1) / 2 ^ (d - 1) :=
    ⟨_, ENNReal.coe_toNNReal hw⟩
  refine ⟨w * ((4 * R) ^ (d - 1) / c), fun A T ⟨δ, hδ, hT⟩ => ?_⟩
  set A' := A ∩ frontier D.carrier with hA'
  have hS : D.surface A = w * Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) A' := by
    rw [C2Domain.surface, ← hw, smul_apply,
      Measure.restrict_apply' (sm_K_compact D).measurableSet, smul_eq_mul]
  rw [hS, ENNReal.coe_mul, mul_assoc]
  gcongr
  let r (n : ℕ) : ℝ≥0 := R / ((n : ℝ≥0) + 1)
  have hr0 (n : ℕ) : 0 < r n := by positivity
  have hrt : Tendsto r atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simp only [r, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add_nonneg fun _ => zero_le_one)
  -- maximal separated subsets
  have hfin (n : ℕ) : packingNumber (2 * r n) A' ≠ ⊤ := by
    obtain ⟨F, -, hF, hF'⟩ := exists_finite_isCover_of_isCompact (hr0 n).ne' (sm_K_compact D)
    refine ne_top_of_le_ne_top (encard_ne_top_iff.mpr hF)
      ((packingNumber_two_mul_le_externalCoveringNumber _ _).trans ?_)
    exact (hF'.anti inter_subset_right).externalCoveringNumber_le_encard
  let S (n : ℕ) : Set (E d) := maximalSeparatedSet (2 * r n) A'
  have hSf (n : ℕ) : (S n).Finite := by
    rw [← encard_ne_top_iff, encard_maximalSeparatedSet (hfin n)]; exact hfin n
  have (n : ℕ) : Countable (S n) := (hSf n).countable.to_subtype
  have hH := Measure.hausdorffMeasure_le_liminf_tsum ((d - 1 : ℕ) : ℝ) A' (l := atTop)
    (fun n => ((2 * (2 * r n) : ℝ≥0) : ℝ≥0∞)) (by
      rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
      simpa using (hrt.const_mul 2).const_mul 2)
    (fun n (i : S n) => closedEBall (i : E d) (2 * r n : ℝ≥0))
    (.of_forall fun n i => by
      rw [ENNReal.coe_mul]; exact ediam_closedEBall_le)
    (.of_forall fun n => by
      have := isCover_iff_subset_iUnion_closedEBall.mp (isCover_maximalSeparatedSet (hfin n))
      rwa [biUnion_eq_iUnion] at this)
  refine hH.trans ?_
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.coe_ne_top]
  refine liminf_le_liminf ?_
  filter_upwards [h, hrt.eventually (Iio_mem_nhds (show (0 : ℝ≥0) < δ.toNNReal by simpa using hδ))]
    with n hn hnδ
  have hnδ' : (r n : ℝ) ≤ δ := by
    have := NNReal.coe_lt_coe.mpr hnδ
    rw [Real.coe_toNNReal _ hδ.le] at this
    exact this.le
  have hSA (i : S n) : (i : E d) ∈ A' := maximalSeparatedSet_subset i.2
  have hdisj : Pairwise (Function.onFun Disjoint fun i : S n => ball (i : E d) (r n)) := by
    intro i j hij
    refine ball_disjoint_ball ?_
    have h1 := isSeparated_maximalSeparatedSet i.2 j.2 (Subtype.coe_injective.ne hij)
    change _ < edist (i : E d) j at h1
    rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at h1
    push_cast at h1
    linarith [coe_nndist (i : E d) j]
  calc ∑' i : S n, ediam (closedEBall (i : E d) (2 * r n : ℝ≥0)) ^ ((d - 1 : ℕ) : ℝ)
      ≤ ∑' i : S n, (((4 * R) ^ (d - 1) / c : ℝ≥0) : ℝ≥0∞) * layM D N n (ball (i : E d) (r n)) := by
        refine tsum_le_tsum fun i => ?_
        rw [ENNReal.rpow_natCast]
        refine le_trans (pow_le_pow_left' ediam_closedEBall_le _) ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (hn i (hSA i).2) _)
        rw [← ENNReal.coe_mul, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_pow,
          ENNReal.coe_inj, show 2 * (2 * r n) = 4 * R * (1 / ((n : ℝ≥0) + 1)) by
            simp only [r]; ring, mul_pow]
        field_simp
    _ = ((4 * R) ^ (d - 1) / c : ℝ≥0) * layM D N n (⋃ i : S n, ball (i : E d) (r n)) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj fun _ => measurableSet_ball]
    _ ≤ _ := by
        gcongr
        exact iUnion_subset fun i => (ball_subset_ball hnδ').trans (hT i (hSA i))

/-- Integrals against the layer measures. -/
private lemma sm_lintegral {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    (hN0 : ∀ x ∈ D.carrier, 0 ≤ dotρ D N x) {f : E d → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (n : ℕ) : ∫⁻ x, ENNReal.ofReal (f x) ∂layM D N n =
      ENNReal.ofReal (∫ x in D.carrier, lay D (n + 1) x * dotρ D N x * f x) := by
  have hc : Continuous fun x => lay D (n + 1) x * dotρ D N x :=
    (lay_cont D (n + 1)).mul (dotρ_cont D hN)
  have hcf : Continuous fun x => lay D (n + 1) x * dotρ D N x * f x := hc.mul hf
  rw [layM, lintegral_withDensity_eq_lintegral_mul _ hc.measurable.ennreal_ofReal
    hf.measurable.ennreal_ofReal, ofReal_integral_eq_lintegral_ofReal
    ((cont_memLp D hcf).integrable (by norm_num))]
  · refine setLIntegral_congr_fun D.isOpen.measurableSet fun x hx => ?_
    exact (ENNReal.ofReal_mul (mul_nonneg (lay_nonneg _ _) (hN0 x hx))).symm
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact mul_nonneg (mul_nonneg (lay_nonneg _ _) (hN0 x hx)) (hf0 x)

/-- The comparison for functions, with an error `ε`. -/
private lemma sm_fun (hd : 2 ≤ d) {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    (hN0 : ∀ x ∈ D.carrier, 0 ≤ dotρ D N x) (hN1 : ∀ x ∈ frontier D.carrier, 0 < dotρ D N x) :
    ∃ C : ℝ≥0, ∀ η : E d → ℝ, ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) → ∀ ε > 0,
      ∫⁻ x, ENNReal.ofReal (η x) ∂D.surface ≤ C * ENNReal.ofReal
        ((∫ x in D.carrier, divF N η x) + ε * ∫ x in D.carrier, divF N (fun _ => 1) x) := by
  obtain ⟨C, hC⟩ := sm_set hd hN hN1
  refine ⟨C, fun η hη hη0 ε hε => ?_⟩
  have hη' : ContDiff ℝ 1 fun x => η x + ε := hη.add contDiff_const
  have hη0' (x : E d) : 0 ≤ η x + ε := add_nonneg (hη0 x) hε.le
  obtain ⟨δ, hδ, hu⟩ := sm_unif (D := D) hη.continuous hε
  have h1c : Continuous fun x => ε * divF N (fun _ => 1) x :=
    continuous_const.mul (divF_cont hN contDiff_const)
  have hdiv : ∫ x in D.carrier, divF N (fun x => η x + ε) x =
      (∫ x in D.carrier, divF N η x) + ε * ∫ x in D.carrier, divF N (fun _ => 1) x := by
    rw [← integral_const_mul, ← integral_add
      ((cont_memLp D (divF_cont hN hη)).integrable (by norm_num))
      ((cont_memLp D h1c).integrable (by norm_num))]
    congr 1; ext x
    rw [divF, divF, divF, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [partialDeriv, fderiv_add_const]; ring
  rw [← hdiv, lintegral_eq_lintegral_meas_le _ (.of_forall hη0) hη.continuous.aemeasurable]
  calc ∫⁻ t in Ioi 0, D.surface {x | t ≤ η x}
      ≤ ∫⁻ t in Ioi 0, C * liminf (fun n => layM D N n {x | t ≤ η x + ε}) atTop := by
        refine lintegral_mono fun t => hC _ _ ⟨δ, hδ, fun y hy x hx => ?_⟩
        have h1 := hu y hy.2 x hx
        have h2 : t ≤ η y := hy.1
        rw [Real.dist_eq, abs_lt] at h1
        change t ≤ η x + ε
        linarith [h1.1]
    _ = C * ∫⁻ t in Ioi 0, liminf (fun n => layM D N n {x | t ≤ η x + ε}) atTop :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ C * liminf (fun n => ∫⁻ t in Ioi 0, layM D N n {x | t ≤ η x + ε}) atTop := by
        gcongr
        refine lintegral_liminf_le fun n => Antitone.measurable fun s t hst => ?_
        exact measure_mono fun x (hx : t ≤ η x + ε) => hst.trans hx
    _ = C * liminf (fun n => ENNReal.ofReal
          (∫ x in D.carrier, lay D (n + 1) x * dotρ D N x * (η x + ε))) atTop := by
        congr 2; ext n
        rw [← sm_lintegral hN hN0 hη'.continuous hη0', lintegral_eq_lintegral_meas_le _
          (.of_forall hη0') hη'.continuous.aemeasurable]
    _ = _ := by
        rw [((ENNReal.continuous_ofReal.tendsto _).comp (layer_limit hN hη')).liminf_eq.symm]
        rfl

/-- **The surface measure is finite and controlled by the boundary functional.** -/
private lemma surface_le (hd : 2 ≤ d) {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    (hN0 : ∀ x ∈ D.carrier, 0 ≤ dotρ D N x) (hN1 : ∀ x ∈ frontier D.carrier, 0 < dotρ D N x) :
    IsFiniteMeasure D.surface ∧ ∃ C, 0 ≤ C ∧ ∀ η : E d → ℝ, ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
      ∫ x, η x ∂D.surface ≤ C * ∫ x in D.carrier, divF N η x := by
  obtain ⟨C, hC⟩ := sm_fun hd hN hN0 hN1
  refine ⟨⟨?_⟩, C, C.2, fun η hη hη0 => ?_⟩
  · have := hC (fun _ => 1) contDiff_const (fun _ => zero_le_one) 1 one_pos
    simp only [ENNReal.ofReal_one, lintegral_one] at this
    exact this.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have h0 := integral_div_nonneg hN hN0 hη fun x _ => hη0 x
  have h1 := integral_div_nonneg (D := D) hN hN0 (F := fun _ => 1) contDiff_const
    fun _ _ => zero_le_one
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hη0) hη.continuous.aestronglyMeasurable]
  have hlim : Tendsto (fun ε : ℝ => (C : ℝ) * ((∫ x in D.carrier, divF N η x) +
      ε * ∫ x in D.carrier, divF N (fun _ => 1) x)) (𝓝[>] 0)
      (𝓝 (C * ∫ x in D.carrier, divF N η x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
    simp
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    (hC η hη hη0 ε hε')).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)]

end SurfacePart

/-! ### The Neumann problem

The weak form `NEq` of the Neumann problem, its `H²(Ω)` estimate, and integration by parts along
tangential fields. -/

section NeumannPart

variable {d : ℕ} {D : C2Domain d} {m : ℕ}

/-- the identity tensor -/
private def dl (m d : ℕ) (α : Fin m) (i : Fin d) (β : Fin m) (j : Fin d) : ℝ :=
  (if α = β then 1 else 0) * (if i = j then 1 else 0)

private lemma fl_dl (P : Fin m → Fin d → E d → ℝ) (α : Fin m) (i : Fin d) : fl
    (dl m d) P α i = P α i := by
  ext x; simp [fl, dl]

private lemma dl_form (D : C2Domain d) (m : ℕ) : EllForm D m (dl m d) univ 1 0 := by
  refine ⟨one_pos, le_rfl, Or.inl rfl, fun w Dw hw => ?_, fun q p => ?_⟩
  · have hm (α i) : MemLp (Dw α i) 2 (om D) := (hw α).h1.memD i
    simp only [fl_dl, one_mul, zero_mul, add_zero]
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => imul (hm α i) (hm α i)]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [integral_finsetSum _ fun i _ => imul (hm α i) (hm α i)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [n2_sq (hm α i)]; simp only [pow_two, le_refl]
  · simp only [dl, one_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp; nlinarith

/-- scalar Neumann problem: weak equation -/
private def NEq (D : C2Domain d) (Dv : Fin d → E d → ℝ) (g : E d → ℝ) (G : Fin d → E d → ℝ) :
    Prop :=
  ∀ η, C1c univ η → ∫ x in D.carrier, ∑ i, Dv i x * partialDeriv i η x =
    (∫ x in D.carrier, g x * η x) + ∫ x in D.carrier, ∑ i, G i x * partialDeriv i η x

/-- `H²` estimate for the Neumann problem -/
private lemma neumannH2 (D : C2Domain d) : ∃ C, 0 ≤ C ∧ ∀ (v : E d → ℝ) (Dv : Fin d → E d → ℝ)
    (g : E d → ℝ) (G : Fin d → E d → ℝ) (DG : Fin d → Fin d → E d → ℝ), H1 D v Dv →
    MemLp g 2 (om D) → (∀ i, H1 D (G i) (DG i)) → NEq D Dv g G →
    ∃ D2v : Fin d → Fin d → E d → ℝ, (∀ i, H1 D (Dv i) (D2v i)) ∧ ∀ i j, n2 (om D) (D2v i j) ≤
      C * (∑ i, n2 (om D) (Dv i) + n2 (om D) g + ∑ i, n2 (om D) (G i) +
        ∑ i, ∑ j, n2 (om D) (DG i j)) := by
  obtain ⟨C, hC, H⟩ := H2reg (dl_form D 1)
  refine ⟨C, hC, fun v Dv g G DG hv hg hG heq => ?_⟩
  obtain ⟨D2v, h1, h2⟩ := H (fun _ => v) (fun _ => Dv) (fun _ => g) (fun _ => G) (fun _ => DG)
    (fun _ => hv.approx) (fun _ => hg) (fun _ => hG) fun η hη => by
      simp only [fl_dl, Fin.sum_univ_one]
      exact heq _ (hη 0)
  refine ⟨D2v 0, h1 0, fun i j => ?_⟩
  simpa [nD, nA] using h2 0 i j

/-! #### Integration by parts along tangential fields -/

/-- integration by parts along tangential fields for `H¹(Ω)` functions -/
private lemma tan_ibp {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i)) {b : E d → ℝ}
    (hb : Continuous b) (hXb : ∀ x ∈ D.carrier, dotρ D X x = b x * D.ρ x) {F : E d → ℝ}
    {DF : Fin d → E d → ℝ} (hF : H1 D F DF) :
    ∑ k, ((∫ x in D.carrier, X k x * DF k x) + ∫ x in D.carrier, partialDeriv k (X k) x * F x) =
      0 := by
  obtain ⟨η, hη, h0, h1⟩ := hF.approx
  have hXm (k) := cont_memLp D (hX k).continuous
  have hXp (k) := cont_memLp D (pd_cont (hX k) k)
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun k _ =>
    ((L2Lim.const (hXm k)).integral_mul (h1 k)).add
      ((L2Lim.const (hXp k)).integral_mul h0)) (tendsto_const_nhds.congr fun n => ?_)
  rw [← integral_div_tangent hX hb hXb (hη n).smooth]
  simp only [divF]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_add (imul (hXm k) ((h1 k).mem n)) (imul (hXp k) (h0.mem n))]
    congr 1; ext x; ring
  · intro k _
    exact (cont_memLp D (((pd_cont (hη n).smooth k).mul (hX k).continuous).add
      ((hη n).smooth.continuous.mul (pd_cont (hX k) k)))).integrable (by norm_num)

/-- the Neumann equation gives `-Δv = g` almost everywhere -/
private lemma NEq.trace {Dv : Fin d → E d → ℝ} {D2v : Fin d → Fin d → E d → ℝ} {g : E d → ℝ}
    (h2 : ∀ i, H1 D (Dv i) (D2v i)) (hg : MemLp g 2 (om D)) (h : NEq D Dv g fun _ _ => 0) :
    (fun x => ∑ i, D2v i i x) =ᵐ[om D] fun x => -g x := by
  refine ae_eq_of_test (memLp_finsetSum _ fun i _ => (h2 i).memD i) hg.neg fun ψ hψ => ?_
  have hψ' := C1c.of_test hψ
  have h1 := h ψ (hψ'.mono (subset_univ _))
  simp only [zero_mul, Finset.sum_const_zero, integral_zero, add_zero] at h1
  rw [integral_finsetSum _ fun i _ => imul (h2 i).mem (hψ'.memLp_pd i _)] at h1
  simp only [Finset.sum_mul, neg_mul]
  rw [integral_finsetSum _ fun i _ => imul ((h2 i).memD i) (hψ'.memLp _), integral_neg, ← h1,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (h2 i).weak i ψ hψ
  linarith

end NeumannPart

/-! ### Smooth tests for the Neumann problem

Smooth tests with compact support are enough to test the Neumann problem. -/

section NeumannTestsPart

variable {d : ℕ} {D : C2Domain d}

/-- the Neumann equation may be tested with smooth functions only -/
private lemma h3_neq_of_smooth {Dv G : Fin d → E d → ℝ} {g : E d → ℝ}
    (hv : ∀ i, MemLp (Dv i) 2 (om D))
    (hg : MemLp g 2 (om D)) (hG : ∀ i, MemLp (G i) 2 (om D))
    (h : ∀ η, IsTestFunctionOn univ η → ∫ x in D.carrier, ∑ i, Dv i x * partialDeriv i η x =
      (∫ x in D.carrier, g x * η x) + ∫ x in D.carrier, ∑ i, G i x * partialDeriv i η x) :
    NEq D Dv g G := by
  intro ψ hψ
  obtain ⟨η, hη, hlim⟩ := hψ.exists_smooth isOpen_univ
  have l0 : L2Lim (om D) η ψ := L2Lim.of_unif (fun n => (C1c.of_test (hη n)).memLp _)
    (hψ.memLp _) fun ε hε => (hlim ε hε).mono fun n hn x => (hn x).1
  have l (k : Fin d) : L2Lim (om D) (fun n => partialDeriv k (η n)) (partialDeriv k ψ) :=
    L2Lim.of_unif (fun n => (C1c.of_test (hη n)).memLp_pd k _) (hψ.memLp_pd k _)
      fun ε hε => (hlim ε hε).mono fun n hn x => (hn x).2 k
  have ls {P : Fin d → E d → ℝ} (hP : ∀ i, MemLp (P i) 2 (om D)) :
      Tendsto (fun n => ∫ x in D.carrier, ∑ i, P i x * partialDeriv i (η n) x) atTop
        (𝓝 (∫ x in D.carrier, ∑ i, P i x * partialDeriv i ψ x)) := by
    rw [integral_finsetSum _ fun i _ => imul (hP i) (l i).mem_lim]
    refine (tendsto_finsetSum Finset.univ fun i _ =>
      (L2Lim.const (hP i)).integral_mul (l i)).congr fun n => ?_
    rw [integral_finsetSum _ fun i _ => imul (hP i) ((l i).mem n)]
  exact tendsto_nhds_unique (ls hv) ((((L2Lim.const hg).integral_mul l0).add (ls hG)).congr
    fun n => (h _ (hη n)).symm)

end NeumannTestsPart

/-! ### Fourth powers of gradients

Integration by parts bounds the `L⁴(Ω)` norm of the gradient of a bounded `H²(Ω)` function, for
the Neumann and for the Dirichlet condition. -/

section QuarticPart

variable {d : ℕ} {D : C2Domain d}

/-- products of `L⁴` functions -/
private lemma mul_L4 {f g : E d → ℝ} (hf : MemLp f 2 (om D)) (hg : MemLp g 2 (om D))
    (hf2 : MemLp (fun x => f x ^ 2) 2 (om D)) (hg2 : MemLp (fun x => g x ^ 2) 2 (om D)) :
    MemLp (fun x => f x * g x) 2 (om D) ∧ n2 (om D) (fun x => f x * g x) ^ 2 ≤
      n2 (om D) (fun x => f x ^ 2) * n2 (om D) (fun x => g x ^ 2) := by
  have h : MemLp (fun x => f x * g x) 2 (om D) :=
    (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr
      ((imul hf2 hg2).congr (.of_forall fun x => (mul_pow (f x) (g x) 2).symm))
  refine ⟨h, ?_⟩
  rw [n2_sq h]
  simp only [mul_pow]
  exact (le_abs_self _).trans (abs_integral_mul_le hf2 hg2)

/-! #### The truncated square -/

/-- the squared length of a vector -/
private def l4s (p : Fin d → ℝ) : ℝ := ∑ k, p k ^ 2

/-- the truncated squared length `|p|² / (1 + ε |p|²)` -/
private noncomputable def l4w (ε : ℝ) (p : Fin d → ℝ) : ℝ := l4s p / (1 + ε * l4s p)

/-- the squared length is nonnegative -/
private lemma l4s_nonneg (p : Fin d → ℝ) : 0 ≤ l4s p := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- each squared component is at most the squared length -/
private lemma l4s_ge (p : Fin d → ℝ) (k : Fin d) : p k ^ 2 ≤ l4s p :=
  Finset.single_le_sum (f := fun k => p k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- the truncating denominator is at least one -/
private lemma l4_den {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) : 1 ≤ 1 + ε * l4s p :=
  le_add_of_nonneg_right (mul_nonneg hε.le (l4s_nonneg p))

/-- the truncated square is nonnegative -/
private lemma l4w_nonneg {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) : 0 ≤ l4w ε p :=
  div_nonneg (l4s_nonneg p) (zero_le_one.trans (l4_den hε p))

/-- the truncated square is at most the square -/
private lemma l4w_le {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) : l4w ε p ≤ l4s p :=
  div_le_self (l4s_nonneg p) (l4_den hε p)

/-- the truncated square is bounded by `1 / ε` -/
private lemma l4w_bdd {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) : l4w ε p ≤ 1 / ε := by
  rw [l4w, div_le_div_iff₀ (zero_lt_one.trans_le (l4_den hε p)) hε]
  linarith

/-- the derivative of the squared length -/
private lemma l4s_hasFDeriv (p : Fin d → ℝ) : HasFDerivAt (l4s (d := d))
    (∑ k, (2 * p k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k) p := by
  refine HasFDerivAt.fun_sum fun k _ => ?_
  simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).hasFDerivAt
    (x := p)).pow 2

/-- the squared length is `C¹` -/
private lemma l4s_contDiff : ContDiff ℝ 1 (l4s (d := d)) :=
  ContDiff.sum fun k _ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).contDiff.pow 2

/-- the truncated square is `C¹` -/
private lemma l4w_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (l4w (d := d) ε) :=
  l4s_contDiff.div (contDiff_const.add (contDiff_const.mul l4s_contDiff)) fun p =>
    (zero_lt_one.trans_le (l4_den hε p)).ne'

/-- the partial derivatives of the truncated square -/
private lemma l4w_fderiv {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) (k : Fin d) :
    fderiv ℝ (l4w ε) p (Pi.single k 1) = 2 * p k / (1 + ε * l4s p) ^ 2 := by
  have h0 := (zero_lt_one.trans_le (l4_den hε p)).ne'
  have h1 : HasDerivAt (fun s : ℝ => s / (1 + ε * s)) (1 / (1 + ε * l4s p) ^ 2) (l4s p) := by
    have := (hasDerivAt_id' (l4s p)).fun_div
      (((hasDerivAt_id' (l4s p)).const_mul ε).const_add 1) h0
    convert this using 2
    ring
  have h2 : HasFDerivAt (l4w ε) _ p := h1.comp_hasFDerivAt p (l4s_hasFDeriv p)
  rw [h2.fderiv]
  simp [Pi.single_apply]
  ring

/-- the partial derivatives of `p ↦ pᵢ |p|² / (1 + ε |p|²)` -/
private lemma l4t_fderiv {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) (i k : Fin d) :
    fderiv ℝ (fun p : Fin d → ℝ => p i * l4w ε p) p (Pi.single k 1) =
      (if k = i then l4w ε p else 0) + p i * fderiv ℝ (l4w ε) p (Pi.single k 1) := by
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt (x := p)
  have h2 := ((l4w_contDiff hε).differentiable one_ne_zero p).hasFDerivAt
  have h3 : HasFDerivAt (fun p : Fin d → ℝ => p i * l4w ε p) _ p := h1.mul h2
  rw [h3.fderiv]
  simp [Pi.single_apply, eq_comm, add_comm]

/-- `|pᵢ ∂ₖw| ≤ 2 w` for the truncated square `w`, uniformly in `ε` -/
private lemma l4w_fderiv_mul_le {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) (i k : Fin d) :
    |p i * fderiv ℝ (l4w ε) p (Pi.single k 1)| ≤ 2 * l4w ε p := by
  have h1 := l4_den hε p
  have h0 := zero_lt_one.trans_le h1
  have h2 : 2 * |p i * p k| ≤ 2 * l4s p := by
    have := l4s_ge p i
    have := l4s_ge p k
    rw [abs_mul]
    nlinarith [sq_nonneg (|p i| - |p k|), sq_abs (p i), sq_abs (p k)]
  rw [l4w_fderiv hε, show p i * (2 * p k / (1 + ε * l4s p) ^ 2) =
    2 * (p i * p k) / (1 + ε * l4s p) ^ 2 by ring, abs_div, abs_mul, abs_two,
    abs_of_pos (pow_pos h0 2), l4w, ← mul_div_assoc]
  exact div_le_div₀ (by linarith [l4s_nonneg p]) h2 h0 (by nlinarith)

/-- `|∂ₖ(pᵢ w)| ≤ 3 w` for the truncated square `w`, uniformly in `ε` -/
private lemma l4t_fderiv_le {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) (i k : Fin d) :
    |fderiv ℝ (fun p : Fin d → ℝ => p i * l4w ε p) p (Pi.single k 1)| ≤ 3 * l4w ε p := by
  rw [l4t_fderiv hε]
  have h1 := l4w_fderiv_mul_le hε p i k
  have h2 := l4w_nonneg hε p
  refine (abs_add_le _ _).trans ?_
  have h3 : |if k = i then l4w ε p else 0| ≤ l4w ε p := by
    split_ifs
    · rw [abs_of_nonneg h2]
    · simpa using h2
  linarith

/-- the truncated square has bounded partial derivatives -/
private lemma l4w_fderiv_le {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) (k : Fin d) :
    |fderiv ℝ (l4w ε) p (Pi.single k 1)| ≤ 1 + 1 / ε := by
  have h1 := l4_den hε p
  have h0 := zero_lt_one.trans_le h1
  have h2 : |2 * p k| ≤ 1 + l4s p := by
    have := l4s_ge p k
    rw [abs_mul, abs_two]
    nlinarith [sq_nonneg (|p k| - 1), sq_abs (p k)]
  rw [l4w_fderiv hε, abs_div, abs_of_pos (pow_pos h0 2)]
  calc |2 * p k| / (1 + ε * l4s p) ^ 2 ≤ (1 + l4s p) / (1 + ε * l4s p) :=
        div_le_div₀ (by linarith [l4s_nonneg p]) h2 h0 (by nlinarith)
    _ = 1 / (1 + ε * l4s p) + l4w ε p := by rw [add_div, l4w]
    _ ≤ 1 + 1 / ε := add_le_add ((div_le_one h0).mpr h1) (l4w_bdd hε p)

/-- a linear form is bounded by its values on the basis -/
private lemma l4_opNorm_le {L : (Fin d → ℝ) →L[ℝ] ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k, |L (Pi.single k 1)| ≤ B) : ‖L‖ ≤ d * B := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * ‖v‖) fun k _ => ?_).trans
    (by simp [mul_assoc]))
  have : (Pi.single k (v k) : Fin d → ℝ) = v k • Pi.single k 1 := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, norm_mul, mul_comm]
  exact mul_le_mul (h k) (norm_le_pi_norm v k) (norm_nonneg _) hB

/-! #### The common estimate -/

section core
variable {v : E d → ℝ} {Dv : Fin d → E d → ℝ} {D2v : Fin d → Fin d → E d → ℝ}

/-- the truncated square of the gradient is measurable -/
private lemma l4w_meas {ε : ℝ} (hε : 0 < ε) (h : ∀ i, MemLp (Dv i) 2 (om D)) :
    AEStronglyMeasurable (fun x => l4w ε fun k => Dv k x) (om D) :=
  (l4w_contDiff hε).continuous.comp_aestronglyMeasurable
    (AEMeasurable.of_eval fun k =>
      (h k).aestronglyMeasurable.aemeasurable).aestronglyMeasurable

/-- absolute value form of `l4w_bdd` -/
private lemma l4w_abs {ε : ℝ} (hε : 0 < ε) (p : Fin d → ℝ) : |l4w ε p| ≤ 1 / ε := by
  rw [abs_of_nonneg (l4w_nonneg hε p)]; exact l4w_bdd hε p

/-- the `L⁴` bound follows from an integration by parts formula for the truncated squares -/
private lemma l4_core {M : ℝ} (hM : 0 ≤ M) (h1 : ∀ i, MemLp (Dv i) 2 (om D))
    (h2 : ∀ i j, MemLp (D2v i j) 2 (om D)) (hv : ∀ᵐ x ∂om D, |v x| ≤ M)
    (key : ∀ ε > 0, ∃ A : E d → ℝ,
      (∀ᵐ x ∂om D, |A x| ≤ ∑ i, ∑ k, 3 * l4w ε (fun k => Dv k x) * |D2v k i x|) ∧
      ∫ x, l4s (fun k => Dv k x) * l4w ε (fun k => Dv k x) ∂om D = -∫ x, v x * A x ∂om D)
    (i : Fin d) : MemLp (fun x => Dv i x ^ 2) 2 (om D) ∧
      n2 (om D) (fun x => Dv i x ^ 2) ≤ 3 * M * ∑ i, ∑ j, n2 (om D) (D2v i j) := by
  set S := ∑ i, ∑ j, n2 (om D) (D2v i j) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => n2_nonneg _
  have hw {ε : ℝ} (hε : 0 < ε) : MemLp (fun x => l4w ε fun k => Dv k x) 2 (om D) :=
    (memLp_const (1 / ε)).mono (l4w_meas hε h1) (.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (l4w_abs hε _).trans (le_abs_self _))
  have bound {ε : ℝ} (hε : 0 < ε) : n2 (om D) (fun x => l4w ε fun k => Dv k x) ≤ 3 * M * S := by
    obtain ⟨A, hA, hI⟩ := key ε hε
    set w := fun x => l4w ε fun k => Dv k x with hwdef
    have hw0 x : 0 ≤ w x := l4w_nonneg hε _
    set T := fun x => ∑ i, ∑ k, |D2v k i x| with hT
    have hTm : MemLp T 2 (om D) :=
      memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ => (h2 k i).abs
    have hTn : n2 (om D) T ≤ S := by
      refine (n2_sum_le _ fun i _ => memLp_finsetSum _ fun k _ => (h2 k i).abs).trans ?_
      rw [hS, Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => (n2_sum_le _ fun k _ => (h2 k i).abs).trans ?_
      exact Finset.sum_le_sum fun k _ => n2_le_of_ae (h2 k i) (.of_forall fun x => by simp)
    have e1 : n2 (om D) w ^ 2 ≤ ∫ x, l4s (fun k => Dv k x) * w x ∂om D := by
      rw [n2_sq (hw hε)]
      refine integral_mono (hw hε).integrable_sq ?_ fun x => ?_
      · refine Integrable.mul_bdd (c := 1 / ε) ?_ (l4w_meas hε h1)
          (.of_forall fun x => l4w_abs hε _)
        exact integrable_finsetSum _ fun k _ => (h1 k).integrable_sq
      · change w x ^ 2 ≤ _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (l4w_le hε _) (hw0 x)
    have e2 : |∫ x, v x * A x ∂om D| ≤ ∫ x, 3 * M * (w x * T x) ∂om D := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((imul (hw hε) hTm).const_mul _) ?_
      filter_upwards [hv, hA] with x h3 h4
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul h3 h4 (abs_nonneg _) hM).trans (le_of_eq ?_)
      simp only [hT, ← Finset.mul_sum]
      ring
    rw [integral_const_mul] at e2
    have e3 := (le_abs_self _).trans (abs_integral_mul_le (hw hε) hTm)
    have e4 := mul_le_mul_of_nonneg_left hTn (n2_nonneg (μ := om D) w)
    have e5 : n2 (om D) w ^ 2 ≤ 3 * M * S * n2 (om D) w := by
      calc n2 (om D) w ^ 2 ≤ |∫ x, v x * A x ∂om D| := by
            refine e1.trans ?_
            rw [hI]
            exact neg_le_abs _
        _ ≤ 3 * M * (n2 (om D) w * S) :=
            e2.trans (mul_le_mul_of_nonneg_left (e3.trans e4) (by positivity))
        _ = _ := by ring
    rcases (n2_nonneg (μ := om D) w).eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [pow_two] at e5
      exact le_of_mul_le_mul_right e5 h
  have hε (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨m1, m2⟩ := n2_le_of_ae_tendsto (g := fun x => l4s fun k => Dv k x)
    (fun n => hw (hε n)) (fun n => bound (hε n)) (.of_forall fun x => by
      have := (tendsto_const_nhds (x := l4s fun k => Dv k x)).div
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
          (l4s fun k => Dv k x)).const_add 1) (by simp)
      simp only [zero_mul, add_zero, div_one] at this
      exact this)
  have hle x : |Dv i x ^ 2| ≤ |l4s fun k => Dv k x| := by
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (l4s_nonneg _)]
    exact l4s_ge (fun k => Dv k x) i
  exact ⟨m1.mono ((h1 i).aestronglyMeasurable.pow 2) (.of_forall hle),
    (n2_le_of_ae m1 (.of_forall hle)).trans m2⟩

/-- the derivative of `∇v ↦ |∇v|² ∇v / (1 + ε |∇v|²)` contracted with the Hessian -/
private noncomputable def l4a (ε : ℝ) (Dv : Fin d → E d → ℝ) (D2v : Fin d → Fin d → E d → ℝ)
    (x : E d) :
    ℝ :=
  ∑ i, ∑ k, fderiv ℝ (fun p : Fin d → ℝ => p i * l4w ε p) (fun k => Dv k x) (Pi.single k 1) *
    D2v k i x

/-- pointwise bound of `l4a`, uniform in `ε` -/
private lemma l4a_le {ε : ℝ} (hε : 0 < ε) (x : E d) :
    |l4a ε Dv D2v x| ≤ ∑ i, ∑ k, 3 * l4w ε (fun k => Dv k x) * |D2v k i x| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (l4t_fderiv_le hε _ i k) (abs_nonneg _)

/-- the truncated cubes `∂ᵢv |∇v|² / (1 + ε |∇v|²)` are in `H¹(Ω)` -/
private lemma l4t_H1 {ε : ℝ} (hε : 0 < ε) (h2 : ∀ i, H1 D (Dv i) (D2v i)) (i : Fin d) :
    H1 D (fun x => Dv i x * l4w ε fun k => Dv k x) (fun j x => ∑ k,
      fderiv ℝ (fun p : Fin d → ℝ => p i * l4w ε p) (fun k => Dv k x) (Pi.single k 1) *
        D2v k j x) := by
  refine H1.chain (G := fun p : Fin d → ℝ => p i * l4w ε p) (C := d * (3 * (1 / ε)))
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff.mul
      (l4w_contDiff hε)) (fun p => l4_opNorm_le (by positivity) fun k => ?_) h2
  exact (l4t_fderiv_le hε p i k).trans (mul_le_mul_of_nonneg_left (l4w_bdd hε p) (by norm_num))

/-- the square times the truncated square, as a sum -/
private lemma l4s_mul (ε : ℝ) (p : Fin d → ℝ) : l4s p * l4w ε p = ∑ i, p i * (p i * l4w ε p) := by
  rw [l4s, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end core

/-! #### The Neumann and Dirichlet cases -/

/-- the Neumann equation can be tested with `H¹(Ω)` functions -/
private lemma NEq.test_H1 {Dv : Fin d → E d → ℝ} {g F : E d → ℝ} {DF : Fin d → E d → ℝ}
    (h : NEq D Dv g fun _ _ => 0) (hDv : ∀ i, MemLp (Dv i) 2 (om D)) (hg : MemLp g 2 (om D))
    (hF : H1 D F DF) : ∑ i, ∫ x, Dv i x * DF i x ∂om D = ∫ x, g x * F x ∂om D := by
  obtain ⟨η, hη, h0, h1⟩ := hF.approx
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ =>
    (L2Lim.const (hDv i)).integral_mul (h1 i))
    (((L2Lim.const hg).integral_mul h0).congr fun n => ?_)
  have := h (η n) (hη n)
  simp only [zero_mul, Finset.sum_const_zero, integral_zero, add_zero] at this
  rw [← this, integral_finsetSum _ fun i _ => imul (hDv i) ((h1 i).mem n)]

/-- `L⁴` bound for the gradient of a bounded solution of the Neumann problem -/
private lemma neumann_L4 (d : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (D : C2Domain d) (v : E d → ℝ)
    (Dv : Fin d → E d → ℝ)
    (D2v : Fin d → Fin d → E d → ℝ) (g : E d → ℝ) (M : ℝ), 0 ≤ M → H1 D v Dv →
    (∀ i, H1 D (Dv i) (D2v i)) → MemLp g 2 (om D) → NEq D Dv g (fun _ _ => 0) →
    (∀ᵐ x ∂om D, |v x| ≤ M) →
    ∀ i, MemLp (fun x => Dv i x ^ 2) 2 (om D) ∧
      n2 (om D) (fun x => Dv i x ^ 2) ≤ C * M * ∑ i, ∑ j, n2 (om D) (D2v i j) := by
  refine ⟨3, by norm_num, fun D v Dv D2v g M hM hv h2 hg heq hb => ?_⟩
  refine l4_core hM hv.memD (fun i => (h2 i).memD) hb fun ε hε => ?_
  have hB : 0 ≤ 1 + 1 / ε := by positivity
  have hW := H1.chain (l4w_contDiff hε) (fun p => l4_opNorm_le hB (l4w_fderiv_le hε p)) h2
  have hwD (i : Fin d) : MemLp (fun x => Dv i x * l4w ε fun k => Dv k x) 2 (om D) := by
    simpa only [mul_comm] using
      memLp_mul_bdd (l4w_meas hε hv.memD) (.of_forall fun x => l4w_abs hε _) (hv.memD i)
  have hF := hv.mul_bdd hW hb hwD
  have hT := heq.test_H1 hv.memD hg hF
  have hAm : MemLp (l4a ε Dv D2v) 2 (om D) :=
    memLp_finsetSum _ fun i _ => (l4t_H1 hε h2 i).memD i
  refine ⟨l4a ε Dv D2v, .of_forall fun x => l4a_le hε x, ?_⟩
  have i1 (i : Fin d) := imul (hv.memD i) (hF.memD i)
  rw [← integral_finsetSum _ fun i _ => i1 i, ← sub_eq_zero,
    ← integral_sub (integrable_finsetSum _ fun i _ => i1 i) (imul hg hF.mem)] at hT
  have i2 := (integrable_finsetSum Finset.univ fun i _ => i1 i).sub (imul hg hF.mem)
  simp only [Pi.sub_def] at i2
  rw [← zero_sub, ← hT, ← integral_sub i2 (imul hv.mem hAm)]
  refine integral_congr_ae ?_
  filter_upwards [heq.trace h2 hg] with x hx
  have e1 : l4a ε Dv D2v x = l4w ε (fun k => Dv k x) * -g x + ∑ i, Dv i x * ∑ k,
      fderiv ℝ (l4w ε) (fun k => Dv k x) (Pi.single k 1) * D2v k i x := by
    rw [← hx, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [l4t_fderiv hε, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]
  rw [e1, l4s_mul]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have e2 (i : Fin d) (a b : ℝ) : Dv i x * (v x * (a * b)) = v x * (Dv i x * (a * b)) := by ring
  simp only [e2]
  ring

/-- integration by parts against a vector field in `H¹(Ω)`, without boundary terms -/
private lemma Approx.ibp {u : E d → ℝ} {Du F : Fin d → E d → ℝ} {DF : Fin d → Fin d → E d → ℝ}
    (hu : Approx D D.carrier u Du) (hF : ∀ i, H1 D (F i) (DF i)) :
    ∫ x, ∑ i, Du i x * F i x ∂om D = -∫ x, u x * ∑ i, DF i i x ∂om D := by
  obtain ⟨η, hη, h0, h1⟩ := hu
  rw [integral_finsetSum _ fun i _ => imul (h1 i).mem_lim (hF i).mem]
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ =>
    (h1 i).integral_mul (L2Lim.const (hF i).mem)) ?_
  refine ((h0.integral_mul (L2Lim.const (memLp_finsetSum Finset.univ fun i _ =>
    (hF i).memD i))).neg).congr fun n => ?_
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => imul (h0.mem n) ((hF i).memD i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hF i).test (hη n) i
  simp only [mul_comm (partialDeriv i (η n) _), this, mul_comm (η n _)]

/-- `L⁴` bound for the gradient of an `H²(Ω) ∩ H¹₀(Ω)` function -/
private lemma dirichlet_L4 (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C, 0 ≤ C ∧
    ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ) (D2u : Fin d → Fin d → E d → ℝ),
    Approx D D.carrier u Du → (∀ i, H1 D (Du i) (D2u i)) →
    ∀ i, MemLp (fun x => Du i x ^ 2) 2 (om D) ∧ n2 (om D) (fun x => Du i x ^ 2) ≤
      C * (n2 (om D) u + ∑ i, n2 (om D) (Du i) + ∑ i, ∑ j, n2 (om D) (D2u i j)) ^ 2 := by
  obtain ⟨C, hC, hsup⟩ := sup_le_H2 D hd
  refine ⟨3 * C, by positivity, fun u Du D2u hu h2 i => ?_⟩
  set S := ∑ i, ∑ j, n2 (om D) (D2u i j) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => n2_nonneg _
  have hD0 : 0 ≤ ∑ i, n2 (om D) (Du i) := Finset.sum_nonneg fun i _ => n2_nonneg _
  set N := n2 (om D) u + ∑ i, n2 (om D) (Du i) + S with hN
  have hSN : S ≤ N := by linarith [n2_nonneg (μ := om D) u]
  have hN0 : 0 ≤ N := hS0.trans hSN
  have hm := l4_core (by positivity) hu.h1.memD (fun i => (h2 i).memD) (hsup u Du D2u hu.h1 h2)
    (fun ε hε => ⟨l4a ε Du D2u, .of_forall fun x => l4a_le hε x, ?_⟩) i
  · refine ⟨hm.1, hm.2.trans ?_⟩
    calc 3 * (C * N) * S ≤ 3 * (C * N) * N := mul_le_mul_of_nonneg_left hSN (by positivity)
      _ = 3 * C * N ^ 2 := by ring
  · have hT (i : Fin d) := l4t_H1 hε h2 i
    simp only [l4s_mul]
    exact hu.ibp hT

end QuarticPart

/-! ### Space-time functions

Slices of functions on the cylinder, and a countable family of test functions that separates
`L²(Ω)`. -/

section SpaceTimePart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- Lebesgue measure on `(0,T)` -/
private noncomputable abbrev tm (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)

/-- the measure of the cylinder as a product -/
private noncomputable abbrev Qm (D : C2Domain d) (T : ℝ) : Measure (ℝ × E d) := (tm T).prod (om D)

private lemma cyl_eq (D : C2Domain d) (T : ℝ) : volume.restrict
    (MathlibExt.Analysis.PDE.CylinderSobolev.cylinder T D.carrier) = Qm D T := by
  rw [MathlibExt.Analysis.PDE.CylinderSobolev.cylinder, Measure.volume_eq_prod,
    ← Measure.prod_restrict]

private instance tm_finite (T : ℝ) : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩

/-- slices of a measurable function -/
private lemma slice_aesm {F : ℝ → E d → ℝ} (hF : AEStronglyMeasurable (uncurry F) (Qm D T)) :
    ∀ᵐ t ∂tm T, AEStronglyMeasurable (F t) (om D) := hF.prodMk_left

private lemma ae_slice {p : ℝ × E d → Prop} (h : ∀ᵐ y ∂Qm D T, p y) :
    ∀ᵐ t ∂tm T, ∀ᵐ x ∂om D, p (t, x) := Measure.ae_ae_of_ae_prod h

/-- slices of an `L²(Q)` function are in `L²(Ω)` -/
private lemma slice_memLp {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
    ∀ᵐ t ∂tm T, MemLp (F t) 2 (om D) := by
  filter_upwards [slice_aesm hF.aestronglyMeasurable, hF.integrable_sq.prod_right_ae] with t h1 h2
  exact (memLp_two_iff_integrable_sq h1).mpr h2

private lemma n2_sq_int {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
    n2 (Qm D T) (uncurry F) ^ 2 = ∫ t in Ioo 0 T, n2 (om D) (F t) ^ 2 := by
  rw [n2_sq hF, integral_prod _ hF.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [slice_memLp hF] with t ht
  rw [n2_sq ht]; rfl

private lemma n2_sq_integrable {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
    Integrable (fun t => n2 (om D) (F t) ^ 2) (tm T) := by
  refine hF.integrable_sq.integral_prod_left.congr ?_
  filter_upwards [slice_memLp hF] with t ht
  rw [n2_sq ht]; rfl

/-- the slice norm is an `L²(0,T)` function -/
private lemma n2_slice_memLp {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
    MemLp (fun t => n2 (om D) (F t)) 2 (tm T) := by
  have h := n2_sq_integrable hF
  have h1 : AEStronglyMeasurable (fun t => n2 (om D) (F t)) (tm T) := by
    refine (h.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).congr (.of_forall ?_)
    intro t
    exact Real.sqrt_sq (n2_nonneg _)
  exact (memLp_two_iff_integrable_sq h1).mpr h

private lemma n2_slice {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
    n2 (tm T) (fun t => n2 (om D) (F t)) = n2 (Qm D T) (uncurry F) := by
  rw [← sq_eq_sq₀ (n2_nonneg _) (n2_nonneg _), n2_sq (n2_slice_memLp hF), n2_sq_int hF]

/-- slice-wise bound gives a space-time bound -/
private lemma n2_le_of_slice {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T))
    {m : ℝ → ℝ} (hm : MemLp m 2 (tm T)) (h : ∀ᵐ t ∂tm T, n2 (om D) (F t) ≤ m t) :
    n2 (Qm D T) (uncurry F) ≤ n2 (tm T) m := by
  rw [← n2_slice hF]
  refine n2_le_of_ae hm (h.mono fun t ht => ?_)
  rw [abs_of_nonneg (n2_nonneg _)]
  exact ht.trans (le_abs_self _)

private lemma n2_le_of_slice_const {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ t ∂tm T, n2 (om D) (F t) ≤ C) :
    n2 (Qm D T) (uncurry F) ≤ C * √T := by
  by_cases hT : 0 ≤ T
  · refine (n2_le_of_slice hF (memLp_const C) h).trans ?_
    rw [n2_const, abs_of_nonneg hC]
    simp [measureReal_def, hT]
  · have : tm T = 0 := by
      rw [tm, Ioo_eq_empty (by linarith), Measure.restrict_empty]
    have h0 : n2 (Qm D T) (uncurry F) = 0 := by
      rw [Qm, this, Measure.zero_prod, n2, eLpNorm_measure_zero, ENNReal.toReal_zero]
    rw [h0]; positivity

/-- Fubini for a product of `L²(Q)` functions -/
private lemma integral_Q_mul {F G : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T))
    (hG : MemLp (uncurry G) 2 (Qm D T)) :
    ∫ y, F y.1 y.2 * G y.1 y.2 ∂Qm D T = ∫ t in Ioo 0 T, ∫ x in D.carrier, F t x * G t x :=
  integral_prod _ (imul hF hG)

private lemma integrable_slice_mul {F G : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T))
    (hG : MemLp (uncurry G) 2 (Qm D T)) :
    Integrable (fun t => ∫ x in D.carrier, F t x * G t x) (tm T) :=
  (imul hF hG).integral_prod_left

/-- a function of `x` alone, as a space-time function -/
private lemma memLp_snd {f : E d → ℝ} (hf : MemLp f 2 (om D)) :
    MemLp (uncurry fun (_ : ℝ) x => f x) 2 (Qm D T) := by
  have h1 : AEStronglyMeasurable (uncurry fun (_ : ℝ) x => f x) (Qm D T) :=
    hf.aestronglyMeasurable.comp_snd
  refine (memLp_two_iff_integrable_sq h1).mpr ?_
  exact (hf.integrable_sq).comp_snd (tm T)

/-- a function of `t` alone, as a space-time function -/
private lemma memLp_fst {θ : ℝ → ℝ} (hθ : MemLp θ 2 (tm T)) :
    MemLp (uncurry fun t (_ : E d) => θ t) 2 (Qm D T) := by
  have h1 : AEStronglyMeasurable (uncurry fun t (_ : E d) => θ t) (Qm D T) :=
    hθ.aestronglyMeasurable.comp_fst
  refine (memLp_two_iff_integrable_sq h1).mpr ?_
  exact (hθ.integrable_sq).comp_fst (om D)

/-- `linftyL2` bound from slice bounds -/
private lemma linfty_le {F : ℝ → E d → ℝ} {C : ℝ}
    (h : ∀ᵐ t ∂tm T, MemLp (F t) 2 (om D) ∧ n2 (om D) (F t) ≤ C) :
    D.linftyL2 T F ≤ ENNReal.ofReal C := by
  refine essSup_le_of_ae_le _ (h.mono fun t ht => ?_)
  change eLpNorm (F t) 2 (om D) ≤ _
  rw [eLpNorm_eq_n2 ht.1]
  exact ENNReal.ofReal_le_ofReal ht.2

/-- slices of a slice derivative -/
private lemma sliceDeriv_iff {i : Fin d} {f g : ℝ → E d → ℝ} : D.IsSliceDeriv T i f g ↔
    MemLp (uncurry f) 2 (Qm D T) ∧ MemLp (uncurry g) 2 (Qm D T) ∧
      ∀ᵐ t ∂tm T, IsWeakPartialDerivOn D.carrier i (f t) (g t) := by
  rw [C2Domain.IsSliceDeriv, cyl_eq]

private lemma slice_H1 {f : ℝ → E d → ℝ} {g : Fin d → ℝ → E d → ℝ}
    (h : ∀ i, D.IsSliceDeriv T i f (g i))
    (hf : MemLp (uncurry f) 2 (Qm D T)) :
    ∀ᵐ t ∂tm T, H1 D (f t) fun i => g i t := by
  have h' := fun i => sliceDeriv_iff.mp (h i)
  filter_upwards [slice_memLp hf, ae_all_iff.mpr fun i => slice_memLp (h' i).2.1,
    ae_all_iff.mpr fun i => (h' i).2.2] with t h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- a countable family of test functions separating `L²(Ω)` -/
private lemma exists_countable_tests (D : C2Domain d) : ∃ e : ℕ → E d → ℝ,
    (∀ n, IsTestFunctionOn D.carrier (e n)) ∧ ∀ f, MemLp f 2 (om D) →
      (∀ n, ∫ x in D.carrier, f x * e n x = 0) → f =ᵐ[om D] 0 := by
  let S : Set (Lp ℝ 2 (om D)) :=
    {g | ∃ (ψ : E d → ℝ) (h : IsTestFunctionOn D.carrier ψ), g = ((C1c.of_test h).memLp _).toLp ψ}
  have hz : IsTestFunctionOn D.carrier fun _ => (0 : ℝ) :=
    ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  have hne : S.Nonempty := ⟨_, _, hz, rfl⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨c, hcS, hc, hcd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hcne : c.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨s, hs⟩ := hne
    have := hcd hs
    simp [h] at this
  obtain ⟨q, hq⟩ := hc.exists_eq_range hcne
  have hqS (n) : q n ∈ S := hcS (hq ▸ mem_range_self n)
  choose e he hqe using hqS
  refine ⟨e, he, fun f hf h0 => ?_⟩
  refine ae_eq_of_test hf MemLp.zero fun ψ hψ => ?_
  have hψ' := (C1c.of_test hψ).memLp (om D)
  have h1 : ∀ g ∈ closure c, inner ℝ (hf.toLp f) g = 0 := by
    intro g hg
    refine closure_minimal (t := {g | inner ℝ (hf.toLp f) g = 0}) ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hg
    rw [hq]
    rintro _ ⟨n, rfl⟩
    change inner ℝ (hf.toLp f) (q n) = 0
    rw [hqe n, ← integral_mul_eq_inner hf, h0 n]
  have h2 := h1 _ (hcd ⟨ψ, hψ, rfl⟩)
  rw [← integral_mul_eq_inner hf] at h2
  simpa using h2

end SpaceTimePart

/-! ### Joint representatives

A weakly measurable family in `L²(Ω)` has a jointly measurable representative; Grönwall's
inequality almost everywhere. -/

section JointPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- slice pairings are additive in the space-time function -/
private lemma jw_pair_add {g v w : ℝ → E d → ℝ} (hg : ∀ᵐ t ∂tm T, MemLp (g t) 2 (om D))
    (hv : MemLp (uncurry v) 2 (Qm D T)) (hw : MemLp (uncurry w) 2 (Qm D T)) :
    (fun t => ∫ x in D.carrier, g t x * (v + w) t x) =ᵐ[tm T]
      fun t => (∫ x in D.carrier, g t x * v t x) + ∫ x in D.carrier, g t x * w t x := by
  filter_upwards [hg, slice_memLp hv, slice_memLp hw] with t h1 h2 h3
  rw [← integral_add (imul h1 h2) (imul h1 h3)]
  simp only [Pi.add_apply, mul_add]

/-- slice pairings are homogeneous in the space-time function -/
private lemma jw_pair_smul (g v : ℝ → E d → ℝ) (c : ℝ) :
    (fun t => ∫ x in D.carrier, g t x * (c • v) t x) =
      fun t => c * ∫ x in D.carrier, g t x * v t x := by
  ext t
  rw [← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- the space of `L²(Q)` functions whose slice pairing with `g` is measurable in time -/
private def jwSpace (D : C2Domain d) (T : ℝ) {g : ℝ → E d → ℝ}
    (hg : ∀ᵐ t ∂tm T, MemLp (g t) 2 (om D)) :
    Submodule ℝ (ℝ → E d → ℝ) where
  carrier := {v | MemLp (uncurry v) 2 (Qm D T) ∧
    AEStronglyMeasurable (fun t => ∫ x in D.carrier, g t x * v t x) (tm T)}
  zero_mem' := ⟨MemLp.zero, by simp [aestronglyMeasurable_const]⟩
  add_mem' := fun {_ _} h h' =>
    ⟨h.1.add h'.1, (h.2.add h'.2).congr (jw_pair_add hg h.1 h'.1).symm⟩
  smul_mem' := fun c v h => ⟨h.1.const_smul c, by rw [jw_pair_smul]; exact h.2.const_mul c⟩

/-- slice pairings are integrable in time, with a Cauchy-Schwarz bound -/
private lemma jw_pair_bound {g v : ℝ → E d → ℝ} {m : ℝ → ℝ} (hm : MemLp m 2 (tm T))
    (hg : ∀ᵐ t ∂tm T, MemLp (g t) 2 (om D) ∧ n2 (om D) (g t) ≤ m t)
    (hv : MemLp (uncurry v) 2 (Qm D T))
    (hvm : AEStronglyMeasurable (fun t => ∫ x in D.carrier, g t x * v t x) (tm T)) :
    Integrable (fun t => ∫ x in D.carrier, g t x * v t x) (tm T) ∧
      |∫ t in Ioo 0 T, ∫ x in D.carrier, g t x * v t x| ≤
        n2 (tm T) m * n2 (Qm D T) (uncurry v) := by
  have hi := imul hm (n2_slice_memLp hv)
  have hb : ∀ᵐ t ∂tm T, ‖∫ x in D.carrier, g t x * v t x‖ ≤ m t * n2 (om D) (v t) := by
    filter_upwards [hg, slice_memLp hv] with t h1 h2
    exact (abs_integral_mul_le h1.1 h2).trans
      (mul_le_mul_of_nonneg_right h1.2 (n2_nonneg _))
  refine ⟨hi.mono' hvm hb, ?_⟩
  rw [← n2_slice hv]
  exact (norm_integral_le_of_norm_le hi hb).trans
    ((le_abs_self _).trans (abs_integral_mul_le hm (n2_slice_memLp hv)))

/-- **Joint representative.** A weakly measurable family in `L²(Ω)` with an `L²(0,T)` bound is
almost everywhere the family of slices of an `L²(Q)` function. -/
private lemma joint_of_weak {g : ℝ → E d → ℝ} {m : ℝ → ℝ} (hm : MemLp m 2 (tm T))
    (hg : ∀ᵐ t ∂tm T, MemLp (g t) 2 (om D) ∧ n2 (om D) (g t) ≤ m t)
    (hmeas : ∀ ψ, IsTestFunctionOn D.carrier ψ →
      AEStronglyMeasurable (fun t => ∫ x in D.carrier, g t x * ψ x) (tm T)) :
    ∃ G : ℝ → E d → ℝ, MemLp (uncurry G) 2 (Qm D T) ∧ ∀ᵐ t ∂tm T, G t =ᵐ[om D] g t := by
  have hg1 : ∀ᵐ t ∂tm T, MemLp (g t) 2 (om D) := hg.mono fun t h => h.1
  let ι : jwSpace D T hg1 →ₗ[ℝ] (ℝ × E d → ℝ) :=
    { toFun := fun v => uncurry v.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Λ : jwSpace D T hg1 →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ t in Ioo 0 T, ∫ x in D.carrier, g t x * v.1 t x
      map_add' := fun v w => by
        rw [← integral_add (jw_pair_bound hm hg v.2.1 v.2.2).1 (jw_pair_bound hm hg w.2.1 w.2.2).1]
        exact integral_congr_ae (jw_pair_add hg1 v.2.1 w.2.1)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact congrArg (fun f => ∫ t in Ioo 0 T, f t) (jw_pair_smul g v.1 c) }
  obtain ⟨F, hF, -, hrep⟩ := riesz_of_bound ι (fun v => v.2.1) Λ
    (fun v => (jw_pair_bound hm hg v.2.1 v.2.2).2) (n2_nonneg m)
  have hF' : MemLp (uncurry (Function.curry F)) 2 (Qm D T) := hF
  refine ⟨Function.curry F, hF', ?_⟩
  obtain ⟨e, he, hsep⟩ := exists_countable_tests D
  have key : ∀ n, ∀ᵐ t ∂tm T,
      ∫ x in D.carrier, Function.curry F t x * e n x = ∫ x in D.carrier, g t x * e n x := by
    intro n
    have hen := (C1c.of_test (he n)).memLp (om D)
    have hen' := memLp_snd (T := T) hen
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_slice_mul hF' hen')
      (jw_pair_bound hm hg hen' (hmeas _ (he n))).1 fun s hs _ => ?_
    have hθ : MemLp (s.indicator fun _ => (1 : ℝ)) 2 (tm T) :=
      (memLp_const 1).indicator hs.nullMeasurableSet
    have hv : MemLp (uncurry fun t x => s.indicator (fun _ => (1 : ℝ)) t * e n x) 2
        (Qm D T) := by
      refine memLp_mul_bdd (C := 1) (memLp_fst (D := D) hθ).aestronglyMeasurable
        (.of_forall fun y => ?_) hen'
      by_cases hy : y.1 ∈ s <;> simp [hy]
    have hp : ∀ f : ℝ → E d → ℝ, (fun t => ∫ x in D.carrier,
        f t x * (s.indicator (fun _ => (1 : ℝ)) t * e n x)) =
        s.indicator fun t => ∫ x in D.carrier, f t x * e n x := by
      intro f
      ext t
      by_cases ht : t ∈ s <;> simp [ht]
    have hvm : AEStronglyMeasurable (fun t => ∫ x in D.carrier,
        g t x * (s.indicator (fun _ => (1 : ℝ)) t * e n x)) (tm T) := by
      rw [hp]
      exact (hmeas _ (he n)).indicator hs
    have h1 := hrep ⟨_, hv, hvm⟩
    have h2 := integral_Q_mul hF' hv
    rw [hp, integral_indicator hs] at h2
    rw [← h2, ← integral_indicator hs, ← hp]
    exact h1.symm
  filter_upwards [ae_all_iff.mpr key, slice_memLp hF', hg1] with t h1 h2 h3
  have h4 := hsep _ (h2.sub h3) fun n => by
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (imul h2 ((C1c.of_test (he n)).memLp _))
      (imul h3 ((C1c.of_test (he n)).memLp _)), h1 n, sub_self]
  filter_upwards [h4] with x hx
  exact sub_eq_zero.mp hx

/-- **Joint weak derivative.** Slice-wise weak derivatives with an `L²(0,T)` bound assemble to a
slice derivative on the cylinder. -/
private lemma joint_deriv {f : ℝ → E d → ℝ} (hf : MemLp (uncurry f) 2 (Qm D T)) (i : Fin d)
    {m : ℝ → ℝ} (hm : MemLp m 2 (tm T))
    (h : ∀ᵐ t ∂tm T, ∃ g, MemLp g 2 (om D) ∧ n2 (om D) g ≤ m t ∧
      IsWeakPartialDerivOn D.carrier i (f t) g) :
    ∃ G, D.IsSliceDeriv T i f G ∧ ∀ᵐ t ∂tm T, MemLp (G t) 2 (om D) ∧ n2 (om D) (G t) ≤ m t := by
  obtain ⟨g, hg⟩ := Filter.skolem.mp h
  obtain ⟨G, hG, hGg⟩ := joint_of_weak hm (hg.mono fun t ht => ⟨ht.1, ht.2.1⟩) fun ψ hψ => by
    have h1 := integrable_slice_mul hf (memLp_snd (T := T) ((C1c.of_test hψ).memLp_pd i (om D)))
    refine h1.aestronglyMeasurable.neg.congr ?_
    filter_upwards [hg] with t ht
    rw [Pi.neg_apply, ht.2.2 ψ hψ, neg_neg]
  refine ⟨G, sliceDeriv_iff.mpr ⟨hf, hG, ?_⟩, ?_⟩
  · filter_upwards [hg, hGg] with t h1 h2 ψ hψ
    rw [h1.2.2 ψ hψ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx]
  · filter_upwards [hg, hGg] with t h1 h2
    exact ⟨h1.1.ae_eq h2.symm, (n2_congr h2).trans_le h1.2.1⟩

/-- Grönwall's inequality in integral form, almost everywhere. -/
private lemma gronwall_ae {y : ℝ → ℝ} {a b : ℝ} (hy : Integrable y (tm T))
    (hy0 : ∀ᵐ t ∂tm T, 0 ≤ y t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ᵐ t ∂tm T, y t ≤ a + b * ∫ s in Ioc 0 t, y s) :
    ∀ᵐ t ∂tm T, y t ≤ a * Real.exp (b * T) := by
  classical
  -- `u` is `y` on the good times and `0` elsewhere
  let S : Set ℝ := {t | 0 ≤ y t ∧ y t ≤ a + b * ∫ s in Ioc 0 t, y s}
  let u : ℝ → ℝ := S.indicator y
  have hS : ∀ᵐ t ∂tm T, t ∈ S := hy0.and h
  have hu0 : ∀ t, 0 ≤ u t := indicator_nonneg fun t ht => ht.1
  have huy : u =ᵐ[volume.restrict (Icc 0 T)] y := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hS] with t ht
    exact indicator_of_mem ht y
  have hyI : IntegrableOn y (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hy
  have hint : ∀ t ∈ Icc 0 T, ∫ s in Ioc 0 t, y s = ∫ s in (0 : ℝ)..t, u s := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) huy.symm)
  have hle := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (u := u) (a := a) hb
    (Integrable.congr hyI huy.symm) (fun t _ => hu0 t) fun t ht => by
      by_cases hs : t ∈ S
      · rw [← hint t ht]
        exact (indicator_of_mem hs y).trans_le hs.2
      · have : 0 ≤ ∫ s in (0 : ℝ)..t, u s :=
          intervalIntegral.integral_nonneg ht.1 fun s _ => hu0 s
        exact (indicator_of_notMem hs y).trans_le (by positivity)
  filter_upwards [hS, ae_restrict_mem measurableSet_Ioo] with t ht htT
  have h1 := hle t (Ioo_subset_Icc_self htT)
  rw [show u t = y t from indicator_of_mem ht y] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha)
  exact mul_le_mul_of_nonneg_left htT.2.le hb

end JointPart

/-! ### Time primitives and averages

The energy identity, time differences and time averages of functions that are primitives in
time. -/

section TimePrimitivePart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- forward time average -/
private noncomputable def avg (h : ℝ) (G : ℝ → E d → ℝ) (t : ℝ) (x : E d) : ℝ :=
  h⁻¹ * ∫ s in Ioc t (t + h), G s x

section timeAux

/-- time intervals inside `(0,T)`, up to a null set -/
private lemma ta_restrict_le {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) : volume.restrict
    (Ioc s t) ≤ tm T := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl

/-- cylinders increase with the horizon -/
private lemma ta_Qm_le {T' : ℝ} (h : T' ≤ T) : Qm D T' ≤ Qm D T :=
  Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl h) le_rfl) le_rfl

/-- the `L²` seminorm increases with the measure -/
private lemma ta_n2_mono {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ ≤ ν) {f : α → ℝ}
    (hf : MemLp f 2 ν) : n2 μ f ≤ n2 ν f :=
  ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_measure f h)

/-- time slices of an `L²(Q)` function are integrable -/
private lemma ta_int {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) :
    ∀ᵐ x ∂om D, IntegrableOn (fun r => G r x) (Ioc 0 T) := by
  filter_upwards [(hG.integrable (by norm_num)).prod_left_ae] with x hx
  exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hx

/-- a.e. equality on the cylinder from a.e. equality of almost all slices -/
private lemma ta_ae_of_slice {F F' : ℝ → E d → ℝ}
    (hF : AEStronglyMeasurable (uncurry F) (Qm D T))
    (hF' : AEStronglyMeasurable (uncurry F') (Qm D T))
    (h : ∀ᵐ t ∂tm T, F t =ᵐ[om D] F' t) : uncurry F =ᵐ[Qm D T] uncurry F' := by
  refine hF.ae_eq_mk.trans (EventuallyEq.trans ?_ hF'.ae_eq_mk.symm)
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hF.stronglyMeasurable_mk.measurable
    hF'.stronglyMeasurable_mk.measurable)).mpr ?_
  filter_upwards [h, ae_slice hF.ae_eq_mk, ae_slice hF'.ae_eq_mk] with t h0 h1 h2
  filter_upwards [h0, h1, h2] with x h0 h1 h2
  exact h1.symm.trans (h0.trans h2)

/-- integrals over moving time intervals are jointly measurable -/
private lemma ta_meas {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) {S : ℝ}
    {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ t ∈ Ioo 0 S, 0 ≤ a t ∧ b t ≤ T) :
    AEStronglyMeasurable (uncurry fun t x => ∫ r in Ioc (a t) (b t), G r x) (Qm D S) := by
  have hm := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae := hG.aestronglyMeasurable.ae_eq_mk
  set G' := hG.aestronglyMeasurable.mk (uncurry G)
  have hh : Measurable (fun q : (ℝ × E d) × ℝ =>
      (Ioc (a q.1.1) (b q.1.1)).indicator (fun r => G' (r, q.1.2)) q.2) := by
    change Measurable (({q : (ℝ × E d) × ℝ | a q.1.1 < q.2 ∧ q.2 ≤ b q.1.1}).indicator
      (fun q => G' (q.2, q.1.2)))
    exact (hm.comp (by fun_prop)).indicator
      ((measurableSet_lt (by fun_prop) measurable_snd).inter
        (measurableSet_le measurable_snd (by fun_prop)))
  have h1 : StronglyMeasurable
      (fun y : ℝ × E d => ∫ r in Ioc (a y.1) (b y.1), G' (r, y.2)) := by
    simpa only [← integral_indicator measurableSet_Ioc] using
      hh.stronglyMeasurable.integral_prod_right' (ν := volume)
  refine h1.aestronglyMeasurable.congr ?_
  have h2 : ∀ᵐ x ∂om D, ∀ᵐ r ∂tm T, G r x = G' (r, x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae)
  have h3 : ∀ᵐ y ∂Qm D S, ∀ᵐ r ∂tm T, G r y.2 = G' (r, y.2) :=
    Measure.quasiMeasurePreserving_snd.ae h2
  have h4 : ∀ᵐ y ∂Qm D S, y.1 ∈ Ioo 0 S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h3, h4] with y h3 h4
  exact (integral_congr_ae (ae_mono (ta_restrict_le (hab _ h4).1 (hab _ h4).2) h3)).symm

/-- Minkowski's integral inequality in `L²`, over a finite measure -/
private lemma ta_mink {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α}
    {μ : Measure β} [IsFiniteMeasure ν] [SFinite μ] {F : α → β → ℝ}
    (hF : MemLp (uncurry F) 2 (ν.prod μ)) : MemLp (fun x => ∫ r, F r x ∂ν) 2 μ ∧
      n2 μ (fun x => ∫ r, F r x ∂ν) ≤ ∫ r, n2 μ (F r) ∂ν := by
  have hsl : ∀ᵐ x ∂μ, MemLp (fun r => F r x) 2 ν := by
    filter_upwards [hF.aestronglyMeasurable.prod_swap.prodMk_left,
      hF.integrable_sq.prod_left_ae] with x h1 h2
    exact (memLp_two_iff_integrable_sq h1).mpr h2
  have hsl' : ∀ᵐ r ∂ν, MemLp (F r) 2 μ := by
    filter_upwards [hF.aestronglyMeasurable.prodMk_left,
      hF.integrable_sq.prod_right_ae] with r h1 h2
    exact (memLp_two_iff_integrable_sq h1).mpr h2
  have hm : AEStronglyMeasurable (fun x => ∫ r, F r x ∂ν) μ :=
    hF.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hI : MemLp (fun x => ∫ r, F r x ∂ν) 2 μ := by
    refine (memLp_two_iff_integrable_sq hm).mpr
      ((hF.integrable_sq.integral_prod_right.const_mul (ν.real univ)).mono (hm.pow 2) ?_)
    filter_upwards [hsl] with x hx
    have h1 := abs_integral_mul_le hx (memLp_const (1 : ℝ))
    simp only [mul_one] at h1
    have h2 : (∫ r, F r x ∂ν) ^ 2 ≤ (n2 ν (fun r => F r x) * n2 ν fun _ => (1 : ℝ)) ^ 2 :=
      sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    rw [mul_pow, n2_sq hx, n2_sq (memLp_const _)] at h2
    simp only [one_pow, integral_const, smul_eq_mul, mul_one] at h2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (h2.trans_eq (mul_comm _ _)).trans (le_abs_self _)
  refine ⟨hI, ?_⟩
  set I := fun x => ∫ r, F r x ∂ν
  have hFI : Integrable (fun p : α × β => F p.1 p.2 * I p.2) (ν.prod μ) := by
    refine imul (μ := ν.prod μ) hF (g := fun p => I p.2) ?_
    exact (memLp_two_iff_integrable_sq hI.aestronglyMeasurable.comp_snd).mpr
      (hI.integrable_sq.comp_snd ν)
  have hn : Integrable (fun r => n2 μ (F r)) ν := by
    have h1 : Integrable (fun r => n2 μ (F r) ^ 2) ν := by
      refine hF.integrable_sq.integral_prod_left.congr ?_
      filter_upwards [hsl'] with r hr
      rw [n2_sq hr]; rfl
    have h2 : AEStronglyMeasurable (fun r => n2 μ (F r)) ν :=
      h1.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable.congr
        (.of_forall fun r => Real.sqrt_sq (n2_nonneg _))
    exact ((memLp_two_iff_integrable_sq h2).mpr h1).integrable (by norm_num)
  have key : n2 μ I ^ 2 ≤ (∫ r, n2 μ (F r) ∂ν) * n2 μ I := by
    calc n2 μ I ^ 2 = ∫ x, ∫ r, F r x * I x ∂ν ∂μ := by
          rw [n2_sq hI]
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only [integral_mul_const, I, pow_two]
      _ = ∫ r, ∫ x, F r x * I x ∂μ ∂ν := (integral_integral_swap hFI).symm
      _ ≤ ∫ r, n2 μ (F r) * n2 μ I ∂ν := by
          refine integral_mono_ae hFI.integral_prod_left (hn.mul_const _) ?_
          filter_upwards [hsl'] with r hr
          exact (le_abs_self _).trans (abs_integral_mul_le hr hI)
      _ = _ := integral_mul_const _ _
  rcases (n2_nonneg (μ := μ) I).eq_or_lt with h0 | h0
  · rw [← h0]
    exact integral_nonneg fun r => n2_nonneg _
  · rw [pow_two] at key
    exact le_of_mul_le_mul_right key h0

/-- time shifts preserve the measure of cylinders -/
private lemma ta_shift_mp (D : C2Domain d) (r S : ℝ) :
    MeasurePreserving (Prod.map (fun t : ℝ => t + r) (id : E d → E d)) (Qm D S)
      ((volume.restrict (Ioo r (S + r))).prod (om D)) := by
  have h1 : MeasurePreserving (fun t : ℝ => t + r) (tm S) (volume.restrict (Ioo r (S + r))) := by
    have := (measurePreserving_add_right (volume : Measure ℝ) r).restrict_preimage
      (measurableSet_Ioo (a := r) (b := S + r))
    simpa using this
  exact h1.prod (.id _)

/-- a shifted cylinder inside the cylinder -/
private lemma ta_shift_le {r S : ℝ} (hr : 0 ≤ r) (hrS : S + r ≤ T) :
    (volume.restrict (Ioo r (S + r))).prod (om D) ≤ Qm D T :=
  Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo hr hrS) le_rfl) le_rfl

/-- time shifts of an `L²(Q)` function -/
private lemma ta_shift {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) {r S : ℝ}
    (hr : 0 ≤ r) (hrS : S + r ≤ T) : MemLp (uncurry fun t => G (t + r)) 2 (Qm D S) ∧
      n2 (Qm D S) (uncurry fun t => G (t + r)) ≤ n2 (Qm D T) (uncurry G) := by
  have h4 := hG.mono_measure (ta_shift_le hr hrS)
  refine ⟨h4.comp_measurePreserving (ta_shift_mp D r S), ?_⟩
  refine le_trans (le_of_eq ?_) (ta_n2_mono (ta_shift_le hr hrS) hG)
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving h4.aestronglyMeasurable (ta_shift_mp D r S))

/-- a time interval of a cylinder function, as a product measure -/
private lemma ta_restrict {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ T) :
    MemLp (uncurry G) 2 ((volume.restrict (Ioc s t)).prod (om D)) :=
  hG.mono_measure (Measure.prod_mono (ta_restrict_le hs ht) le_rfl)

/-- Fubini for a time integral tested in space -/
private lemma ta_swap {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) {η : E d → ℝ}
    (hη : MemLp η 2 (om D)) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    ∫ x in D.carrier, (∫ r in Ioc s t, G r x) * η x =
      ∫ r in Ioc s t, ∫ x in D.carrier, G r x * η x := by
  have h : Integrable (uncurry fun r x => G r x * η x)
      ((volume.restrict (Ioc s t)).prod (om D)) :=
    (imul hG (memLp_snd hη)).mono_measure
      (Measure.prod_mono (ta_restrict_le hs ht) le_rfl)
  rw [integral_integral_swap h]
  simp only [integral_mul_const]

/-- time integrals commute with weak derivatives -/
private lemma ta_weak {G P : ℝ → E d → ℝ} {i : Fin d} (h : D.IsSliceDeriv T i G P) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ T) : IsWeakPartialDerivOn D.carrier i
      (fun x => ∫ r in Ioc s t, G r x) (fun x => ∫ r in Ioc s t, P r x) := by
  obtain ⟨hG, hP, hw⟩ := sliceDeriv_iff.mp h
  intro ψ hψ
  have hψ' := C1c.of_test hψ
  rw [ta_swap hG (hψ'.memLp_pd i _) hs ht, ta_swap hP (hψ'.memLp _) hs ht, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (ta_restrict_le hs ht) hw] with r hr
  exact hr ψ hψ

/-- the square of a primitive, in one variable -/
private lemma ta_sq {g : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t) (hg : IntegrableOn g (Ioc 0 t)) :
    (c + ∫ r in Ioc 0 t, g r) ^ 2 =
      c ^ 2 + 2 * ∫ s in Ioc 0 t, (c + ∫ r in Ioc 0 s, g r) * g s := by
  have hg' : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hg
  let v (s : ℝ) := c + ∫ r in (0 : ℝ)..s, g r
  have hv : AbsolutelyContinuousOnInterval v 0 t :=
    (isometry_add_left c).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hg'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have h := hv.integral_deriv_mul_eq_sub hv
  rw [intervalIntegral.integral_of_le ht] at h
  have h2 : ∫ s in Ioc 0 t, (deriv v s * v s + v s * deriv v s) =
      ∫ s in Ioc 0 t, 2 * ((c + ∫ r in Ioc 0 s, g r) * g s) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hg'.ae_hasDerivAt_integral] with s hs hd
    have hsu : s ∈ uIcc 0 t := by
      rw [uIcc_of_le ht]
      exact ⟨hs.1.le, hs.2⟩
    have hvd : HasDerivAt v (g s) s := (hd hsu 0 left_mem_uIcc).const_add c
    rw [hvd.deriv, ← intervalIntegral.integral_of_le hs.1.le]
    ring
  rw [h2, integral_const_mul] at h
  simp only [v, intervalIntegral.integral_same, add_zero, intervalIntegral.integral_of_le ht] at h
  linarith

/-- splitting a time integral -/
private lemma ta_split {g : ℝ → ℝ} {a b c : ℝ} (hg : IntegrableOn g (Ioc 0 T)) (ha : 0 ≤ a)
    (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ T) :
    ∫ r in Ioc a c, g r = (∫ r in Ioc a b, g r) + ∫ r in Ioc b c, g r := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hg.mono_set (Ioc_subset_Ioc ha (hbc.trans hc)))
    (hg.mono_set (Ioc_subset_Ioc (ha.trans hab) hc))

/-- time integrals of an `L²(Q)` function are in `L²(Ω)`, with Minkowski's bound -/
private lemma ta_integral {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ T) : MemLp (fun x => ∫ r in Ioc s t, G r x) 2 (om D) ∧
      n2 (om D) (fun x => ∫ r in Ioc s t, G r x) ≤ ∫ r in Ioc s t, n2 (om D) (G r) :=
  ta_mink (ta_restrict hG hs ht)

/-- a shifted time integral -/
private lemma ta_int_shift (g : ℝ → ℝ) (a b h : ℝ) :
    ∫ r in Ioc a b, g (r + h) = ∫ r in Ioc (a + h) (b + h), g r := by
  have := (measurePreserving_add_right (volume : Measure ℝ) h).setIntegral_preimage_emb
    (measurableEmbedding_addRight h) g (Ioc (a + h) (b + h))
  simpa using this

/-- integrability of a shifted slice -/
private lemma ta_int_shift_int {g : ℝ → ℝ} {h t : ℝ} (hg : IntegrableOn g (Ioc 0 T)) (hh : 0 ≤ h)
    (ht : t + h ≤ T) : IntegrableOn (fun r => g (r + h)) (Ioc 0 t) := by
  have := ((measurePreserving_add_right (volume : Measure ℝ) h).integrableOn_comp_preimage
    (measurableEmbedding_addRight h) (f := g) (s := Ioc h (t + h))).mpr
    (hg.mono_set (Ioc_subset_Ioc hh ht))
  simpa [Function.comp_def] using this

end timeAux

section prim
variable {f₀ : E d → ℝ} {g f : ℝ → E d → ℝ}

/-- slices of a primitive are in `L²(Ω)`, for every time -/
private lemma prim_memLp (hp : D.IsTimePrimitive T f₀ g f) (hf₀ : MemLp f₀ 2 (om D)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : MemLp (f t) 2 (om D) := by
  have hg := hp.1
  rw [cyl_eq] at hg
  refine (hf₀.add (ta_integral hg le_rfl ht.2).1).ae_eq ?_
  filter_upwards [hp.2 t ht] with x hx
  exact hx.symm

/-- the increment of a primitive -/
private lemma prim_sub (hp : D.IsTimePrimitive T f₀ g f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    (fun x => f t x - f s x) =ᵐ[om D] fun x => ∫ r in Ioc s t, g r x := by
  have hg := hp.1
  rw [cyl_eq] at hg
  filter_upwards [hp.2 t ⟨hs.trans hst, ht⟩, hp.2 s ⟨hs, hst.trans ht⟩, ta_int hg] with x h1 h2 h3
  rw [h1, h2, ta_split h3 le_rfl hs hst ht]
  ring

/-- Minkowski: the norm of a time integral -/
private lemma n2_integral_le {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ T) : MemLp (fun x => ∫ r in Ioc s t, G r x) 2 (om D) ∧
      n2 (om D) (fun x => ∫ r in Ioc s t, G r x) ≤ ∫ r in Ioc s t, n2 (om D) (G r) :=
  ta_integral hG hs ht

/-- the initial slice of a primitive -/
private lemma prim_zero (hp : D.IsTimePrimitive T f₀ g f) (hT : 0 ≤ T) : f 0 =ᵐ[om D] f₀ := by
  filter_upwards [hp.2 0 ⟨le_rfl, hT⟩] with x hx
  simpa using hx

/-- **Energy identity** for a primitive. -/
private lemma prim_energy (hp : D.IsTimePrimitive T f₀ g f) (hf₀ : MemLp f₀ 2 (om D))
    (hf : MemLp (uncurry f) 2 (Qm D T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    n2 (om D) (f t) ^ 2 =
      n2 (om D) f₀ ^ 2 + 2 * ∫ s in Ioc 0 t, ∫ x in D.carrier, f s x * g s x := by
  have hg := hp.1
  rw [cyl_eq] at hg
  have hV : uncurry f =ᵐ[Qm D T]
      uncurry fun s x => f₀ x + ∫ r in Ioc 0 s, g r x := by
    refine ta_ae_of_slice hf.aestronglyMeasurable (hf₀.aestronglyMeasurable.comp_snd.add
      (ta_meas hg measurable_const measurable_id fun s hs => ⟨le_rfl, hs.2.le⟩)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hp.2 s ⟨hs.1.le, hs.2.le⟩
  have hV' : ∀ᵐ x ∂om D, ∀ᵐ s ∂tm T, f s x = f₀ x + ∫ r in Ioc 0 s, g r x :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hV)
  have hfg : Integrable (uncurry fun s x => f s x * g s x)
      ((volume.restrict (Ioc 0 t)).prod (om D)) :=
    (imul hf hg).mono_measure (Measure.prod_mono (ta_restrict_le le_rfl ht.2) le_rfl)
  have hfg' : Integrable (fun x => ∫ s in Ioc 0 t, f s x * g s x) (om D) :=
    hfg.integral_prod_right
  rw [n2_sq (prim_memLp hp hf₀ ht), n2_sq hf₀, integral_integral_swap hfg, ← integral_const_mul,
    ← integral_add hf₀.integrable_sq (hfg'.const_mul 2)]
  refine integral_congr_ae ?_
  filter_upwards [hp.2 t ht, hV', ta_int hg] with x h1 h2 h3
  rw [h1, ta_sq ht.1 (h3.mono_set (Ioc_subset_Ioc_right ht.2))]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (ta_restrict_le le_rfl ht.2) h2] with s hs
  rw [hs]

/-- the shifted difference of a primitive is a primitive -/
private lemma prim_shift (hp : D.IsTimePrimitive T f₀ g f) (hf : MemLp (uncurry f) 2 (Qm D T))
    {h : ℝ} (hh : 0 < h) (hhT : h < T) :
    D.IsTimePrimitive (T - h) (fun x => f h x - f₀ x) (fun t x => g (t + h) x - g t x)
      (fun t x => f (t + h) x - f t x) ∧
    MemLp (uncurry fun t x => f (t + h) x - f t x) 2 (Qm D (T - h)) := by
  have hg := hp.1
  rw [cyl_eq] at hg
  have hsub {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
      MemLp (uncurry fun t x => F (t + h) x - F t x) 2 (Qm D (T - h)) :=
    (ta_shift hF hh.le (by linarith)).1.sub (hF.mono_measure (ta_Qm_le (by linarith)))
  refine ⟨⟨by rw [cyl_eq]; exact hsub hg, fun t ht => ?_⟩, hsub hf⟩
  have htT : t + h ≤ T := by linarith [ht.2]
  filter_upwards [hp.2 (t + h) ⟨by linarith [ht.1], htT⟩, hp.2 t ⟨ht.1, by linarith⟩,
    hp.2 h ⟨hh.le, hhT.le⟩, ta_int hg] with x h1 h2 h3 h4
  rw [h1, h2, h3, integral_sub (ta_int_shift_int h4 hh.le htT)
    (h4.mono_set (Ioc_subset_Ioc_right (by linarith))), ta_int_shift (fun r => g r x), zero_add,
    ta_split h4 le_rfl hh.le (by linarith [ht.1]) htT]
  ring

end prim

section avg
variable {G : ℝ → E d → ℝ}

/-- averages of an `L²(Q)` function -/
private lemma avg_memLp (hG : MemLp (uncurry G) 2 (Qm D T)) {h : ℝ} (hh : 0 < h) (hhT : h < T) :
    MemLp (uncurry (avg h G)) 2 (Qm D (T - h)) ∧
      n2 (Qm D (T - h)) (uncurry (avg h G)) ≤ n2 (Qm D T) (uncurry G) := by
  have _ := hhT
  let ν : Measure ℝ := volume.restrict (Ioc 0 h)
  let F (r : ℝ) (y : ℝ × E d) : ℝ := G (y.1 + r) y.2
  have hsh {r : ℝ} (hr : r ∈ Ioc 0 h) := ta_shift hG (S := T - h) hr.1.le (by linarith [hr.2])
  have hqm : QuasiMeasurePreserving (fun p : ℝ × ℝ × E d => (p.2.1 + p.1, p.2.2))
      (ν.prod (Qm D (T - h))) (Qm D T) := by
    refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
    rw [Measure.map_apply (by fun_prop) hN, Measure.measure_prod_null (hN.preimage (by fun_prop))]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (ta_shift_mp D r (T - h)).quasiMeasurePreserving.preimage_null
      (Measure.absolutelyContinuous_of_le (ta_shift_le hr.1.le (by linarith [hr.2])) h0)
  have hFm : AEStronglyMeasurable (uncurry F) (ν.prod (Qm D (T - h))) :=
    hG.aestronglyMeasurable.comp_quasiMeasurePreserving hqm
  have hν : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hF : MemLp (uncurry F) 2 (ν.prod (Qm D (T - h))) := by
    refine (memLp_two_iff_integrable_sq hFm).mpr ((integrable_prod_iff (hFm.pow 2)).mpr ⟨?_, ?_⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hsh hr).1.integrable_sq
    · refine Integrable.of_bound (C := n2 (Qm D T) (uncurry G) ^ 2)
        (hFm.pow 2).norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have h1 := n2_sq (hsh hr).1
      have h2 : ∫ y, ‖(uncurry F ^ 2) (r, y)‖ ∂Qm D (T - h) =
          n2 (Qm D (T - h)) (uncurry fun t => G (t + r)) ^ 2 := by
        rw [h1]
        refine integral_congr_ae (.of_forall fun y => ?_)
        exact Real.norm_of_nonneg (sq_nonneg _)
      rw [h2, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (n2_nonneg _) (hsh hr).2 2
  obtain ⟨h1, h2⟩ := ta_mink hF
  have he : uncurry (avg h G) = fun y => h⁻¹ * ∫ r, F r y ∂ν := by
    ext ⟨t, x⟩
    have := ta_int_shift (fun r => G r x) 0 h t
    simp only [zero_add] at this
    simp only [uncurry, avg, F, ν, add_comm t, this]
  rw [he, n2_const_mul, abs_of_pos (inv_pos.mpr hh)]
  refine ⟨h1.const_mul _, ?_⟩
  rw [inv_mul_le_iff₀ hh]
  refine h2.trans ?_
  have h3 : ∫ r, n2 (Qm D (T - h)) (F r) ∂ν ≤ ∫ _, n2 (Qm D T) (uncurry G) ∂ν := by
    refine integral_mono_of_nonneg (.of_forall fun r => n2_nonneg _) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hsh hr).2
  refine h3.trans (le_of_eq ?_)
  simp [ν, hh.le]

/-- slice bound for averages, for every time -/
private lemma avg_slice (hG : MemLp (uncurry G) 2 (Qm D T)) {h : ℝ} (hh : 0 < h) {t : ℝ}
    (ht : 0 ≤ t) (htT : t + h ≤ T) : MemLp (avg h G t) 2 (om D) ∧
      n2 (om D) (avg h G t) ≤ h⁻¹ * ∫ s in Ioc t (t + h), n2 (om D) (G s) := by
  obtain ⟨h1, h2⟩ := ta_integral hG ht htT
  refine ⟨h1.const_mul _, ?_⟩
  change n2 (om D) (fun x => h⁻¹ * ∫ s in Ioc t (t + h), G s x) ≤ _
  rw [n2_const_mul, abs_of_pos (inv_pos.mpr hh)]
  gcongr

/-- averages are primitives of difference quotients -/
private lemma avg_prim (hG : MemLp (uncurry G) 2 (Qm D T)) {h : ℝ} (hh : 0 < h) (hhT : h < T) :
    D.IsTimePrimitive (T - h) (avg h G 0) (fun t x => h⁻¹ * (G (t + h) x - G t x)) (avg h G) := by
  have _ := hhT
  refine ⟨?_, fun t ht => ?_⟩
  · rw [cyl_eq]
    exact ((ta_shift hG hh.le (by linarith)).1.sub
      (hG.mono_measure (ta_Qm_le (by linarith)))).const_mul _
  · have htT : t + h ≤ T := by linarith [ht.2]
    filter_upwards [ta_int hG] with x hx
    rw [integral_const_mul, integral_sub (ta_int_shift_int hx hh.le htT)
      (hx.mono_set (Ioc_subset_Ioc_right (by linarith))), ta_int_shift (fun r => G r x)]
    have h1 := ta_split hx le_rfl ht.1 (by linarith : t ≤ t + h) htT
    have h2 := ta_split hx le_rfl hh.le (by linarith [ht.1] : h ≤ t + h) htT
    simp only [avg, zero_add]
    rw [← mul_add]
    congr 1
    linarith

/-- averages commute with slice derivatives -/
private lemma avg_sliceDeriv {P : ℝ → E d → ℝ} {i : Fin d} (hG : D.IsSliceDeriv T i G P) {h : ℝ}
    (hh : 0 < h) (hhT : h < T) : D.IsSliceDeriv (T - h) i (avg h G) (avg h P) := by
  obtain ⟨h1, h2, _⟩ := sliceDeriv_iff.mp hG
  refine sliceDeriv_iff.mpr ⟨(avg_memLp h1 hh hhT).1, (avg_memLp h2 hh hhT).1, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht ψ hψ
  have := ta_weak hG ht.1.le (by linarith [ht.2] : t + h ≤ T) ψ hψ
  simp only [avg, mul_assoc, integral_const_mul]
  rw [this, mul_neg]

end avg

section prim
variable {f₀ : E d → ℝ} {g f : ℝ → E d → ℝ}

/-- the difference quotient of a primitive is the average of its derivative -/
private lemma prim_quot (hp : D.IsTimePrimitive T f₀ g f) {h : ℝ} (hh : 0 < h) (hhT : h < T) {t : ℝ}
    (ht : t ∈ Icc 0 (T - h)) :
    (fun x => h⁻¹ * (f (t + h) x - f t x)) =ᵐ[om D] avg h g t := by
  have _ := hhT
  filter_upwards [prim_sub hp ht.1 (by linarith : t ≤ t + h) (by linarith [ht.2])] with x hx
  rw [hx, avg]

/-- time difference quotients are controlled by the time derivative -/
private lemma prim_diffquot_le (hp : D.IsTimePrimitive T f₀ g f)
    (hf : MemLp (uncurry f) 2 (Qm D T)) {h : ℝ} (hh : 0 < h) (hhT : h < T) :
    n2 (Qm D (T - h)) (uncurry fun t x => f (t + h) x - f t x) ≤
      h * n2 (Qm D T) (uncurry g) := by
  have hg := hp.1
  rw [cyl_eq] at hg
  obtain ⟨h1, h2⟩ := avg_memLp hg hh hhT
  have h3 : (uncurry fun t x => f (t + h) x - f t x) =ᵐ[Qm D (T - h)]
      uncurry fun t x => h * avg h g t x := by
    refine ta_ae_of_slice (prim_shift hp hf hh hhT).2.aestronglyMeasurable
      (h1.const_mul h).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    filter_upwards [prim_quot hp hh hhT ⟨ht.1.le, ht.2.le⟩] with x hx
    rw [← hx, mul_inv_cancel_left₀ hh.ne']
  rw [n2_congr h3]
  change n2 _ (fun y => h * uncurry (avg h g) y) ≤ _
  rw [n2_const_mul, abs_of_pos hh]
  gcongr

/-- a slice derivative of a primitive is the primitive of the slice derivatives -/
private lemma prim_sliceDeriv (hp : D.IsTimePrimitive T f₀ g f) (hf₀ : MemLp f₀ 2 (om D))
    {i : Fin d}
    {F₀ : E d → ℝ} (hF₀ : MemLp F₀ 2 (om D)) (hw : IsWeakPartialDerivOn D.carrier i f₀ F₀)
    {F P : ℝ → E d → ℝ} (hF : D.IsSliceDeriv T i f F) (hP : D.IsSliceDeriv T i g P) :
    ∀ᵐ t ∂tm T, F t =ᵐ[om D] fun x => F₀ x + ∫ s in Ioc 0 t, P s x := by
  obtain ⟨_, hF2, hF3⟩ := sliceDeriv_iff.mp hF
  obtain ⟨hg, hP2, _⟩ := sliceDeriv_iff.mp hP
  filter_upwards [slice_memLp hF2, hF3, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  have hI := (ta_integral hP2 le_rfl ht.2.le).1
  have hI' := (ta_integral hg le_rfl ht.2.le).1
  refine ae_eq_of_test h1 (hF₀.add hI) fun ψ hψ => ?_
  have hψ' := C1c.of_test hψ
  have h3 := h2 ψ hψ
  have h4 := hw ψ hψ
  have h5 := ta_weak hP le_rfl ht.2.le ψ hψ
  have h6 : ∫ x in D.carrier, f t x * partialDeriv i ψ x = ∫ x in D.carrier,
      (f₀ x * partialDeriv i ψ x + (∫ s in Ioc 0 t, g s x) * partialDeriv i ψ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hp.2 t ⟨ht.1.le, ht.2.le⟩] with x hx
    rw [hx, add_mul]
  rw [integral_add (imul hf₀ (hψ'.memLp_pd i _)) (imul hI' (hψ'.memLp_pd i _))] at h6
  simp only [add_mul]
  rw [integral_add (imul hF₀ (hψ'.memLp _)) (imul hI (hψ'.memLp _))]
  linarith

end prim

section avgAux
variable {G : ℝ → E d → ℝ}

/-- averages converge in `L²` on shorter cylinders -/
private lemma ta_avg_lim (hG : MemLp (uncurry G) 2 (Qm D T)) {S : ℝ} (hS : S < T) :
    Tendsto (fun h => n2 (Qm D S) (uncurry fun t x => avg h G t x - G t x))
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set m := √((Qm D S).real univ)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  obtain ⟨φ, hφc, hφ, hφ', hφ2⟩ := hG.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ε := ENNReal.ofReal (ε / 4)) (by simpa using hε)
  let φ' : ℝ → E d → ℝ := fun t x => φ (t, x)
  have hφ2' : MemLp (uncurry φ') 2 (Qm D T) := hφ2
  have hd : MemLp (uncurry fun t x => G t x - φ' t x) 2 (Qm D T) := hG.sub hφ2
  have hdn : n2 (Qm D T) (uncurry fun t x => G t x - φ' t x) ≤ ε / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hφ
  set c := ε / (4 * (m + 1))
  have hc : 0 < c := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp
    (hφc.uniformContinuous_of_continuous hφ') c hc
  have hST : Qm D S ≤ Qm D T := ta_Qm_le hS.le
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.mpr hS))] with h hh
  have h0 : 0 < h := hh.1
  have h1 : h < δ := hh.2.trans_le (min_le_left _ _)
  have h2 : S ≤ T - h := by linarith [hh.2.trans_le (min_le_right δ (T - S))]
  have hav {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
      MemLp (uncurry (avg h F)) 2 (Qm D S) ∧
        n2 (Qm D S) (uncurry (avg h F)) ≤ n2 (Qm D T) (uncurry F) := by
    by_cases hhT : h < T
    · obtain ⟨h3, h4⟩ := avg_memLp hF h0 hhT
      exact ⟨h3.mono_measure (ta_Qm_le h2), (ta_n2_mono (ta_Qm_le h2) h3).trans h4⟩
    · have : Qm D S = 0 := by
        rw [Qm, tm, Ioo_eq_empty (by linarith), Measure.restrict_empty, Measure.zero_prod]
      rw [this]
      exact ⟨by simp [MemLp], by simp [n2]⟩
  have hφh (t : ℝ) (x : E d) : |avg h φ' t x - φ' t x| ≤ c := by
    have hi : IntegrableOn (fun s => φ (s, x)) (Ioc t (t + h)) :=
      (hφ'.comp (by fun_prop : Continuous fun s : ℝ => (s, x))).integrableOn_Ioc
    have h3 : avg h φ' t x - φ' t x = h⁻¹ * ∫ s in Ioc t (t + h), (φ (s, x) - φ (t, x)) := by
      rw [integral_sub hi (integrable_const _)]
      simp [avg, φ', h0.le]
      field_simp
    have h4 : ‖∫ s in Ioc t (t + h), (φ (s, x) - φ (t, x))‖ ≤ c * volume.real (Ioc t (t + h)) := by
      refine norm_setIntegral_le_of_norm_le_const (by simp) fun s hs => ?_
      refine (hδ' (a := (s, x)) (b := (t, x)) ?_).le
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos (by linarith [hs.1])]
      exact max_lt (by linarith [hs.2]) hδ
    rw [h3, abs_mul, abs_of_pos (inv_pos.mpr h0), inv_mul_le_iff₀ h0, mul_comm h]
    simpa [h0.le] using h4
  have hsum : (uncurry fun t x => avg h G t x - G t x) =ᵐ[Qm D S] fun y =>
      uncurry (avg h fun t x => G t x - φ' t x) y +
        (uncurry (fun t x => avg h φ' t x - φ' t x) y -
          uncurry (fun t x => G t x - φ' t x) y) := by
    have h3 : ∀ᵐ y ∂Qm D S, IntegrableOn (fun r => G r y.2) (Ioc 0 T) :=
      Measure.quasiMeasurePreserving_snd.ae (ta_int hG)
    have h4 : ∀ᵐ y ∂Qm D S, y.1 ∈ Ioo 0 S :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h3, h4] with ⟨t, x⟩ h3 h4
    have hi : IntegrableOn (fun s => φ (s, x)) (Ioc t (t + h)) :=
      (hφ'.comp (by fun_prop : Continuous fun s : ℝ => (s, x))).integrableOn_Ioc
    have h5 := integral_sub (h3.mono_set (Ioc_subset_Ioc h4.1.le (by linarith [h4.2]))) hi
    simp only [uncurry, avg, φ', h5]
    ring
  have hu : MemLp (uncurry fun t x => avg h φ' t x - φ' t x) 2 (Qm D S) :=
    (hav hφ2').1.sub (hφ2.mono_measure hST)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (n2_nonneg _), n2_congr hsum]
  have e1 := n2_add_le (hav hd).1 (hu.sub (hd.mono_measure hST))
  have e2 := n2_sub_le hu (hd.mono_measure hST)
  have e3 := (hav hd).2.trans hdn
  have e4 := (ta_n2_mono hST hd).trans hdn
  have e5 : n2 (Qm D S) (uncurry fun t x => avg h φ' t x - φ' t x) ≤ c * m :=
    n2_le_of_abs_le hc.le (.of_forall fun y => hφh y.1 y.2)
  have e6 : c * m ≤ ε / 4 := by
    simp only [c]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine (e1.trans (add_le_add le_rfl e2)).trans_lt ?_
  linarith

/-- an almost everywhere statement on all shorter time intervals -/
private lemma ta_ae_of_lt {p : ℝ → Prop} (h : ∀ S < T, ∀ᵐ t ∂tm S, p t) : ∀ᵐ t ∂tm T, p t := by
  have h1 : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ Ioo 0 (T - 1 / ((n : ℝ) + 1)) → p t :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Ioo).mp
      (h _ (sub_lt_self _ Nat.one_div_pos_of_nat))
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (h1.mono fun t ht hT => ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hT.2)
  exact ht n ⟨hT.1, by linarith⟩

/-- the averages along a sequence, as an `L²` limit on a shorter cylinder -/
private lemma ta_avg_L2Lim (hG : MemLp (uncurry G) 2 (Qm D T)) {S : ℝ} (hS : S < T)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0)) (hu' : ∀ k, 0 < u k ∧ u k < T ∧ S ≤ T - u k) :
    L2Lim (Qm D S) (fun k => uncurry (avg (u k) G)) (uncurry G) :=
  ⟨fun k => (avg_memLp hG (hu' k).1 (hu' k).2.1).1.mono_measure (ta_Qm_le (hu' k).2.2),
    hG.mono_measure (ta_Qm_le hS.le), (ta_avg_lim hG hS).comp hu⟩

/-- a sequence of admissible steps with a prescribed eventual property -/
private lemma ta_seq {S : ℝ} (hS : S < T) (hT : 0 < T) {p : ℝ → Prop}
    (h : ∀ᶠ h in 𝓝[>] (0 : ℝ), p h) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧ (∀ k, 0 < u k ∧ u k < T ∧ S ≤ T - u k) ∧
      ∀ k, p (u k) := by
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (0 < h ∧ h < T ∧ S ≤ T - h) ∧ p h := by
    filter_upwards [h, Ioo_mem_nhdsGT (lt_min hT (sub_pos.mpr hS))] with h h1 h2
    exact ⟨⟨h2.1, h2.2.trans_le (min_le_left _ _),
      by linarith [h2.2.trans_le (min_le_right T (T - S))]⟩, h1⟩
  obtain ⟨u, hu, hu'⟩ := exists_seq_forall_of_frequently h1.frequently
  exact ⟨u, hu, fun k => (hu' k).1, fun k => (hu' k).2⟩

/-- a countable family of test functions detecting weak derivatives -/
private lemma ta_tests (D : C2Domain d) (i : Fin d) : ∃ e : ℕ → E d → ℝ,
    (∀ n, IsTestFunctionOn D.carrier (e n)) ∧ ∀ u v, MemLp u 2 (om D) → MemLp v 2 (om D) →
      (∀ n, ∫ x in D.carrier, u x * partialDeriv i (e n) x = -∫ x in D.carrier, v x * e n x) →
        IsWeakPartialDerivOn D.carrier i u v := by
  let S : Set (Lp ℝ 2 (om D) × Lp ℝ 2 (om D)) :=
    {g | ∃ (ψ : E d → ℝ) (h : IsTestFunctionOn D.carrier ψ),
      g = (((C1c.of_test h).memLp _).toLp ψ, ((C1c.of_test h).memLp_pd i _).toLp _)}
  have hz : IsTestFunctionOn D.carrier fun _ => (0 : ℝ) :=
    ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  have hne : S.Nonempty := ⟨_, _, hz, rfl⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 (om D)) := inferInstance
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 (om D) × Lp ℝ 2 (om D)) := inferInstance
  obtain ⟨c, hcS, hc, hcd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hcne : c.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨s, hs⟩ := hne
    have := hcd hs
    simp [h] at this
  obtain ⟨q, hq⟩ := hc.exists_eq_range hcne
  have hqS (n) : q n ∈ S := hcS (hq ▸ mem_range_self n)
  choose e he hqe using hqS
  refine ⟨e, he, fun u v hu hv h0 ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  have h1 : ∀ g ∈ closure c, inner ℝ (hu.toLp u) g.2 = -inner ℝ (hv.toLp v) g.1 := by
    intro g hg
    refine closure_minimal (t := {g : Lp ℝ 2 (om D) × Lp ℝ 2 (om D) |
      inner ℝ (hu.toLp u) g.2 = -inner ℝ (hv.toLp v) g.1}) ?_
      (isClosed_eq (continuous_const.inner continuous_snd)
        (continuous_const.inner continuous_fst).neg) hg
    rw [hq]
    rintro _ ⟨n, rfl⟩
    change inner ℝ (hu.toLp u) (q n).2 = -inner ℝ (hv.toLp v) (q n).1
    rw [hqe n, ← integral_mul_eq_inner hu, ← integral_mul_eq_inner hv, h0 n]
  have h2 := h1 _ (hcd ⟨ψ, hψ, rfl⟩)
  rwa [← integral_mul_eq_inner hu, ← integral_mul_eq_inner hv] at h2

/-- pairs `(ψ, ψ')` in `L²(Q)²`, vanishing near time `T`, with `ψ' = ∂ᵢψ` in the sense that they
can be used to test weak derivatives slice by slice -/
private def taPairs (D : C2Domain d) (T : ℝ) (i : Fin d) :
    Submodule ℝ ((ℝ × E d → ℝ) × (ℝ × E d → ℝ)) where
  carrier := {p | MemLp p.1 2 (Qm D T) ∧ MemLp p.2 2 (Qm D T) ∧
    (∃ S < T, ∀ t x, S ≤ t → p.1 (t, x) = 0 ∧ p.2 (t, x) = 0) ∧
    ∀ᵐ t ∂tm T, ∀ u v, MemLp u 2 (om D) → MemLp v 2 (om D) → IsWeakPartialDerivOn D.carrier i u v →
      ∫ x in D.carrier, u x * p.2 (t, x) = -∫ x in D.carrier, v x * p.1 (t, x)}
  zero_mem' := ⟨MemLp.zero, MemLp.zero, ⟨T - 1, by linarith, by simp⟩, by simp⟩
  add_mem' := by
    rintro p q ⟨p1, p2, ⟨S, hS, p3⟩, p4⟩ ⟨q1, q2, ⟨S', hS', q3⟩, q4⟩
    refine ⟨p1.add q1, p2.add q2, ⟨max S S', max_lt hS hS', fun t x ht => ?_⟩, ?_⟩
    · have h1 := p3 t x ((le_max_left _ _).trans ht)
      have h2 := q3 t x ((le_max_right _ _).trans ht)
      simp [h1, h2]
    · filter_upwards [p4, q4, slice_memLp (F := fun t x => p.1 (t, x)) p1,
        slice_memLp (F := fun t x => p.2 (t, x)) p2, slice_memLp (F := fun t x => q.1 (t, x)) q1,
        slice_memLp (F := fun t x => q.2 (t, x)) q2] with t h1 h2 a1 a2 b1 b2 u v hu hv hw
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add]
      rw [integral_add (imul hu a2) (imul hu b2), integral_add (imul hv a1) (imul hv b1),
        h1 u v hu hv hw, h2 u v hu hv hw]
      ring
  smul_mem' := by
    rintro c p ⟨p1, p2, ⟨S, hS, p3⟩, p4⟩
    refine ⟨p1.const_mul c, p2.const_mul c, ⟨S, hS, fun t x ht => ?_⟩, ?_⟩
    · simp [p3 t x ht]
    · filter_upwards [p4] with t h1 u v hu hv hw
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
      rw [integral_const_mul, integral_const_mul, h1 u v hu hv hw, mul_neg]

/-- integrals over a shorter cylinder of functions vanishing afterwards -/
private lemma ta_cut {S : ℝ} (hS : S < T) {F : ℝ × E d → ℝ} (h : ∀ t x, S ≤ t → F (t, x) = 0) :
    ∫ y, F y ∂Qm D T = ∫ y, F y ∂Qm D S := by
  rw [← cyl_eq, ← cyl_eq]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioo.prod D.isOpen.measurableSet)
    (prod_mono (Ioo_subset_Ioo le_rfl hS.le) le_rfl) ?_
  rintro ⟨t, x⟩ ⟨h1, h2⟩
  refine h t x (not_lt.mp fun h3 => h2 ⟨⟨h1.1.1, h3⟩, h1.2⟩)

end avgAux

section avg
variable {G : ℝ → E d → ℝ}

/-- a uniform slice bound for the averages passes to the function -/
private lemma avg_slice_bound (hG : MemLp (uncurry G) 2 (Qm D T)) {C : ℝ}
    (h : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂tm (T - h), n2 (om D) (avg h G t) ≤ C) :
    ∀ᵐ t ∂tm T, n2 (om D) (G t) ≤ C := by
  rcases le_or_gt T 0 with hT | hT
  · simp [tm, Ioo_eq_empty (not_lt.mpr hT)]
  refine ta_ae_of_lt fun S hS => ?_
  obtain ⟨u, hu, hu1, hu2⟩ := ta_seq hS hT h
  have hL := ta_avg_L2Lim hG hS hu hu1
  have hF (k : ℕ) : MemLp (uncurry fun t x => avg (u k) G t x - G t x) 2 (Qm D S) :=
    (hL.mem k).sub hL.mem_lim
  have hL' : L2Lim (tm S) (fun k t => n2 (om D) fun x => avg (u k) G t x - G t x) fun _ => 0 := by
    refine ⟨fun k => n2_slice_memLp (hF k), MemLp.zero', ?_⟩
    simp only [sub_zero]
    exact hL.lim.congr fun k => (n2_slice (hF k)).symm
  obtain ⟨φ, _, hφ⟩ := hL'.exists_ae
  have hb : ∀ᵐ t ∂tm S, ∀ k, n2 (om D) (avg (u k) G t) ≤ C ∧ MemLp (avg (u k) G t) 2 (om D) :=
    ae_all_iff.mpr fun k => Eventually.and (ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo le_rfl (hu1 k).2.2) le_rfl) (hu2 k)) (slice_memLp (hL.mem k))
  filter_upwards [hφ, hb, slice_memLp hL.mem_lim] with t h1 h2 h3
  have h4 := (h1.const_add C)
  rw [add_zero] at h4
  refine ge_of_tendsto' h4 fun k => ?_
  have h5 := n2_sub_le (h2 (φ k)).2 ((h2 (φ k)).2.sub h3)
  simp only [Pi.sub_apply, sub_sub_cancel] at h5
  exact h5.trans (add_le_add (h2 (φ k)).1 le_rfl)

/-- a uniform bound for slice derivatives of the averages gives a slice derivative -/
private lemma avg_deriv (hG : MemLp (uncurry G) 2 (Qm D T)) {i : Fin d} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ P, D.IsSliceDeriv (T - h) i (avg h G) P ∧
      n2 (Qm D (T - h)) (uncurry P) ≤ C) :
    ∃ P, D.IsSliceDeriv T i G P ∧ n2 (Qm D T) (uncurry P) ≤ C := by
  rcases le_or_gt T 0 with hT | hT
  · have h0 : Qm D T = 0 := by
      rw [Qm, tm, Ioo_eq_empty (not_lt.mpr hT), Measure.restrict_empty, Measure.zero_prod]
    refine ⟨fun _ _ => 0, sliceDeriv_iff.mpr ⟨hG, MemLp.zero', ?_⟩, ?_⟩
    · simp [tm, Ioo_eq_empty (not_lt.mpr hT)]
    · rw [h0]
      simpa [n2] using hC
  let V := taPairs D T i
  let ι : V →ₗ[ℝ] (ℝ × E d → ℝ) := (LinearMap.fst ℝ _ _).comp V.subtype
  let Λ : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => -∫ y, uncurry G y * v.1.2 y ∂Qm D T
      map_add' := fun v w => by
        simp only [Submodule.coe_add, Prod.snd_add, Pi.add_apply, mul_add]
        rw [integral_add (imul hG v.2.2.1) (imul hG w.2.2.1)]
        ring
      map_smul' := fun c v => by
        simp only [Submodule.coe_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          mul_left_comm _ c, RingHom.id_apply]
        rw [integral_const_mul, mul_neg] }
  have hΛ (v : V) : |Λ v| ≤ C * n2 (Qm D T) (ι v) := by
    obtain ⟨⟨a, b⟩, ha, hb, ⟨S, hS, h0⟩, hab⟩ := v
    have hST : Qm D S ≤ Qm D T := ta_Qm_le hS.le
    have hST' : tm S ≤ tm T := Measure.restrict_mono (Ioo_subset_Ioo le_rfl hS.le) le_rfl
    obtain ⟨u, hu, hu1, hu2⟩ := ta_seq hS hT h
    have hL := ta_avg_L2Lim hG hS hu hu1
    have hb' : MemLp b 2 (Qm D S) := MemLp.mono_measure hST hb
    have ha' : MemLp a 2 (Qm D S) := MemLp.mono_measure hST ha
    have hlim := (hL.integral_mul (L2Lim.const hb')).neg.abs
    change |-∫ y, uncurry G y * b y ∂Qm D T| ≤ C * n2 (Qm D T) a
    rw [ta_cut hS fun t x ht => mul_eq_zero_of_right _ (h0 t x ht).2]
    refine le_of_tendsto' hlim fun k => ?_
    obtain ⟨P, hP, hPC⟩ := hu2 k
    obtain ⟨_, hP2, hP3⟩ := sliceDeriv_iff.mp hP
    have hkS : Qm D S ≤ Qm D (T - u k) := ta_Qm_le (hu1 k).2.2
    have hP2' := hP2.mono_measure hkS
    have h3 : ∫ y, uncurry (avg (u k) G) y * b y ∂Qm D S =
        -∫ y, uncurry P y * a y ∂Qm D S := by
      rw [integral_prod _ (imul (hL.mem k) hb'), integral_prod _ (imul hP2' ha'), ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono hST' hab, slice_memLp (hL.mem k), slice_memLp hP2',
        ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (hu1 k).2.2) le_rfl) hP3]
        with t h1 h2 h3 h4
      exact h1 _ _ h2 h3 h4
    rw [h3, neg_neg]
    exact (abs_integral_mul_le hP2' ha').trans (mul_le_mul ((ta_n2_mono hkS hP2).trans hPC)
      (ta_n2_mono hST ha) (n2_nonneg _) hC)
  obtain ⟨g, hg, hgC, hgΛ⟩ := riesz_of_bound ι (fun v => v.2.1) Λ hΛ hC
  refine ⟨fun t x => g (t, x), sliceDeriv_iff.mpr ⟨hG, hg, ?_⟩, hgC⟩
  obtain ⟨e, he, hed⟩ := ta_tests D i
  have key : ∀ᵐ t ∂tm T, ∀ n, ∫ x in D.carrier, G t x * partialDeriv i (e n) x =
      -∫ x in D.carrier, g (t, x) * e n x := by
    refine ae_all_iff.mpr fun n => ta_ae_of_lt fun S hS => ?_
    have he' := C1c.of_test (he n)
    have m1 := memLp_snd (T := T) (he'.memLp_pd i (om D))
    have m2 := memLp_snd (T := T) (he'.memLp (om D))
    have hST' : tm S ≤ tm T := Measure.restrict_mono (Ioo_subset_Ioo le_rfl hS.le) le_rfl
    have i1 := integrable_slice_mul hG m1
    have i2 := integrable_slice_mul (F := fun t x => g (t, x)) hg m2
    have hz : (fun t => (∫ x in D.carrier, G t x * partialDeriv i (e n) x) +
        ∫ x in D.carrier, g (t, x) * e n x) =ᵐ[tm S] 0 := by
      refine ((i1.add i2).mono_measure hST').ae_eq_zero_of_forall_setIntegral_eq_zero
        fun s hs _ => ?_
      let θ : ℝ → ℝ := (s ∩ Iio S).indicator fun _ => 1
      have hsS := hs.inter (measurableSet_Iio (a := S))
      have hθ1 (t : ℝ) : |θ t| ≤ 1 := by
        by_cases ht : t ∈ s ∩ Iio S <;> simp [θ, ht]
      have hθm : Measurable θ := measurable_const.indicator hsS
      have hmem {η : E d → ℝ} (hη : MemLp (uncurry fun (_ : ℝ) x => η x) 2 (Qm D T)) :
          MemLp (fun y : ℝ × E d => θ y.1 * η y.2) 2 (Qm D T) :=
        memLp_mul_bdd (C := 1) (hθm.comp measurable_fst).aestronglyMeasurable
          (.of_forall fun y => hθ1 y.1) hη
      let v : V := ⟨(fun y => θ y.1 * e n y.2, fun y => θ y.1 * partialDeriv i (e n) y.2),
        hmem m2, hmem m1, ⟨S, hS, fun t x ht => by simp [θ, ht]⟩, by
          refine .of_forall fun t a b _ _ hw => ?_
          simp only [mul_left_comm _ (θ t)]
          rw [integral_const_mul, integral_const_mul, hw _ (he n), mul_neg]⟩
      have h1 : -∫ y, uncurry G y * (θ y.1 * partialDeriv i (e n) y.2) ∂Qm D T =
        ∫ y, g y * (θ y.1 * e n y.2) ∂Qm D T := hgΛ v
      rw [integral_prod _ (imul hG (hmem m1)), integral_prod _ (imul hg (hmem m2))] at h1
      simp only [uncurry, mul_left_comm _ (θ _), integral_const_mul] at h1
      have h2 (k : ℝ → ℝ) : ∫ t in Ioo 0 T, θ t * k t = ∫ t in s, k t ∂tm S := by
        have h3 : (fun t => θ t * k t) = (s ∩ Iio S).indicator k := by
          ext t
          by_cases ht : t ∈ s ∩ Iio S <;> simp [θ, ht]
        rw [h3, integral_indicator hsS, Measure.restrict_restrict hsS, tm,
          Measure.restrict_restrict hs]
        congr 2
        ext t
        simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨⟨a, b⟩, c, _⟩
          exact ⟨a, c, b⟩
        · rintro ⟨a, b, c⟩
          exact ⟨⟨a, c⟩, b, c.trans hS⟩
      rw [h2, h2] at h1
      have h3 := integral_add ((i1.mono_measure hST').restrict (s := s))
        ((i2.mono_measure hST').restrict (s := s))
      change ∫ t in s, ((∫ x in D.carrier, G t x * partialDeriv i (e n) x) +
        ∫ x in D.carrier, g (t, x) * e n x) ∂tm S = 0
      linarith
    filter_upwards [hz] with t ht
    exact eq_neg_of_add_eq_zero_left ht
  filter_upwards [key, slice_memLp hG, slice_memLp (F := fun t x => g (t, x)) hg] with t h1 h2 h3
  exact hed _ _ h2 h3 h1

end avg

end TimePrimitivePart

/-! ### The parabolic Neumann problem

Estimates for `∂ₜφ - Δφ = F` and for `∂ₜz - Δz + b(z) = Γ` with a function `b` that is monotone
up to a linear term. -/

section ParabolicPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-! #### Time intervals -/

/-- Lebesgue measure on an initial interval is dominated by the one on `(0,T)` -/
private lemma par_ioc_le {t : ℝ} (ht : t ≤ T) : volume.restrict (Ioc 0 t) ≤ tm T := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl

/-- null sets of a shorter interval -/
private lemma par_ae_mono {p : ℝ → Prop} (hp : ∀ᵐ t ∂tm T, p t) {T' : ℝ} (hT : T' ≤ T) :
    ∀ᵐ t ∂tm T', p t :=
  ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl) hp

/-- null sets are translation invariant -/
private lemma par_ae_shift {p : ℝ → Prop} (hp : ∀ᵐ t ∂tm T, p t) {h : ℝ} (hh : 0 ≤ h) :
    ∀ᵐ t ∂tm (T - h), p (t + h) := by
  rw [tm, ae_restrict_iff' measurableSet_Ioo] at *
  have := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hp
  filter_upwards [this] with t ht h1
  exact ht ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- shifted differences of an `L²(Q)` function -/
private lemma par_shift_mem {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) {h : ℝ}
    (hh : 0 < h) (hhT : h < T) :
    MemLp (uncurry fun t x => G (t + h) x - G t x) 2 (Qm D (T - h)) := by
  have h1 := (avg_prim hG hh hhT).1
  rw [cyl_eq] at h1
  convert h1.const_mul h using 1
  ext ⟨t, x⟩
  simp [uncurry, mul_inv_cancel_left₀ hh.ne']

/-- the space-time norm as an integral over `(0,T]` -/
private lemma par_sq_Ioc {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
    ∫ s in Ioc 0 T, n2 (om D) (F s) ^ 2 = n2 (Qm D T) (uncurry F) ^ 2 := by
  rw [integral_Ioc_eq_integral_Ioo, n2_sq_int hF]

/-- averages are additive -/
private lemma par_avg_sub {F G : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T))
    (hG : MemLp (uncurry G) 2 (Qm D T)) {h t : ℝ} (ht : 0 ≤ t) (htT : t + h ≤ T) :
    avg h (fun s x => F s x - G s x) t =ᵐ[om D] fun x => avg h F t x - avg h G t x := by
  have hle : volume.restrict (Ioc t (t + h)) ≤ tm T :=
    (Measure.restrict_mono (Ioc_subset_Ioc_left ht) le_rfl).trans (par_ioc_le htT)
  filter_upwards [(hF.integrable (by norm_num)).prod_left_ae,
    (hG.integrable (by norm_num)).prod_left_ae] with x h1 h2
  simp only [avg]
  rw [← mul_sub]
  congr 1
  exact integral_sub (h1.mono_measure hle) (h2.mono_measure hle)

/-! #### The weak equation on a slice -/

/-- differences of `L²` functions, in pointwise form -/
private lemma par_sub_mem {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : MemLp (fun x => f x - g x) 2 μ := hf.sub hg

/-- linearity of the `L²(Ω)` pairing -/
private lemma par_ip_sub {f g k : E d → ℝ} (hf : MemLp f 2 (om D)) (hg : MemLp g 2 (om D))
    (hk : MemLp k 2 (om D)) : ∫ x in D.carrier, (f x - g x) * k x =
      (∫ x in D.carrier, f x * k x) - ∫ x in D.carrier, g x * k x := by
  simp only [sub_mul]
  exact integral_sub (imul hf hk) (imul hg hk)

/-- the weak Neumann equation holds for `H¹` test functions -/
private lemma NEq.par_test {Dv : Fin d → E d → ℝ} {g : E d → ℝ} (h : NEq D Dv g fun _ _ => 0)
    (hg : MemLp g 2 (om D)) (hDv : ∀ i, MemLp (Dv i) 2 (om D)) {η : E d → ℝ}
    {Dη : Fin d → E d → ℝ} (hη : H1 D η Dη) :
    ∑ i, ∫ x in D.carrier, Dv i x * Dη i x = ∫ x in D.carrier, g x * η x := by
  obtain ⟨e, he, h0, h1⟩ := hη.approx
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ =>
    (L2Lim.const (hDv i)).integral_mul (h1 i))
    (((L2Lim.const hg).integral_mul h0).congr fun n => ?_)
  have := h (e n) (he n)
  simp only [zero_mul, Finset.sum_const_zero, integral_zero, add_zero] at this
  rw [← this, integral_finsetSum _ fun i _ => imul (hDv i) ((h1 i).mem n)]

/-- the difference of two weak Neumann equations -/
private lemma NEq.par_diff {Dv Dw : Fin d → E d → ℝ} {g g' : E d → ℝ} (h : NEq D Dv g fun _ _ => 0)
    (h' : NEq D Dw g' fun _ _ => 0) (hg : MemLp g 2 (om D)) (hg' : MemLp g' 2 (om D))
    (hDv : ∀ i, MemLp (Dv i) 2 (om D)) (hDw : ∀ i, MemLp (Dw i) 2 (om D)) {η : E d → ℝ}
    {Dη : Fin d → E d → ℝ} (hη : H1 D η Dη) :
    ∑ i, ∫ x in D.carrier, (Dv i x - Dw i x) * Dη i x =
      ∫ x in D.carrier, (g x - g' x) * η x := by
  rw [par_ip_sub hg hg' hη.mem, ← h.par_test hg hDv hη, ← h'.par_test hg' hDw hη,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => par_ip_sub (hDv i) (hDw i) (hη.memD i)

/-- energy identity for the difference of two solutions -/
private lemma NEq.par_diff_sq {v w : E d → ℝ} {Dv Dw : Fin d → E d → ℝ} {g g' : E d → ℝ}
    (h : NEq D Dv g fun _ _ => 0) (h' : NEq D Dw g' fun _ _ => 0) (hg : MemLp g 2 (om D))
    (hg' : MemLp g' 2 (om D)) (hv : H1 D v Dv) (hw : H1 D w Dw) :
    ∑ i, n2 (om D) (fun x => Dv i x - Dw i x) ^ 2 =
      ∫ x in D.carrier, (g x - g' x) * (v x - w x) := by
  rw [← h.par_diff h' hg hg' hv.memD hw.memD (hv.sub hw)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [n2_sq (par_sub_mem (hv.memD i) (hw.memD i))]
  simp only [pow_two]

/-! #### Energy estimates for primitives -/

/-- energy inequality for a primitive from a slice-wise dissipation inequality -/
private lemma par_energy {y₀ : E d → ℝ} {y yt : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ} {m : ℝ → ℝ}
    {c : ℝ} (hp : D.IsTimePrimitive T y₀ yt y) (hy₀ : MemLp y₀ 2 (om D))
    (hy : MemLp (uncurry y) 2 (Qm D T))
    (hD : ∀ i, MemLp (uncurry (Dy i)) 2 (Qm D T)) (hm : Integrable m (tm T))
    (h : ∀ᵐ s ∂tm T, 2 * ∫ x in D.carrier, y s x * yt s x ≤
      m s - c * ∑ i, n2 (om D) (Dy i s) ^ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    n2 (om D) (y t) ^ 2 + c * ∑ i, ∫ s in Ioc 0 t, n2 (om D) (Dy i s) ^ 2 ≤
      n2 (om D) y₀ ^ 2 + ∫ s in Ioc 0 t, m s := by
  have hle := par_ioc_le ht.2
  have hyt : MemLp (uncurry yt) 2 (Qm D T) := by
    have := hp.1
    rwa [cyl_eq] at this
  have i1 := (integrable_slice_mul hy hyt).mono_measure hle
  have i2 (i) := (n2_sq_integrable (hD i)).mono_measure hle
  have i3 := hm.mono_measure hle
  have i4 := (integrable_finsetSum Finset.univ fun i _ => i2 i).const_mul c
  have h1 := integral_mono_ae (i1.const_mul 2) (i3.sub i4) (ae_mono hle h)
  simp only [Pi.sub_apply] at h1
  rw [integral_sub i3 i4, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => i2 i] at h1
  rw [prim_energy hp hy₀ hy ht]
  linarith

/-- basic energy estimate -/
private lemma par_first {T : ℝ} (hT : 0 < T) {φ₀ : E d → ℝ} {φ φt F : ℝ → E d → ℝ}
    {Dφ : Fin d → ℝ → E d → ℝ} (hφ₀ : MemLp φ₀ 2 (om D)) (hp : D.IsTimePrimitive T φ₀ φt φ)
    (hD : ∀ i, D.IsSliceDeriv T i φ (Dφ i)) (hφ : MemLp (uncurry φ) 2 (Qm D T))
    (hF : MemLp (uncurry F) 2 (Qm D T))
    (heq : ∀ᵐ t ∂tm T, NEq D (fun i => Dφ i t) (fun x => F t x - φt t x) (fun _ _ => 0)) :
    ∑ i, n2 (Qm D T) (uncurry (Dφ i)) ^ 2 ≤
      n2 (om D) φ₀ ^ 2 / 2 +
        n2 (Qm D T) (uncurry F) * n2 (Qm D T) (uncurry φ) := by
  have hφt : MemLp (uncurry φt) 2 (Qm D T) := by
    have := hp.1
    rwa [cyl_eq] at this
  have hDm (i) := (sliceDeriv_iff.mp (hD i)).2.1
  have key := par_energy (c := 2) (Dy := Dφ) (m := fun s => 2 * ∫ x in D.carrier, F s x * φ s x)
    hp hφ₀ hφ hDm ((integrable_slice_mul hF hφ).const_mul 2) (by
      filter_upwards [heq, slice_H1 hD hφ, slice_memLp hF, slice_memLp hφt] with s h1 h2 h3 h4
      have h5 := h1.par_test (h3.sub h4) h2.memD h2
      rw [par_ip_sub h3 h4 h2.mem] at h5
      have h6 : ∑ i, n2 (om D) (Dφ i s) ^ 2 = ∑ i, ∫ x in D.carrier, Dφ i s x * Dφ i s x :=
        Finset.sum_congr rfl fun i _ => by rw [n2_sq (h2.memD i)]; simp only [pow_two]
      rw [h6, h5]
      simp only [mul_comm (φt s _)]
      linarith) (right_mem_Icc.mpr hT.le)
  simp only [par_sq_Ioc (hDm _)] at key
  rw [integral_const_mul, integral_Ioc_eq_integral_Ioo, ← integral_Q_mul hF hφ] at key
  have h1 := (le_abs_self _).trans (abs_integral_mul_le hF hφ)
  simp only [uncurry] at h1 key ⊢
  nlinarith [sq_nonneg (n2 (om D) (φ T))]

/-- a primitive whose energy grows at most linearly in its norm is Lipschitz at the initial time -/
private lemma par_lipschitz {y yt : ℝ → E d → ℝ} (hp : D.IsTimePrimitive T (fun _ => 0) yt y)
    (hy : MemLp (uncurry y) 2 (Qm D T)) {K : ℝ} (hK : 0 ≤ K)
    (hyK : ∀ᵐ s ∂tm T, ∫ x in D.carrier, y s x * yt s x ≤ K * n2 (om D) (y s)) {h : ℝ}
    (hh : h ∈ Icc 0 T) : n2 (om D) (y h) ≤ 2 * K * h := by
  have hyt : MemLp (uncurry yt) 2 (Qm D T) := by
    have := hp.1
    rwa [cyl_eq] at this
  have hbdd : BddAbove ((fun t => n2 (om D) (y t)) '' Icc 0 h) := by
    refine ⟨∫ r in Ioo 0 T, n2 (om D) (yt r), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have htT := ht.2.trans hh.2
    have h1 : y t =ᵐ[om D] fun x => ∫ r in Ioc 0 t, yt r x := by
      filter_upwards [hp.2 t ⟨ht.1, htT⟩] with x hx
      rw [hx, zero_add]
    change n2 (om D) (y t) ≤ _
    rw [n2_congr h1]
    refine (n2_integral_le hyt le_rfl htT).2.trans ?_
    exact integral_mono_measure (par_ioc_le htT) (.of_forall fun r => n2_nonneg _)
      ((n2_slice_memLp hyt).integrable (by norm_num))
  set M := sSup ((fun t => n2 (om D) (y t)) '' Icc 0 h) with hM
  have hle (t) (ht : t ∈ Icc 0 h) : n2 (om D) (y t) ≤ M := le_csSup hbdd ⟨t, ht, rfl⟩
  have hM0 : 0 ≤ M := (n2_nonneg _).trans (hle h (right_mem_Icc.mpr hh.1))
  have hsq (t) (ht : t ∈ Icc 0 h) : n2 (om D) (y t) ^ 2 ≤ 2 * K * h * M := by
    have h1 := par_energy (c := 0) (Dy := fun (_ : Fin d) _ _ => 0)
      (m := fun s => 2 * (K * n2 (om D) (y s))) hp MemLp.zero' hy (fun _ => MemLp.zero')
      ((((n2_slice_memLp hy).integrable (by norm_num)).const_mul K).const_mul 2)
      (hyK.mono fun s hs => by linarith) ⟨ht.1, ht.2.trans hh.2⟩
    rw [integral_const_mul, integral_const_mul, n2_zero] at h1
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 t)
      (f := fun s => n2 (om D) (y s)) (C := M) (by simp) fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (n2_nonneg _)]
        exact hle s ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [Real.volume_real_Ioc_of_le ht.1, sub_zero] at h2
    have h3 : ∫ s in Ioc 0 t, n2 (om D) (y s) ≤ M * h :=
      (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_left ht.2 hM0))
    nlinarith [mul_le_mul_of_nonneg_left h3 hK]
  have hMs : M ≤ √(2 * K * h * M) := by
    refine csSup_le ((nonempty_Icc.mpr hh.1).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact Real.le_sqrt_of_sq_le (hsq t ht)
  have hh0 := hh.1
  have h1 : M ^ 2 ≤ 2 * K * h * M := by
    rw [← Real.sq_sqrt (show 0 ≤ 2 * K * h * M by positivity)]
    exact pow_le_pow_left₀ hM0 hMs 2
  refine (hle h (right_mem_Icc.mpr hh.1)).trans ?_
  by_contra hcon
  push Not at hcon
  have : 0 < M := lt_of_le_of_lt (by positivity) hcon
  nlinarith

/-- the solution moves at most linearly away from a regular initial datum -/
private lemma par_init {φ₀ g₀ : E d → ℝ} {Dφ₀ : Fin d → E d → ℝ} {φ φt R : ℝ → E d → ℝ}
    {Dφ : Fin d → ℝ → E d → ℝ} {B K : ℝ} (hK : 0 ≤ K) (hφ₀ : H1 D φ₀ Dφ₀)
    (hg₀ : MemLp g₀ 2 (om D)) (heq₀ : NEq D Dφ₀ g₀ (fun _ _ => 0)) (hgB : n2 (om D) g₀ ≤ B)
    (hp : D.IsTimePrimitive T φ₀ φt φ) (hD : ∀ i, D.IsSliceDeriv T i φ (Dφ i))
    (hφ : MemLp (uncurry φ) 2 (Qm D T)) (hR : MemLp (uncurry R) 2 (Qm D T))
    (hRK : ∀ᵐ t ∂tm T, n2 (om D) (R t) ≤ K)
    (heq : ∀ᵐ t ∂tm T, NEq D (fun i => Dφ i t) (fun x => R t x - φt t x) (fun _ _ => 0))
    {h : ℝ} (hh : h ∈ Icc 0 T) :
    n2 (om D) (fun x => φ h x - φ₀ x) ≤ 2 * (B + K) * h := by
  have hφt : MemLp (uncurry φt) 2 (Qm D T) := by
    have := hp.1
    rwa [cyl_eq] at this
  have hB : 0 ≤ B := (n2_nonneg _).trans hgB
  refine par_lipschitz (y := fun t x => φ t x - φ₀ x) (yt := φt) ⟨hp.1, fun t ht => ?_⟩
    (hφ.sub (memLp_snd hφ₀.mem)) (add_nonneg hB hK) ?_ hh
  · filter_upwards [hp.2 t ht] with x hx
    rw [hx]; ring
  · filter_upwards [heq, slice_H1 hD hφ, slice_memLp hR, slice_memLp hφt, hRK] with s h1 h2 h3 h4 h5
    have h6 := h1.par_diff_sq heq₀ (par_sub_mem h3 h4) hg₀ h2 hφ₀
    have hy := par_sub_mem h2.mem hφ₀.mem
    rw [par_ip_sub (par_sub_mem h3 h4) hg₀ hy, par_ip_sub h3 h4 hy] at h6
    have h7 := (le_abs_self _).trans (abs_integral_mul_le h3 hy)
    have h8 := (neg_le_abs _).trans (abs_integral_mul_le hg₀ hy)
    have h9 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (n2 (om D) fun x => Dφ i s x - Dφ₀ i x)
    have h10 : 0 ≤ n2 (om D) fun x => φ s x - φ₀ x := n2_nonneg _
    have h11 := mul_le_mul_of_nonneg_right h5 h10
    have h12 := mul_le_mul_of_nonneg_right hgB h10
    simp only [mul_comm (φt s _)] at h6
    linarith

/-- the average at the initial time of a function with bounded slices -/
private lemma par_avg_zero {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) {B : ℝ}
    (hB : ∀ᵐ t ∂tm T, n2 (om D) (F t) ≤ B) {h : ℝ} (hh : 0 < h) (hhT : h ≤ T) :
    n2 (om D) (avg h F 0) ≤ B := by
  refine (avg_slice hF hh le_rfl (by simpa using hhT)).2.trans ?_
  rw [zero_add]
  have h1 := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := Ioc 0 h)
    (f := fun s => n2 (om D) (F s)) (C := B) (by simp) <| by
      filter_upwards [ae_mono (par_ioc_le hhT) hB] with s hs
      rwa [Real.norm_eq_abs, abs_of_nonneg (n2_nonneg _)]
  rw [Real.volume_real_Ioc_of_le hh.le, sub_zero] at h1
  calc _ ≤ h⁻¹ * (B * h) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (by positivity)
    _ = B := by field_simp

/-! #### The two regularity theorems -/

/-- the averaged estimate behind `par_neumann` -/
private lemma par_neumann_avg {B : ℝ} {φ₀ g₀ : E d → ℝ} {Dφ₀ : Fin d → E d → ℝ}
    {φ φt F : ℝ → E d → ℝ}
    {Dφ DF : Fin d → ℝ → E d → ℝ} (hB : 0 ≤ B) (hφ₀ : H1 D φ₀ Dφ₀) (hg₀ : MemLp g₀ 2 (om D))
    (heq₀ : NEq D Dφ₀ g₀ (fun _ _ => 0)) (hgB : n2 (om D) g₀ ≤ B)
    (hp : D.IsTimePrimitive T φ₀ φt φ) (hD : ∀ i, D.IsSliceDeriv T i φ (Dφ i))
    (hφ : MemLp (uncurry φ) 2 (Qm D T)) (hF : MemLp (uncurry F) 2 (Qm D T))
    (hDF : ∀ i, D.IsSliceDeriv T i F (DF i)) (hFB : ∀ᵐ t ∂tm T, n2 (om D) (F t) ≤ B)
    (hDFB : ∀ i, n2 (Qm D T) (uncurry (DF i)) ≤ B)
    (heq : ∀ᵐ t ∂tm T, NEq D (fun i => Dφ i t) (fun x => F t x - φt t x) (fun _ _ => 0))
    {h : ℝ} (hh : 0 < h) (hhT : h < T) :
    (∀ t ∈ Icc 0 (T - h), n2 (om D) (avg h (fun s x => F s x - φt s x) t) ≤ (5 + d) * B) ∧
    ∀ i, ∃ P, D.IsSliceDeriv (T - h) i (avg h fun s x => F s x - φt s x) P ∧
      n2 (Qm D (T - h)) (uncurry P) ≤ (5 + d) * B := by
  have hT : 0 < T := hh.trans hhT
  have hTh : 0 < T - h := sub_pos.mpr hhT
  have hφt : MemLp (uncurry φt) 2 (Qm D T) := by
    have := hp.1
    rwa [cyl_eq] at this
  set G : ℝ → E d → ℝ := fun s x => F s x - φt s x with hG
  have hGm : MemLp (uncurry G) 2 (Qm D T) := par_sub_mem hF hφt
  have hDFm (i) := (sliceDeriv_iff.mp (hDF i)).2.1
  have hDφm (i) := (sliceDeriv_iff.mp (hD i)).2.1
  have hDFa (i) := avg_memLp (hDFm i) hh hhT
  let Q : Fin d → ℝ → E d → ℝ := fun i s x =>
    avg h (DF i) s x - h⁻¹ * (Dφ i (s + h) x - Dφ i s x)
  have hQm (i) : MemLp (uncurry (Q i)) 2 (Qm D (T - h)) :=
    par_sub_mem (hDFa i).1 ((par_shift_mem (hDφm i) hh hhT).const_mul h⁻¹)
  -- the average as a difference
  have hrep (t) (ht : t ∈ Icc 0 (T - h)) :
      avg h G t =ᵐ[om D] fun x => avg h F t x - h⁻¹ * (φ (t + h) x - φ t x) := by
    filter_upwards [par_avg_sub hF hφt ht.1 (le_sub_iff_add_le.mp ht.2), prim_quot hp hh hhT ht]
      with x h1 h2
    rw [h1, h2]
  have hrep' : ∀ᵐ t ∂tm (T - h),
      avg h G t =ᵐ[om D] fun x => avg h F t x - h⁻¹ * (φ (t + h) x - φ t x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hrep t ⟨ht.1.le, ht.2.le⟩
  have hsl := slice_H1 hD hφ
  have hH1 : ∀ᵐ t ∂tm (T - h), H1 D (avg h G t) fun i => Q i t := by
    filter_upwards [hrep',
      slice_H1 (fun i => avg_sliceDeriv (hDF i) hh hhT) (avg_memLp hF hh hhT).1,
      par_ae_mono hsl (sub_le_self T hh.le), par_ae_shift hsl hh.le] with t h1 h2 h3 h4
    exact (h2.sub ((h4.sub h3).const_mul h⁻¹)).congr h1.symm fun i => .rfl
  -- the initial value
  have h0 : n2 (om D) (avg h G 0) ≤ 5 * B := by
    have h1 := par_init hB hφ₀ hg₀ heq₀ hgB hp hD hφ hF hFB heq ⟨hh.le, hhT.le⟩
    have h2 : avg h G 0 =ᵐ[om D] fun x => avg h F 0 x - h⁻¹ * (φ h x - φ₀ x) := by
      filter_upwards [hrep 0 ⟨le_rfl, hTh.le⟩, prim_zero hp hT.le] with x h3 h4
      rw [h3, h4, zero_add]
    have h3 := prim_memLp hp hφ₀.mem ⟨hh.le, hhT.le⟩
    rw [n2_congr h2]
    refine (n2_sub_le (avg_slice hF hh le_rfl (by linarith)).1
      ((par_sub_mem h3 hφ₀.mem).const_mul h⁻¹)).trans ?_
    rw [n2_const_mul, abs_of_pos (inv_pos.mpr hh)]
    have h4 : h⁻¹ * n2 (om D) (fun x => φ h x - φ₀ x) ≤ h⁻¹ * (2 * (B + B) * h) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : h⁻¹ * (2 * (B + B) * h) = 4 * B := by field_simp; ring
    linarith [par_avg_zero hF hFB hh hhT.le]
  -- the energy inequality
  have key (t) (ht : t ∈ Icc 0 (T - h)) := par_energy (c := 1) (Dy := Q)
    (m := fun s => ∑ i, n2 (om D) (avg h (DF i) s) ^ 2) (avg_prim hGm hh hhT)
    (avg_slice hGm hh le_rfl (by linarith)).1 (avg_memLp hGm hh hhT).1 hQm
    (integrable_finsetSum _ fun i _ => n2_sq_integrable (hDFa i).1) (by
      filter_upwards [hH1, par_ae_mono heq (sub_le_self T hh.le), par_ae_shift heq hh.le,
        par_ae_mono hsl (sub_le_self T hh.le), par_ae_shift hsl hh.le,
        par_ae_mono (slice_memLp hGm) (sub_le_self T hh.le), par_ae_shift (slice_memLp hGm) hh.le,
        ae_all_iff.mpr fun i => slice_memLp (hDFa i).1] with s h1 h2 h3 h4 h5 h6 h7 h8
      have h9 := h3.par_diff h2 h7 h6 h5.memD h4.memD h1
      have h10 : ∫ x in D.carrier, avg h G s x * (h⁻¹ * (G (s + h) x - G s x)) =
          h⁻¹ * ∫ x in D.carrier, (G (s + h) x - G s x) * avg h G s x := by
        rw [← integral_const_mul]
        congr 1; ext x; ring
      rw [h10, ← h9, one_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h11 : h⁻¹ * ∫ x in D.carrier, (Dφ i (s + h) x - Dφ i s x) * Q i s x =
          (∫ x in D.carrier, avg h (DF i) s x * Q i s x) - n2 (om D) (Q i s) ^ 2 := by
        rw [n2_sq (h1.memD i), ← integral_const_mul,
          ← integral_sub (imul (h8 i) (h1.memD i)) (h1.memD i).integrable_sq]
        congr 1; ext x; simp only [Q]; ring
      rw [h11]
      have h12 := (le_abs_self _).trans (abs_integral_mul_le (h8 i) (h1.memD i))
      nlinarith [sq_nonneg (n2 (om D) (avg h (DF i) s) - n2 (om D) (Q i s))]) ht
  have hrhs (t) (ht : t ∈ Icc 0 (T - h)) :
      ∫ s in Ioc 0 t, ∑ i, n2 (om D) (avg h (DF i) s) ^ 2 ≤ d * B ^ 2 := by
    have hi (i) := n2_sq_integrable (hDFa i).1
    refine (integral_mono_measure (par_ioc_le ht.2)
      (.of_forall fun s => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (integrable_finsetSum _ fun i _ => hi i)).trans ?_
    rw [integral_finsetSum _ fun i _ => hi i]
    refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun i _ => ?_).trans (by simp)
    rw [← n2_sq_int (hDFa i).1]
    exact pow_le_pow_left₀ (n2_nonneg _) ((hDFa i).2.trans (hDFB i)) 2
  have hsum (t) : 0 ≤ ∑ i, ∫ s in Ioc 0 t, n2 (om D) (Q i s) ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun s => sq_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h02 := pow_le_pow_left₀ (n2_nonneg _) h0 2
  have hC : (5 * B) ^ 2 + d * B ^ 2 ≤ ((5 + d) * B) ^ 2 := by
    nlinarith [mul_nonneg hd (sq_nonneg B), mul_nonneg (mul_nonneg hd hd) (sq_nonneg B)]
  refine ⟨fun t ht => ?_, fun i => ⟨Q i, sliceDeriv_iff.mpr
    ⟨(avg_memLp hGm hh hhT).1, hQm i, hH1.mono fun t ht => ht.weak i⟩, ?_⟩⟩
  · refine le_of_sq_le_sq (le_trans ?_ hC) (by positivity)
    linarith [key t ht, hrhs t ht, hsum t]
  · refine le_of_sq_le_sq (le_trans ?_ hC) (by positivity)
    have ht : T - h ∈ Icc 0 (T - h) := ⟨hTh.le, le_rfl⟩
    rw [← par_sq_Ioc (hQm i)]
    have h1 := Finset.single_le_sum (f := fun i => ∫ s in Ioc 0 (T - h), n2 (om D) (Q i s) ^ 2)
      (fun i _ => integral_nonneg fun s => sq_nonneg _) (Finset.mem_univ i)
    linarith [key _ ht, hrhs _ ht, sq_nonneg (n2 (om D) (avg h G (T - h)))]

/-- `H²`-level estimate for the linear problem `φt - Δφ = F` with `F ∈ L^∞(L²) ∩ L²(H¹)` -/
private lemma par_neumann (D : C2Domain d) {T : ℝ} (hT : 0 < T) : ∃ C, 0 ≤ C ∧
    ∀ (B : ℝ) (φ₀ g₀ : E d → ℝ) (Dφ₀ : Fin d → E d → ℝ) (φ φt F : ℝ → E d → ℝ)
      (Dφ DF : Fin d → ℝ → E d → ℝ),
      0 ≤ B → H1 D φ₀ Dφ₀ → MemLp g₀ 2 (om D) → NEq D Dφ₀ g₀ (fun _ _ => 0) → n2 (om D) g₀ ≤ B →
      D.IsTimePrimitive T φ₀ φt φ → (∀ i, D.IsSliceDeriv T i φ (Dφ i)) →
      MemLp (uncurry φ) 2 (Qm D T) →
      MemLp (uncurry F) 2 (Qm D T) → (∀ i, D.IsSliceDeriv T i F (DF i)) →
      (∀ᵐ t ∂tm T, n2 (om D) (F t) ≤ B) → (∀ i, n2 (Qm D T) (uncurry (DF i)) ≤ B) →
      (∀ᵐ t ∂tm T, NEq D (fun i => Dφ i t) (fun x => F t x - φt t x) (fun _ _ => 0)) →
      (∀ᵐ t ∂tm T, n2 (om D) (φt t) ≤ C * B) ∧
      ∃ Dφt : Fin d → ℝ → E d → ℝ, (∀ i, D.IsSliceDeriv T i φt (Dφt i)) ∧
        ∀ i, n2 (Qm D T) (uncurry (Dφt i)) ≤ C * B := by
  refine ⟨6 + d, by positivity, ?_⟩
  intro B φ₀ g₀ Dφ₀ φ φt F Dφ DF hB hφ₀ hg₀ heq₀ hgB hp hD hφ hF hDF hFB hDFB heq
  have hφt : MemLp (uncurry φt) 2 (Qm D T) := by
    have := hp.1
    rwa [cyl_eq] at this
  have hG : MemLp (uncurry fun s x => F s x - φt s x) 2 (Qm D T) := par_sub_mem hF hφt
  have key : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < T := Ioo_mem_nhdsGT hT
  have hA := fun (h : ℝ) (hh : 0 < h ∧ h < T) =>
    par_neumann_avg hB hφ₀ hg₀ heq₀ hgB hp hD hφ hF hDF hFB hDFB heq hh.1 hh.2
  have h1 := avg_slice_bound hG (C := (5 + d) * B) <| key.mono fun h hh => by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      using (hA h hh).1 t ⟨ht.1.le, ht.2.le⟩
  have h2 := fun i => avg_deriv hG (i := i) (C := (5 + d) * B) (by positivity) <|
    key.mono fun h hh => (hA h hh).2 i
  choose P hP hPB using h2
  have hφe : φt = fun t x => F t x - (F t x - φt t x) := by ext t x; ring
  refine ⟨?_, fun i t x => DF i t x - P i t x, fun i => ?_, fun i => ?_⟩
  · filter_upwards [h1, hFB, slice_memLp hF, slice_memLp hG] with t h3 h4 h5 h6
    rw [hφe]
    linarith [n2_sub_le h5 h6]
  · have h3 := sliceDeriv_iff.mp (hDF i)
    have h4 := sliceDeriv_iff.mp (hP i)
    refine sliceDeriv_iff.mpr ⟨hφt, par_sub_mem h3.2.1 h4.2.1, ?_⟩
    filter_upwards [slice_H1 hDF hF, slice_H1 hP hG] with t h5 h6
    rw [hφe]
    exact (h5.sub h6).weak i
  · have h3 := n2_sub_le (sliceDeriv_iff.mp (hDF i)).2.1 (sliceDeriv_iff.mp (hP i)).2.1
    refine h3.trans ?_
    linarith [hDFB i, hPB i]

/-- dissipation inequality for the time differences of a semilinear problem -/
private lemma par_mono_slice {L lo hi : ℝ} {b : ℝ → ℝ} {v w v' w' Γ Γ' : E d → ℝ}
    {Dv Dw : Fin d → E d → ℝ}
    (hb : ∀ r ∈ Icc lo hi, ∀ s ∈ Icc lo hi, -L * (r - s) ^ 2 ≤ (b r - b s) * (r - s))
    (hv : H1 D v Dv) (hw : H1 D w Dw) (hv' : MemLp v' 2 (om D)) (hw' : MemLp w' 2 (om D))
    (hΓ : MemLp Γ 2 (om D)) (hΓ' : MemLp Γ' 2 (om D)) (hbv : MemLp (fun x => b (v x)) 2 (om D))
    (hbw : MemLp (fun x => b (w x)) 2 (om D)) (hvI : ∀ᵐ x ∂om D, v x ∈ Icc lo hi)
    (hwI : ∀ᵐ x ∂om D, w x ∈ Icc lo hi)
    (h1 : NEq D Dv (fun x => Γ x - b (v x) - v' x) (fun _ _ => 0))
    (h2 : NEq D Dw (fun x => Γ' x - b (w x) - w' x) (fun _ _ => 0)) :
    2 * ∫ x in D.carrier, (v x - w x) * (v' x - w' x) ≤
      ((2 * L + 1) * n2 (om D) (fun x => v x - w x) ^ 2 + n2 (om D) (fun x => Γ x - Γ' x) ^ 2) -
        2 * ∑ i, n2 (om D) (fun x => Dv i x - Dw i x) ^ 2 := by
  have hy := par_sub_mem hv.mem hw.mem
  have hG := par_sub_mem hΓ hΓ'
  have hB := par_sub_mem hbv hbw
  have hZ := par_sub_mem hv' hw'
  have e1 : ∑ i, n2 (om D) (fun x => Dv i x - Dw i x) ^ 2 =
      (∫ x in D.carrier, (Γ x - Γ' x) * (v x - w x)) -
        (∫ x in D.carrier, (b (v x) - b (w x)) * (v x - w x)) -
        ∫ x in D.carrier, (v' x - w' x) * (v x - w x) := by
    rw [h1.par_diff_sq h2 (par_sub_mem (par_sub_mem hΓ hbv) hv')
      (par_sub_mem (par_sub_mem hΓ' hbw) hw') hv hw, ← par_ip_sub hG hB hy,
      ← par_ip_sub (par_sub_mem hG hB) hZ hy]
    congr 1; ext x; ring
  have e2 : -L * n2 (om D) (fun x => v x - w x) ^ 2 ≤
      ∫ x in D.carrier, (b (v x) - b (w x)) * (v x - w x) := by
    rw [n2_sq hy, ← integral_const_mul]
    refine integral_mono_ae (hy.integrable_sq.const_mul _) (imul hB hy) ?_
    filter_upwards [hvI, hwI] with x h3 h4 using hb _ h3 _ h4
  have e3 := (le_abs_self _).trans (abs_integral_mul_le hG hy)
  simp only [mul_comm (v _ - w _)]
  nlinarith [sq_nonneg (n2 (om D) (fun x => Γ x - Γ' x) - n2 (om D) (fun x => v x - w x))]

/-- the time-difference estimate behind `par_monotone` -/
private lemma par_monotone_diff {L B lo hi : ℝ} (hL : 0 ≤ L) {b : ℝ → ℝ} {z₀ g₀ : E d → ℝ}
    {Dz₀ : Fin d → E d → ℝ} {z zt Γ : ℝ → E d → ℝ} {Dz : Fin d → ℝ → E d → ℝ} (hB : 0 ≤ B)
    (hz₀ : H1 D z₀ Dz₀) (hg₀ : MemLp g₀ 2 (om D)) (heq₀ : NEq D Dz₀ g₀ (fun _ _ => 0))
    (hgB : n2 (om D) g₀ ≤ B) (hp : D.IsTimePrimitive T z₀ zt z)
    (hD : ∀ i, D.IsSliceDeriv T i z (Dz i)) (hz : MemLp (uncurry z) 2 (Qm D T))
    (hb : ∀ r ∈ Icc lo hi, ∀ s ∈ Icc lo hi, -L * (r - s) ^ 2 ≤ (b r - b s) * (r - s))
    (hzI : ∀ᵐ y ∂Qm D T, z y.1 y.2 ∈ Icc lo hi)
    (hbz : MemLp (uncurry fun t x => b (z t x)) 2 (Qm D T))
    (hbB : ∀ᵐ t ∂tm T, n2 (om D) (fun x => b (z t x)) ≤ B)
    (hΓ : MemLp (uncurry Γ) 2 (Qm D T)) (hΓB : ∀ᵐ t ∂tm T, n2 (om D) (Γ t) ≤ B)
    {h : ℝ} (hh : 0 < h) (hhT : h < T)
    (hΓh : n2 (Qm D (T - h)) (uncurry fun t x => Γ (t + h) x - Γ t x) ≤ h * B)
    (heq : ∀ᵐ t ∂tm T, NEq D (fun i => Dz i t) (fun x => Γ t x - b (z t x) - zt t x)
      (fun _ _ => 0)) {X M : ℝ} (hX : X = Real.exp ((2 * L + 1) * T))
    (hM : M = 37 * X * (1 + (2 * L + 1) * T)) :
    (∀ᵐ t ∂tm (T - h), n2 (om D) (fun x => z (t + h) x - z t x) ≤ M * (h * B)) ∧
    ∀ i, n2 (Qm D (T - h)) (uncurry fun t x => Dz i (t + h) x - Dz i t x) ≤
      M * (h * B) := by
  have hT : 0 < T := hh.trans hhT
  have hTh : 0 < T - h := sub_pos.mpr hhT
  have hle := sub_le_self T hh.le
  have hzt : MemLp (uncurry zt) 2 (Qm D T) := by
    have := hp.1
    rwa [cyl_eq] at this
  obtain ⟨hyp, hym⟩ := prim_shift hp hz hh hhT
  have hDm (i) := par_shift_mem (sliceDeriv_iff.mp (hD i)).2.1 hh hhT
  have hΓm := par_shift_mem hΓ hh hhT
  have hzh := prim_memLp hp hz₀.mem ⟨hh.le, hhT.le⟩
  have hsl := slice_H1 hD hz
  have hslI := ae_slice hzI
  -- the initial difference
  have h0 : n2 (om D) (fun x => z h x - z₀ x) ≤ 6 * (h * B) := by
    have h1 : ∀ᵐ t ∂tm T, n2 (om D) (fun x => Γ t x - b (z t x)) ≤ B + B := by
      filter_upwards [slice_memLp hΓ, slice_memLp hbz, hΓB, hbB] with t h2 h3 h4 h5
      exact (n2_sub_le h2 h3).trans (add_le_add h4 h5)
    have h2 := par_init (R := fun t x => Γ t x - b (z t x)) (add_nonneg hB hB) hz₀ hg₀ heq₀ hgB hp
      hD hz (par_sub_mem hΓ hbz) h1 heq ⟨hh.le, hhT.le⟩
    linarith
  have hyi := n2_sq_integrable hym
  have hΓi := n2_sq_integrable hΓm
  -- the energy inequality
  have key (t) (ht : t ∈ Icc 0 (T - h)) := par_energy (c := 2)
    (Dy := fun i t x => Dz i (t + h) x - Dz i t x)
    (m := fun s => (2 * L + 1) * n2 (om D) (fun x => z (s + h) x - z s x) ^ 2 +
      n2 (om D) (fun x => Γ (s + h) x - Γ s x) ^ 2) hyp (par_sub_mem hzh hz₀.mem) hym hDm
    ((hyi.const_mul _).add hΓi) (by
      filter_upwards [par_ae_shift hsl hh.le, par_ae_mono hsl hle,
        par_ae_shift (slice_memLp hzt) hh.le, par_ae_mono (slice_memLp hzt) hle,
        par_ae_shift (slice_memLp hΓ) hh.le, par_ae_mono (slice_memLp hΓ) hle,
        par_ae_shift (slice_memLp hbz) hh.le, par_ae_mono (slice_memLp hbz) hle,
        par_ae_shift hslI hh.le, par_ae_mono hslI hle,
        par_ae_shift heq hh.le, par_ae_mono heq hle] with s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      exact par_mono_slice hb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) ht
  have hΓt (t) (ht : t ∈ Icc 0 (T - h)) :
      ∫ s in Ioc 0 t, n2 (om D) (fun x => Γ (s + h) x - Γ s x) ^ 2 ≤ (h * B) ^ 2 := by
    refine (integral_mono_measure (par_ioc_le ht.2) (.of_forall fun s => sq_nonneg _) hΓi).trans ?_
    rw [← n2_sq_int hΓm]
    exact pow_le_pow_left₀ (n2_nonneg _) hΓh 2
  have key' (t) (ht : t ∈ Icc 0 (T - h)) : n2 (om D) (fun x => z (t + h) x - z t x) ^ 2 +
      2 * ∑ i, ∫ s in Ioc 0 t, n2 (om D) (fun x => Dz i (s + h) x - Dz i s x) ^ 2 ≤
      37 * (h * B) ^ 2 + (2 * L + 1) *
        ∫ s in Ioc 0 t, n2 (om D) (fun x => z (s + h) x - z s x) ^ 2 := by
    have h1 := key t ht
    rw [integral_add ((hyi.mono_measure (par_ioc_le ht.2)).const_mul _)
      (hΓi.mono_measure (par_ioc_le ht.2)), integral_const_mul] at h1
    have h2 := pow_le_pow_left₀ (n2_nonneg _) h0 2
    linarith [hΓt t ht]
  have hsum (t) : 0 ≤ ∑ i, ∫ s in Ioc 0 t, n2 (om D) (fun x => Dz i (s + h) x - Dz i s x) ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun s => sq_nonneg _
  have hX1 : 1 ≤ X := by
    rw [hX]; exact Real.one_le_exp (by positivity)
  have hLT : 0 ≤ (2 * L + 1) * T := by positivity
  have hM1 : 37 * X ≤ M := by
    rw [hM]; nlinarith
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hN : 0 ≤ (h * B) ^ 2 := sq_nonneg _
  have hMB : 0 ≤ M * (h * B) := by
    have : 0 ≤ M := by linarith
    positivity
  -- Grönwall
  have hgr : ∀ᵐ t ∂tm (T - h), n2 (om D) (fun x => z (t + h) x - z t x) ^ 2 ≤
      37 * (h * B) ^ 2 * X := by
    have h1 := gronwall_ae hyi (.of_forall fun t => sq_nonneg _)
      (a := 37 * (h * B) ^ 2) (b := 2 * L + 1) (by positivity) (by positivity) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        linarith [key' t ⟨ht.1.le, ht.2.le⟩, hsum t])
    refine h1.mono fun t ht => ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hX]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (by positivity))
  refine ⟨hgr.mono fun t ht => le_of_sq_le_sq (ht.trans ?_) hMB, fun i => le_of_sq_le_sq ?_ hMB⟩
  · rw [mul_pow]
    nlinarith
  · rw [← par_sq_Ioc (hDm i), mul_pow]
    have h1 := Finset.single_le_sum
      (f := fun i => ∫ s in Ioc 0 (T - h), n2 (om D) (fun x => Dz i (s + h) x - Dz i s x) ^ 2)
      (fun i _ => integral_nonneg fun s => sq_nonneg _) (Finset.mem_univ i)
    have h2 := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := Ioc 0 (T - h))
      (f := fun s => n2 (om D) (fun x => z (s + h) x - z s x) ^ 2) (C := 37 * (h * B) ^ 2 * X)
      (by simp) <| by
        filter_upwards [ae_mono (par_ioc_le le_rfl) hgr] with s hs
        rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [Real.volume_real_Ioc_of_le hTh.le, sub_zero] at h2
    have h3 : ∫ s in Ioc 0 (T - h), n2 (om D) (fun x => z (s + h) x - z s x) ^ 2 ≤
        37 * (h * B) ^ 2 * X * T := (le_abs_self _).trans (h2.trans
      (mul_le_mul_of_nonneg_left hle (by positivity)))
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * L + 1 by positivity)
    have h5 := key' (T - h) ⟨hTh.le, le_rfl⟩
    have h6 : 37 * (h * B) ^ 2 + (2 * L + 1) * (37 * (h * B) ^ 2 * X * T) ≤ M * (h * B) ^ 2 := by
      rw [hM]
      nlinarith
    have h7 := mul_le_mul_of_nonneg_right hMM hN
    have h8 := hsum (T - h)
    have h9 := sq_nonneg (n2 (om D) (fun x => z (T - h + h) x - z (T - h) x))
    linarith

/-- time regularity for `zt - Δz + b(z) = Γ` with `b` monotone up to `-L` -/
private lemma par_monotone (D : C2Domain d) {T : ℝ} (hT : 0 < T) {L : ℝ} (hL : 0 ≤ L) : ∃ C, 0 ≤ C ∧
    ∀ (B lo hi : ℝ) (b : ℝ → ℝ) (z₀ g₀ : E d → ℝ) (Dz₀ : Fin d → E d → ℝ) (z zt Γ : ℝ → E d → ℝ)
      (Dz : Fin d → ℝ → E d → ℝ),
      0 ≤ B → H1 D z₀ Dz₀ → MemLp g₀ 2 (om D) → NEq D Dz₀ g₀ (fun _ _ => 0) → n2 (om D) g₀ ≤ B →
      D.IsTimePrimitive T z₀ zt z → (∀ i, D.IsSliceDeriv T i z (Dz i)) →
      MemLp (uncurry z) 2 (Qm D T) →
      (∀ r ∈ Icc lo hi, ∀ s ∈ Icc lo hi, -L * (r - s) ^ 2 ≤ (b r - b s) * (r - s)) →
      (∀ᵐ y ∂Qm D T, z y.1 y.2 ∈ Icc lo hi) →
      MemLp (uncurry fun t x => b (z t x)) 2 (Qm D T) →
      (∀ᵐ t ∂tm T, n2 (om D) (fun x => b (z t x)) ≤ B) →
      MemLp (uncurry Γ) 2 (Qm D T) → (∀ᵐ t ∂tm T, n2 (om D) (Γ t) ≤ B) →
      (∀ h, 0 < h → h < T →
        n2 (Qm D (T - h)) (uncurry fun t x => Γ (t + h) x - Γ t x) ≤ h * B) →
      (∀ᵐ t ∂tm T, NEq D (fun i => Dz i t) (fun x => Γ t x - b (z t x) - zt t x)
        (fun _ _ => 0)) →
      (∀ᵐ t ∂tm T, n2 (om D) (zt t) ≤ C * B) ∧
      ∃ Dzt : Fin d → ℝ → E d → ℝ, (∀ i, D.IsSliceDeriv T i zt (Dzt i)) ∧
        ∀ i, n2 (Qm D T) (uncurry (Dzt i)) ≤ C * B := by
  refine ⟨37 * Real.exp ((2 * L + 1) * T) * (1 + (2 * L + 1) * T), by positivity, ?_⟩
  intro B lo hi b z₀ g₀ Dz₀ z zt Γ Dz hB hz₀ hg₀ heq₀ hgB hp hD hz hb hzI hbz hbB hΓ hΓB hΓh heq
  have hC : 0 ≤ 37 * Real.exp ((2 * L + 1) * T) * (1 + (2 * L + 1) * T) := by positivity
  have hA := fun (h : ℝ) (hh : 0 < h ∧ h < T) => par_monotone_diff hL hB hz₀ hg₀ heq₀ hgB hp hD hz
    hb hzI hbz hbB hΓ hΓB hh.1 hh.2 (hΓh h hh.1 hh.2) heq rfl rfl
  set C := 37 * Real.exp ((2 * L + 1) * T) * (1 + (2 * L + 1) * T)
  have hzt : MemLp (uncurry zt) 2 (Qm D T) := by
    have := hp.1
    rwa [cyl_eq] at this
  have key : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < T := Ioo_mem_nhdsGT hT
  have hscale {α : Type _} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {h : ℝ} (hh : 0 < h)
      (hf : n2 μ f ≤ C * (h * B)) : n2 μ (fun x => h⁻¹ * f x) ≤ C * B := by
    rw [n2_const_mul, abs_of_pos (inv_pos.mpr hh)]
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hq (h : ℝ) (hh : 0 < h ∧ h < T) : ∀ᵐ t ∂tm (T - h),
      (fun x => h⁻¹ * (z (t + h) x - z t x)) =ᵐ[om D] avg h zt t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      using prim_quot hp hh.1 hh.2 ⟨ht.1.le, ht.2.le⟩
  refine ⟨avg_slice_bound hzt <| key.mono fun h hh => ?_, ?_⟩
  · filter_upwards [hq h hh, (hA h hh).1] with t h1 h2
    rw [← n2_congr h1]
    exact hscale hh.1 h2
  · have h2 := fun i => avg_deriv hzt (i := i) (C := C * B) (by positivity) <|
      key.mono fun h hh => ⟨fun t x => h⁻¹ * (Dz i (t + h) x - Dz i t x), sliceDeriv_iff.mpr
        ⟨(avg_memLp hzt hh.1 hh.2).1,
          (par_shift_mem (sliceDeriv_iff.mp (hD i)).2.1 hh.1 hh.2).const_mul h⁻¹, by
            filter_upwards [hq h hh, par_ae_shift (slice_H1 hD hz) hh.1.le,
              par_ae_mono (slice_H1 hD hz) (sub_le_self T hh.1.le)] with t h1 h3 h4
            exact (((h3.sub h4).const_mul h⁻¹).congr h1 fun i => .rfl).weak i⟩,
        hscale hh.1 ((hA h hh).2 i)⟩
    choose P hP hPB using h2
    exact ⟨P, hP, hPB⟩

end ParabolicPart

/-! ### The elasticity form

Korn's inequality, the coercivity of the elasticity form and the Poincaré inequality on
`H¹₀(Ω)`. -/

section ElasticityPart

open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (apply4 contract)
variable {d : ℕ} {D : C2Domain d} {m : ℕ}

private lemma sym_minor {A : Fin d → Fin d → Fin d → Fin d → ℝ} (h : IsSymmetricTensor A)
    (i j k l) :
    A i j k l = A i j l k := by
  rw [(h i j k l).2, (h k l i j).1, (h l k i j).2]

/-- a symmetric tensor only sees the symmetric part -/
private lemma apply4_symPart {A : Fin d → Fin d → Fin d → Fin d → ℝ} (h : IsSymmetricTensor A)
    (G : Fin d → Fin d → ℝ) (i j) :
    apply4 A (symPart G) i j = ∑ k, ∑ l, A i j k l * G k l := by
  have e : ∑ k, ∑ l, A i j k l * G l k = ∑ k, ∑ l, A i j k l * G k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [sym_minor h]
  have : apply4 A (symPart G) i j =
      (∑ k, ∑ l, A i j k l * G k l + ∑ k, ∑ l, A i j k l * G l k) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by simp only [symPart]; ring
  rw [this, e]; ring

/-- contraction of a symmetric matrix with a symmetric part -/
private lemma contract_symPart {S : Fin d → Fin d → ℝ} (hS : ∀ i j, S i j = S j i)
    (G : Fin d → Fin d → ℝ) : contract S (symPart G) = ∑ i, ∑ j, S i j * G i j := by
  have e : ∑ i, ∑ j, S i j * G j i = ∑ i, ∑ j, S i j * G i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hS]
  have : contract S (symPart G) = (∑ i, ∑ j, S i j * G i j + ∑ i, ∑ j, S i j * G j i) / 2 := by
    rw [contract, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by simp only [symPart]; ring
  rw [this, e]; ring

private lemma apply4_symm {A : Fin d → Fin d → Fin d → Fin d → ℝ} (h : IsSymmetricTensor A)
    (G : Fin d → Fin d → ℝ) (i j) : apply4 A G i j = apply4 A G j i :=
  Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [(h i j k l).1]

/-- the quadratic form of a symmetric tensor on a gradient -/
private lemma quad_symPart {A : Fin d → Fin d → Fin d → Fin d → ℝ} (h : IsSymmetricTensor A)
    (G : Fin d → Fin d → ℝ) : contract (apply4 A (symPart G)) (symPart G) =
      ∑ i, ∑ j, (∑ k, ∑ l, A i j k l * G k l) * G i j := by
  rw [contract_symPart (apply4_symm h _)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [apply4_symPart h]

private lemma contract_symPart_self (G : Fin d → Fin d → ℝ) : contract (symPart G) (symPart G) =
    (∑ i, ∑ j, G i j ^ 2 + ∑ i, ∑ j, G i j * G j i) / 2 := by
  rw [contract_symPart (symPart_symm G)]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by simp only [symPart]; ring

/-- symmetry of mixed products of gradients of `H¹₀` functions -/
private lemma cross_grad {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (hu : H1 D u Du)
    (hv : Approx D D.carrier v Dv) (i j : Fin d) :
    ∫ x in D.carrier, Du j x * Dv i x = ∫ x in D.carrier, Du i x * Dv j x := by
  obtain ⟨η, hη, _, h1⟩ := hv
  refine tendsto_nhds_unique ((L2Lim.const (hu.memD j)).integral_mul (h1 i))
    (((L2Lim.const (hu.memD i)).integral_mul (h1 j)).congr fun n => ?_)
  obtain ⟨ξ, hξ, hlim⟩ := (hη n).exists_smooth D.isOpen
  have l (k : Fin d) : L2Lim (om D) (fun n => partialDeriv k (ξ n)) (partialDeriv k (η n)) :=
    L2Lim.of_unif (fun n => (C1c.of_test (hξ n)).memLp_pd k _) ((hη n).memLp_pd k _)
      fun ε hε => (hlim ε hε).mono fun n hn x => (hn x).2 k
  refine tendsto_nhds_unique ((L2Lim.const (hu.memD i)).integral_mul (l j))
    (((L2Lim.const (hu.memD j)).integral_mul (l i)).congr fun n => ?_)
  have h1 := hu.weak i _ (test_pd (hξ n) j)
  have h2 := hu.weak j _ (test_pd (hξ n) i)
  rw [pd_comm ((hξ n).1.of_le (by simp)) i j] at h1
  linarith

/-- the elasticity form is an elliptic form on `H¹₀` -/
private lemma elas_form (D : C2Domain d) {A : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hA : IsSymmetricTensor A) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ X : Fin d → Fin d → ℝ, (∀ i j, X i j = X j i) →
      c * contract X X ≤ contract (apply4 A X) X) : EllForm D d A D.carrier (c / 2) 0 := by
  refine ⟨by positivity, le_rfl, Or.inr rfl, fun w Dw hw => ?_, fun q p => ?_⟩
  · have hm (α i) : MemLp (Dw α i) 2 (om D) := (hw α).h1.memD i
    rw [zero_mul, add_zero]
    have h1 : ∫ x in D.carrier, c * contract (symPart fun i j => Dw i j x)
        (symPart fun i j => Dw i j x) ≤
        ∫ x in D.carrier, ∑ α, ∑ i, fl A Dw α i x * Dw α i x := by
      refine integral_mono_ae ?_ (pair_integrable (fun α i => fl_memLp A hm α i) hm)
        (.of_forall fun x => ?_)
      · simp only [contract_symPart_self]
        refine Integrable.const_mul (Integrable.div_const (Integrable.add ?_ ?_) _) _
        · exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
            (hm α i).integrable_sq
        · exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
            imul (hm α i) (hm i α)
      · refine (hpos _ (symPart_symm _)).trans (le_of_eq ?_)
        rw [quad_symPart hA]; rfl
    refine le_trans ?_ h1
    simp only [contract_symPart_self]
    have i1 : Integrable (fun x => ∑ i, ∑ j, Dw i j x ^ 2) (om D) :=
      integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => (hm α i).integrable_sq
    have i2 : Integrable (fun x => ∑ i, ∑ j, Dw i j x * Dw j i x) (om D) :=
      integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => imul (hm α i) (hm i α)
    rw [integral_const_mul, integral_div, integral_add i1 i2]
    have e1 : ∫ x in D.carrier, ∑ i, ∑ j, Dw i j x ^ 2 = ∑ α, ∑ i, n2 (om D) (Dw α i) ^ 2 := by
      rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => (hm α i).integrable_sq]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_finsetSum _ fun i _ => (hm α i).integrable_sq]
      exact Finset.sum_congr rfl fun i _ => (n2_sq (hm α i)).symm
    have e2 : 0 ≤ ∫ x in D.carrier, ∑ i, ∑ j, Dw i j x * Dw j i x := by
      have : ∫ x in D.carrier, ∑ i, ∑ j, Dw i j x * Dw j i x =
          ∫ x in D.carrier, (∑ i, Dw i i x) * ∑ j, Dw j j x := by
        simp only [Finset.sum_mul_sum]
        rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
            imul (hm α i) (hm i α),
          integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => imul (hm α α) (hm i i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => imul (hm i j) (hm j i),
          integral_finsetSum _ fun j _ => imul (hm i i) (hm j j)]
        exact Finset.sum_congr rfl fun j _ => cross_grad (hw i).h1 (hw j) i j
      rw [this]
      exact integral_nonneg fun x => mul_self_nonneg _
    rw [e1]
    nlinarith
  · have h := hpos (symPart fun i j => q i * p j) (symPart_symm _)
    rw [quad_symPart hA, contract_symPart_self] at h
    have e1 : ∑ i, ∑ j, (q i * p j) ^ 2 = (∑ α, q α ^ 2) * ∑ i, p i ^ 2 := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, ∑ j, q i * p j * (q j * p i) = (∑ i, q i * p i) ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2] at h
    have e3 : ∑ i, ∑ j, (∑ k, ∑ l, A i j k l * (q k * p l)) * (q i * p j) =
        ∑ α, ∑ i, ∑ β, ∑ j, A α i β j * (q α * p i) * (q β * p j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e3] at h
    nlinarith [sq_nonneg (∑ i, q i * p i)]

/-- **Poincaré inequality** on `H¹₀(Ω)` -/
private lemma poincare (D : C2Domain d) (hd : 0 < d) : ∃ C, 0 ≤ C ∧ ∀ (u : E d → ℝ)
    (Du : Fin d → E d → ℝ), Approx D D.carrier u Du →
      n2 (om D) u ≤ C * ∑ i, n2 (om D) (Du i) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hx : ContDiff ℝ 1 fun x : E d => x i₀ := by fun_prop
  obtain ⟨C, hC, hCb⟩ := cont_bdd D hx.continuous
  have key (η : E d → ℝ) (h : C1c D.carrier η) :
      n2 (om D) η ≤ 2 * C * n2 (om D) (partialDeriv i₀ η) := by
    have hm := h.memLp (om D)
    have hp := h.memLp_pd i₀ (om D)
    have h1 := integral_pd_zero_dom ((h.mul_left h.smooth).mul_left hx) i₀
    have e (x : E d) : partialDeriv i₀ (fun y : E d => y i₀ * (η y * η y)) x =
        η x ^ 2 + 2 * (x i₀ * partialDeriv i₀ η x * η x) := by
      rw [pd_mul hx (h.smooth.mul h.smooth), pd_mul h.smooth h.smooth]
      have : partialDeriv i₀ (fun y : E d => y i₀) x = 1 := by
        change fderiv ℝ (fun y : E d => y i₀) x _ = 1
        have : HasFDerivAt (fun y : E d => y i₀) (EuclideanSpace.proj i₀ : E d →L[ℝ] ℝ) x :=
          (EuclideanSpace.proj i₀ : E d →L[ℝ] ℝ).hasFDerivAt
        rw [this.fderiv]; simp
      rw [this]; ring
    simp only [e] at h1
    have hxp : MemLp (fun x : E d => x i₀ * partialDeriv i₀ η x) 2 (om D) :=
      memLp_mul_bdd hx.continuous.aestronglyMeasurable hCb hp
    rw [integral_add hm.integrable_sq ((imul hxp hm).const_mul 2), integral_const_mul,
      ← n2_sq hm] at h1
    have h2 := abs_integral_mul_le hxp hm
    have h3 := n2_mul_le hC hCb hp
    have h4 := (abs_le.mp h2).1
    by_cases h0 : n2 (om D) η = 0
    · rw [h0]; have := n2_nonneg (μ := om D) (partialDeriv i₀ η); positivity
    have h5 : 0 < n2 (om D) η := lt_of_le_of_ne (n2_nonneg _) (Ne.symm h0)
    have h6 := mul_le_mul_of_nonneg_right h3 h5.le
    have h7 : n2 (om D) η * n2 (om D) η ≤
        2 * C * n2 (om D) (partialDeriv i₀ η) * n2 (om D) η := by nlinarith
    exact le_of_mul_le_mul_right h7 h5
  refine ⟨2 * C, by positivity, fun u Du hu => ?_⟩
  obtain ⟨η, hη, h0, h1⟩ := hu
  have h2 := le_of_tendsto_of_tendsto' h0.n2 ((h1 i₀).n2.const_mul (2 * C)) fun n => key _ (hη n)
  exact h2.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i => n2 (om D) (Du i)) (fun _ _ => n2_nonneg _) (Finset.mem_univ i₀))
    (by positivity))

/-! #### The Hilbert space of graphs -/

/-- arrays `(w, ∂w)` of `L²` functions -/
private abbrev Gr (D : C2Domain d) (m : ℕ) : Type :=
  PiLp 2 fun _ : Fin m × Option (Fin d) => Lp ℝ 2 (om D)

/-- the function array of a pair `(w, Dw)` -/
private def arr (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ) (q : Fin m × Option (Fin d)) :
    E d → ℝ := q.2.elim (w q.1) (Dw q.1)

/-- element of the graph space given by functions -/
private noncomputable def mkG (F : Fin m × Option (Fin d) → E d → ℝ)
    (hF : ∀ q, MemLp (F q) 2 (om D)) :
    Gr D m := WithLp.toLp 2 fun q => (hF q).toLp (F q)

private lemma mkG_apply {F : Fin m × Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D))
    (q) :
    mkG F hF q = (hF q).toLp (F q) := rfl

private lemma mkG_add {F G : Fin m × Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D))
    (hG : ∀ q, MemLp (G q) 2 (om D)) :
    mkG F hF + mkG G hG = mkG (fun q x => F q x + G q x) fun q => (hF q).add (hG q) := by
  ext1 q
  exact (MemLp.toLp_add (hF q) (hG q)).symm

private lemma mkG_smul {F : Fin m × Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D))
    (c : ℝ) :
    c • mkG F hF = mkG (fun q x => c * F q x) fun q => (hF q).const_mul c := by
  ext1 q
  exact (MemLp.toLp_const_smul c (hF q)).symm

private lemma mkG_sub {F G : Fin m × Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D))
    (hG : ∀ q, MemLp (G q) 2 (om D)) :
    mkG F hF - mkG G hG = mkG (fun q x => F q x - G q x) fun q => (hF q).sub (hG q) := by
  ext1 q
  exact (MemLp.toLp_sub (hF q) (hG q)).symm

private lemma mkG_congr {F G : Fin m × Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D))
    (hG : ∀ q, MemLp (G q) 2 (om D)) (h : ∀ q, F q =ᵐ[om D] G q) : mkG F hF = mkG G hG := by
  ext1 q
  exact MemLp.toLp_congr (hF q) (hG q) (h q)

private lemma mkG_inner {F G : Fin m × Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D))
    (hG : ∀ q, MemLp (G q) 2 (om D)) :
    inner ℝ (mkG F hF) (mkG G hG) = ∑ q, ∫ x in D.carrier, F q x * G q x := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun q _ => (integral_mul_eq_inner (hF q) (hG q)).symm

/-- the space of `C¹_c(W)` vector fields -/
private def Vc (W : Set (E d)) (m : ℕ) : Submodule ℝ (Fin m → E d → ℝ) where
  carrier := {η | ∀ α, C1c W (η α)}
  add_mem' h h' α := (h α).add (h' α)
  zero_mem' _ := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' c _ h α := (h α).mul_left (contDiff_const (c := c))

private lemma arr_memLp {W : Set (E d)} {η : Fin m → E d → ℝ} (h : ∀ α, C1c W (η α))
    (q : Fin m × Option (Fin d)) :
    MemLp (arr η (fun α i => partialDeriv i (η α)) q) 2 (om D) := by
  obtain ⟨α, _ | i⟩ := q
  · exact (h α).memLp _
  · exact (h α).memLp_pd i _

/-- the graph map on test fields -/
private noncomputable def grMap (D : C2Domain d) (W : Set (E d)) (m : ℕ) : Vc W m →ₗ[ℝ] Gr D m where
  toFun η := mkG (arr η.1 fun α i => partialDeriv i (η.1 α)) (arr_memLp η.2)
  map_add' η ξ := by
    rw [mkG_add]
    refine mkG_congr _ _ ?_
    rintro ⟨α, _ | i⟩
    · exact .rfl
    · exact .of_forall (pd_add (η.2 α).smooth (ξ.2 α).smooth i)
  map_smul' c η := by
    rw [RingHom.id_apply, mkG_smul]
    refine mkG_congr _ _ ?_
    rintro ⟨α, _ | i⟩
    · exact .rfl
    · exact .of_forall (pd_const_mul (η.2 α).smooth c i)

/-- closure of the graphs of test fields -/
private noncomputable def Kc (D : C2Domain d) (W : Set (E d)) (m : ℕ) : Submodule ℝ (Gr D m) :=
  (LinearMap.range (grMap D W m)).topologicalClosure

private lemma Kc_closed (D : C2Domain d) (W : Set (E d)) (m : ℕ) : IsClosed
    (Kc D W m : Set (Gr D m)) :=
  Submodule.isClosed_topologicalClosure _

private lemma mem_Kc_iff {W : Set (E d)} {F : Fin m × Option (Fin d) → E d → ℝ}
    (hF : ∀ q, MemLp (F q) 2 (om D)) : mkG F hF ∈ Kc D W m ↔
      ∀ α, Approx D W (F (α, none)) fun i => F (α, some i) := by
  have hcomp (P : Gr D m) (q) : ‖P q‖ ≤ ‖P‖ := PiLp.norm_apply_le P q
  constructor
  · intro h α
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp h
    choose η hη using hu
    have hq (q) : L2Lim (om D) (fun n => arr (η n).1 (fun α i => partialDeriv i ((η n).1 α)) q)
        (F q) := by
      refine ⟨fun n => arr_memLp (η n).2 q, hF q, ?_⟩
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
      refine squeeze_zero (fun _ => n2_nonneg _) (fun n => ?_) h1
      refine le_trans (le_of_eq ?_) (hcomp (u n - mkG F hF) q)
      rw [← hη n]
      change _ = ‖(mkG _ (arr_memLp (η n).2) - mkG F hF : Gr D m) q‖
      rw [mkG_sub, mkG_apply, ← n2_eq_norm]
    exact ⟨fun n => (η n).1 α, fun n => (η n).2 α, hq (α, none), fun i => hq (α, some i)⟩
  · intro h
    choose η hη h0 h1 using h
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => grMap D W m ⟨fun α => η α n, fun α => hη α n⟩,
      fun n => ⟨_, rfl⟩, ?_⟩
    have : Tendsto (fun n => (fun q => (arr_memLp (D := D) (η := fun α => η α n)
        (fun α => hη α n) q).toLp _ : Fin m × Option (Fin d) → Lp ℝ 2 (om D))) atTop
        (𝓝 fun q => (hF q).toLp (F q)) := by
      rw [tendsto_pi_nhds]
      rintro ⟨α, _ | i⟩
      · exact (h0 α).toLp
      · exact (h1 α i).toLp
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp this

/-- every element of the graph space is given by functions -/
private lemma eq_mkG (P : Gr D m) : P = mkG (fun q => (P q : E d → ℝ)) fun _ => Lp.memLp _ := by
  ext1 q
  change P q = (Lp.memLp (P q)).toLp _
  exact (Lp.toLp_coeFn (P q) _).symm

private lemma mkG_norm_sq {F : Fin m × Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D)) :
    ‖mkG F hF‖ ^ 2 = ∑ q, n2 (om D) (F q) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun q _ => by rw [n2_eq_norm (hF q)]; rfl

end ElasticityPart

/-! ### The Dirichlet problem for systems

Existence by the Lax–Milgram theorem, and the a priori bound, for elliptic systems with the
Dirichlet condition. -/

section DirichletPart

variable {d : ℕ} {D : C2Domain d} {m : ℕ}

/-- the weak equation can be tested with limits of test functions -/
private lemma WeakEq.test {a : Fin m → Fin d → Fin m → Fin d → ℝ} {W : Set (E d)}
    {Dv : Fin m → Fin d → E d → ℝ} {f : Fin m → E d → ℝ} {G : Fin m → Fin d → E d → ℝ}
    (h : WeakEq D a W Dv f G) (hDv : ∀ α i, MemLp (Dv α i) 2 (om D))
    (hf : ∀ α, MemLp (f α) 2 (om D)) (hG : ∀ α i, MemLp (G α i) 2 (om D))
    {w : Fin m → E d → ℝ} {Dw : Fin m → Fin d → E d → ℝ} (hw : ∀ α, Approx D W (w α) (Dw α)) :
    ∫ x in D.carrier, ∑ α, ∑ i, fl a Dv α i x * Dw α i x =
      (∫ x in D.carrier, ∑ α, f α x * w α x) + ∫ x in D.carrier, ∑ α, ∑ i, G α i x * Dw α i x := by
  choose η hη h0 h1 using hw
  have lim (P : Fin m → Fin d → E d → ℝ) (hP : ∀ α i, MemLp (P α i) 2 (om D)) :
      Tendsto (fun n => ∫ x in D.carrier, ∑ α, ∑ i, P α i x * partialDeriv i (η α n) x) atTop
        (𝓝 (∫ x in D.carrier, ∑ α, ∑ i, P α i x * Dw α i x)) := by
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
      imul (hP α i) (h1 α i).mem_lim]
    refine (tendsto_finsetSum Finset.univ fun α _ => ?_).congr fun n => (integral_finsetSum _
      fun α _ => integrable_finsetSum _ fun i _ => imul (hP α i) ((h1 α i).mem n)).symm
    rw [integral_finsetSum _ fun i _ => imul (hP α i) (h1 α i).mem_lim]
    refine (tendsto_finsetSum Finset.univ fun i _ => ?_).congr fun n => (integral_finsetSum _
      fun i _ => imul (hP α i) ((h1 α i).mem n)).symm
    exact (L2Lim.const (hP α i)).integral_mul (h1 α i)
  have lim' : Tendsto (fun n => ∫ x in D.carrier, ∑ α, f α x * η α n x) atTop
      (𝓝 (∫ x in D.carrier, ∑ α, f α x * w α x)) := by
    rw [integral_finsetSum _ fun α _ => imul (hf α) (h0 α).mem_lim]
    refine (tendsto_finsetSum Finset.univ fun α _ => ?_).congr fun n => (integral_finsetSum _
      fun α _ => imul (hf α) ((h0 α).mem n)).symm
    exact (L2Lim.const (hf α)).integral_mul (h0 α)
  exact tendsto_nhds_unique (lim _ fun α i => fl_memLp a hDv α i)
    ((lim'.add (lim _ hG)).congr fun n => (h (fun α => η α n) fun α => hη α n).symm)

/-- Dirichlet-type elliptic form: `EllForm` with `C₀ = 0` and a Poincaré inequality -/
private structure DirForm (D : C2Domain d) (m : ℕ) (a : Fin m → Fin d → Fin m → Fin d → ℝ)
    (W : Set (E d)) (c₀ Cp : ℝ) : Prop where
  form : EllForm D m a W c₀ 0
  Cp_nonneg : 0 ≤ Cp
  poinc : ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ), Approx D W u Du →
    n2 (om D) u ≤ Cp * ∑ i, n2 (om D) (Du i)

variable {a : Fin m → Fin d → Fin m → Fin d → ℝ} {W : Set (E d)} {c₀ Cp : ℝ}

/-- a priori bound -/
private lemma DirForm.bound (hF : DirForm D m a W c₀ Cp) {w : Fin m → E d → ℝ}
    {Dw : Fin m → Fin d → E d → ℝ} {f : Fin m → E d → ℝ} {G : Fin m → Fin d → E d → ℝ}
    (hw : ∀ α, Approx D W (w α) (Dw α)) (hf : ∀ α, MemLp (f α) 2 (om D))
    (hG : ∀ α i, MemLp (G α i) 2 (om D)) (h : WeakEq D a W Dw f G) :
    nA D Dw ≤ m * d / c₀ * (1 + Cp) * (∑ α, n2 (om D) (f α) + nA D G) := by
  have hc := hF.form.pos
  have hCp := hF.Cp_nonneg
  have hm (α i) : MemLp (Dw α i) 2 (om D) := (hw α).h1.memD i
  have h1 := hF.form.coer w Dw hw
  rw [h.test hm hf hG hw, zero_mul, add_zero] at h1
  set y := nA D Dw with hy
  have hy0 : 0 ≤ y := nA_nonneg _
  have k1 : 0 ≤ ∑ α, n2 (om D) (f α) := Finset.sum_nonneg fun _ _ => n2_nonneg _
  have k2 : 0 ≤ nA D G := nA_nonneg _
  have b1 : ∫ x in D.carrier, ∑ α, f α x * w α x ≤ (∑ α, n2 (om D) (f α)) * (Cp * y) := by
    rw [integral_finsetSum _ fun α _ => imul (hf α) (hw α).h1.mem, Finset.sum_mul]
    refine Finset.sum_le_sum fun α _ => (le_abs_self _).trans
      ((abs_integral_mul_le (hf α) (hw α).h1.mem).trans
        (mul_le_mul_of_nonneg_left ?_ (n2_nonneg _)))
    refine (hF.poinc _ _ (hw α)).trans (mul_le_mul_of_nonneg_left ?_ hCp)
    exact Finset.single_le_sum (f := fun α => ∑ i, n2 (om D) (Dw α i))
      (fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _) (Finset.mem_univ α)
  have b2 := (le_abs_self _).trans (pair_le hG hm)
  have h3 : y ^ 2 ≤ m * d * ∑ α, ∑ i, n2 (om D) (Dw α i) ^ 2 := by
    rw [hy, nA]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_univ, Fintype.card_fin, mul_assoc, Finset.mul_sum (a := (d : ℝ))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by positivity)
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
  have h4 : c₀ * y ^ 2 ≤ m * d * ((1 + Cp) * (∑ α, n2 (om D) (f α) + nA D G) * y) := by
    have h5 : c₀ * ∑ α, ∑ i, n2 (om D) (Dw α i) ^ 2 ≤
        (1 + Cp) * (∑ α, n2 (om D) (f α) + nA D G) * y := by
      have e1 : 0 ≤ (∑ α, n2 (om D) (f α)) * y := by positivity
      have e2 : 0 ≤ Cp * nA D G * y := by positivity
      nlinarith
    calc c₀ * y ^ 2 ≤ c₀ * (m * d * ∑ α, ∑ i, n2 (om D) (Dw α i) ^ 2) := by gcongr
      _ = m * d * (c₀ * ∑ α, ∑ i, n2 (om D) (Dw α i) ^ 2) := by ring
      _ ≤ _ := by gcongr
  by_cases h0 : y = 0
  · rw [h0]; positivity
  have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm h0)
  have h6 : c₀ * y ≤ m * d * ((1 + Cp) * (∑ α, n2 (om D) (f α) + nA D G)) := by
    refine le_of_mul_le_mul_right ?_ hyp
    calc c₀ * y * y = c₀ * y ^ 2 := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  rw [← mul_le_mul_iff_right₀ hc]
  refine h6.trans (le_of_eq ?_)
  field_simp

/-- the bounded operator `P ↦ a ∂P` on the graph space -/
private noncomputable def TG (D : C2Domain d) (a : Fin m → Fin d → Fin m → Fin d → ℝ) :
    Gr D m →L[ℝ] Gr D m :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m × Option (Fin d) =>
      Lp ℝ 2 (om D)).symm : (Fin m × Option (Fin d) → Lp ℝ 2 (om D)) →L[ℝ] Gr D m) ∘L
    ContinuousLinearMap.pi fun q : Fin m × Option (Fin d) => q.2.elim 0 fun i =>
      ∑ β, ∑ j, a q.1 i β j • PiLp.proj 2 (fun _ : Fin m × Option (Fin d) =>
        Lp ℝ 2 (om D)) (β, some j)

private lemma TG_apply (a : Fin m → Fin d → Fin m → Fin d → ℝ)
    {F : Fin m × Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D)) :
    TG D a (mkG F hF) = mkG (fun q => q.2.elim (fun _ => 0) (fl a (fun β j => F (β, some j)) q.1))
      (by
        rintro ⟨α, _ | i⟩
        · exact MemLp.zero'
        · exact fl_memLp a (fun β j => hF _) α i) := by
  ext1 ⟨α, o⟩
  cases o with
  | none =>
    change (0 : Lp ℝ 2 (om D)) = MemLp.toLp (fun _ => 0) MemLp.zero'
    exact (MemLp.toLp_zero _).symm
  | some i =>
    change (∑ β, ∑ j, a α i β j • PiLp.proj 2 (fun _ : Fin m × Option (Fin d) => Lp ℝ 2 (om D))
      (β, some j) :
      Gr D m →L[ℝ] Lp ℝ 2 (om D)) (mkG F hF) = MemLp.toLp _
        (fl_memLp a (P := fun β j => F (β, some j)) (fun β j => hF _) α i)
    simp only [sum_apply, smul_apply]
    refine Lp.ext ?_
    refine EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h1 : ∀ β, ⇑(∑ j, a α i β j • (mkG F hF) (β, some j)) =ᵐ[om D]
        fun x => ∑ j, a α i β j * F (β, some j) x := fun β => by
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      have h2 : ∀ j, ⇑(a α i β j • (mkG F hF) (β, some j)) =ᵐ[om D]
          fun x => a α i β j * F (β, some j) x := fun j => by
        filter_upwards [Lp.coeFn_smul (a α i β j) ((mkG F hF) (β, some j)),
          (hF (β, some j)).coeFn_toLp] with x h3 h4
        rw [h3, Pi.smul_apply, smul_eq_mul]
        exact congrArg _ h4
      filter_upwards [ae_all_iff.mpr h2] with x hx
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => hx j
    filter_upwards [ae_all_iff.mpr h1] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun β _ => hx β

private lemma sum_index (g : Fin m × Option (Fin d) → ℝ) :
    ∑ q, g q = ∑ α, g (α, none) + ∑ α, ∑ i, g (α, some i) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => Fintype.sum_option _

/-- **Existence** (Lax–Milgram). -/
private lemma DirForm.exists_sol (hF : DirForm D m a W c₀ Cp) {f : Fin m → E d → ℝ}
    {G : Fin m → Fin d → E d → ℝ} (hf : ∀ α, MemLp (f α) 2 (om D))
    (hG : ∀ α i, MemLp (G α i) 2 (om D)) :
    ∃ (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ),
      (∀ α, Approx D W (w α) (Dw α)) ∧ WeakEq D a W Dw f G := by
  have hc := hF.form.pos
  have hCp := hF.Cp_nonneg
  let K := Kc D W m
  have : CompleteSpace K := (Kc_closed D W m).completeSpace_coe
  let B : K →L[ℝ] K →L[ℝ] ℝ :=
    (innerSL ℝ : Gr D m →L[ℝ] Gr D m →L[ℝ] ℝ).bilinearComp (TG D a ∘L K.subtypeL) K.subtypeL
  have hBap (P Q : K) : B P Q = inner ℝ (TG D a P) (Q : Gr D m) := rfl
  have hB {F F' : Fin m × Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D))
      (hF' : ∀ q, MemLp (F' q) 2 (om D)) : inner ℝ (TG D a (mkG F hF)) (mkG F' hF') =
        ∫ x in D.carrier, ∑ α, ∑ i, fl a (fun β j => F (β, some j)) α i x * F' (α, some i) x := by
    rw [TG_apply, mkG_inner, sum_index, integral_finsetSum _ fun α _ => integrable_finsetSum _
      fun i _ => imul (fl_memLp a (fun β j => hF _) α i) (hF' _)]
    simp only [Option.elim_none, Option.elim_some, zero_mul, integral_zero, Finset.sum_const_zero,
      zero_add]
    exact Finset.sum_congr rfl fun α _ => (integral_finsetSum _ fun i _ =>
      imul (fl_memLp a (fun β j => hF _) α i) (hF' _)).symm
  have hcoer : IsCoercive B := by
    refine ⟨c₀ / (1 + m * d * Cp ^ 2), by positivity, fun P => ?_⟩
    obtain ⟨P, hP⟩ := P
    rw [hBap]
    change _ * ‖P‖ * ‖P‖ ≤ inner ℝ (TG D a P) P
    rw [eq_mkG P] at hP ⊢
    have hm (q) : MemLp (P q : E d → ℝ) 2 (om D) := Lp.memLp _
    have hap := (mem_Kc_iff hm).mp hP
    rw [hB hm hm, mul_assoc, ← pow_two, mkG_norm_sq, sum_index]
    have h1 := hF.form.coer _ _ hap
    rw [zero_mul, add_zero] at h1
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    set S := ∑ α, ∑ i, n2 (om D) (P (α, some i) : E d → ℝ) ^ 2 with hS
    have h2 : ∑ α, n2 (om D) (P (α, none) : E d → ℝ) ^ 2 ≤ m * d * Cp ^ 2 * S := by
      have h3 : ∀ α, n2 (om D) (P (α, none) : E d → ℝ) ^ 2 ≤
          Cp ^ 2 * (d * ∑ i, n2 (om D) (P (α, some i) : E d → ℝ) ^ 2) := fun α => by
        refine (pow_le_pow_left₀ (n2_nonneg _) (hF.poinc _ _ (hap α)) 2).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans ?_) (by positivity)
        rw [Finset.card_univ, Fintype.card_fin]
      by_cases hm0 : m = 0
      · subst hm0; simp [hS]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      calc _ ≤ ∑ α, Cp ^ 2 * (d * ∑ i, n2 (om D) (P (α, some i) : E d → ℝ) ^ 2) :=
            Finset.sum_le_sum fun α _ => h3 α
        _ = 1 * (d * Cp ^ 2 * S) := by simp only [hS, Finset.mul_sum]; ring_nf
        _ ≤ m * (d * Cp ^ 2 * S) := by
            have : 0 ≤ S := by positivity
            gcongr
        _ = _ := by ring
    linarith
  -- the right-hand side
  let r : Fin m × Option (Fin d) → E d → ℝ := arr f G
  have hr (q) : MemLp (r q) 2 (om D) := by
    obtain ⟨α, _ | i⟩ := q
    · exact hf α
    · exact hG α i
  let L : K →L[ℝ] ℝ := (innerSL ℝ (mkG r hr)) ∘L K.subtypeL
  let u : K := hcoer.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ K).symm L)
  have hu (Q : K) : B u Q = L Q := by
    rw [← hcoer.continuousLinearEquivOfBilin_apply]
    simp only [u, ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  have hum (q) : MemLp ((u : Gr D m) q : E d → ℝ) 2 (om D) := Lp.memLp _
  have huK : mkG _ hum ∈ K := by rw [← eq_mkG]; exact u.2
  refine ⟨fun α => ((u : Gr D m) (α, none) : E d → ℝ), fun α i => ((u : Gr D m) (α, some i)),
    (mem_Kc_iff hum).mp huK, fun η hη => ?_⟩
  have h1 := hu ⟨grMap D W m ⟨η, hη⟩, (LinearMap.range _).le_topologicalClosure ⟨_, rfl⟩⟩
  rw [hBap] at h1
  change inner ℝ (TG D a (u : Gr D m)) (mkG _ (arr_memLp hη)) =
    inner ℝ (mkG r hr) (mkG _ (arr_memLp hη)) at h1
  rw [eq_mkG (u : Gr D m), hB, mkG_inner, sum_index] at h1
  refine h1.trans ?_
  have hp (α i) : MemLp (partialDeriv i (η α)) 2 (om D) := (hη α).memLp_pd i _
  rw [integral_finsetSum _ fun α _ => imul (hf α) ((hη α).memLp _),
    integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => imul (hG α i) (hp α i)]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun α _ => ?_)
  rw [integral_finsetSum _ fun i _ => imul (hG α i) (hp α i)]
  rfl

end DirichletPart

/-! ### The Dirichlet problem with a time parameter

Time integrals of `H¹₀(Ω)` families, and jointly measurable solutions of the Dirichlet problem
when the data depend on time. -/

section DirichletTimePart

variable {d : ℕ} {D : C2Domain d} {m : ℕ} {T : ℝ}

private lemma ae_Ioc {p : ℝ → Prop} (h : ∀ᵐ s ∂tm T, p s) {t : ℝ} (ht : t ≤ T) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), p s := ae_mono (par_ioc_le ht) h

/-- Fubini for the pairing of a time integral with a fixed function -/
private lemma pair_time_integral {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T))
    {ξ : E d → ℝ} (hξ : MemLp ξ 2 (om D)) {t : ℝ} (ht : t ≤ T) :
    ∫ x in D.carrier, (∫ s in Ioc 0 t, G s x) * ξ x =
      ∫ s in Ioc 0 t, ∫ x in D.carrier, G s x * ξ x := by
  have hi : Integrable (uncurry fun s x => G s x * ξ x)
      ((volume.restrict (Ioc 0 t)).prod (om D)) := by
    refine (imul hG (memLp_snd (T := T) hξ)).mono_measure ?_
    exact Measure.prod_mono (par_ioc_le ht) le_rfl
  rw [integral_integral_swap hi]
  exact integral_congr_ae (.of_forall fun x => (integral_mul_const _ _).symm)

/-- the time integral of a slice derivative is the weak derivative of the time integral -/
private lemma weak_time_integral {i : Fin d} {f g : ℝ → E d → ℝ} (h : D.IsSliceDeriv T i f g)
    {t : ℝ}
    (ht : t ≤ T) : IsWeakPartialDerivOn D.carrier i (fun x => ∫ s in Ioc 0 t, f s x)
      (fun x => ∫ s in Ioc 0 t, g s x) := by
  intro ψ hψ
  have hψ' := C1c.of_test hψ
  obtain ⟨hf, hg, hw⟩ := sliceDeriv_iff.mp h
  rw [pair_time_integral hf (hψ'.memLp_pd i _) ht, pair_time_integral hg (hψ'.memLp _) ht,
    ← integral_neg]
  exact integral_congr_ae ((ae_Ioc hw ht).mono fun s hs => hs ψ hψ)

private lemma H1_time_integral {f : ℝ → E d → ℝ} {g : Fin d → ℝ → E d → ℝ}
    (hf : MemLp (uncurry f) 2 (Qm D T)) (h : ∀ i, D.IsSliceDeriv T i f (g i)) {t : ℝ}
    (ht : t ≤ T) : H1 D (fun x => ∫ s in Ioc 0 t, f s x) fun i x => ∫ s in Ioc 0 t, g i s x :=
  ⟨(n2_integral_le hf le_rfl ht).1, fun i =>
    (n2_integral_le (sliceDeriv_iff.mp (h i)).2.1 le_rfl ht).1,
    fun i => weak_time_integral (h i) ht⟩

/-- the closure of test graphs is stable under time integration -/
private lemma Kc_time_integral {W : Set (E d)} {F : Fin m × Option (Fin d) → ℝ → E d → ℝ}
    (hF : ∀ q, MemLp (uncurry (F q)) 2 (Qm D T))
    (h : ∀ᵐ t ∂tm T, ∀ α, Approx D W (F (α, none) t) fun i => F (α, some i) t) {t : ℝ}
    (ht : t ≤ T) (α : Fin m) :
    Approx D W (fun x => ∫ s in Ioc 0 t, F (α, none) s x)
      fun i x => ∫ s in Ioc 0 t, F (α, some i) s x := by
  have hm (q) : MemLp (fun x => ∫ s in Ioc 0 t, F q s x) 2 (om D) :=
    (n2_integral_le (hF q) le_rfl ht).1
  refine (mem_Kc_iff hm).mp ?_ α
  have : CompleteSpace (Kc D W m) := (Kc_closed D W m).completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal (Kc D W m), Submodule.mem_orthogonal]
  intro ξ hξ
  have hξm (q) : MemLp (ξ q : E d → ℝ) 2 (om D) := Lp.memLp _
  rw [real_inner_comm, eq_mkG ξ, mkG_inner]
  have e (q) := pair_time_integral (hF q) (hξm q) ht
  simp only [e]
  have hi (q) : Integrable (fun s => ∫ x in D.carrier, F q s x * (ξ q : E d → ℝ) x)
      (volume.restrict (Ioc 0 t)) :=
    (integrable_slice_mul (hF q) (memLp_snd (hξm q))).mono_measure (par_ioc_le ht)
  rw [← integral_finsetSum _ fun q _ => hi q]
  have hs : ∀ᵐ s ∂tm T, ∀ q, MemLp (F q s) 2 (om D) :=
    ae_all_iff.mpr fun q => slice_memLp (hF q)
  have hz : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      ∑ q, ∫ x in D.carrier, F q s x * (ξ q : E d → ℝ) x = 0 := by
    filter_upwards [ae_Ioc h ht, ae_Ioc hs ht] with s h1 h2
    have h3 := (Submodule.mem_orthogonal _ _).mp hξ _ ((mem_Kc_iff h2).mpr h1)
    rw [eq_mkG ξ, mkG_inner] at h3
    exact h3
  rw [integral_congr_ae hz, integral_zero]

variable {a : Fin m → Fin d → Fin m → Fin d → ℝ} {W : Set (E d)} {c₀ Cp : ℝ}

/-- symmetry of the bilinear form -/
private lemma fl_symm (hs : ∀ α i β j, a α i β j = a β j α i) (P Q : Fin m → Fin d → E d → ℝ)
    (x : E d) :
    ∑ α, ∑ i, fl a P α i x * Q α i x = ∑ α, ∑ i, fl a Q α i x * P α i x := by
  have e (P Q : Fin m → Fin d → E d → ℝ) : ∑ α, ∑ i, fl a P α i x * Q α i x =
      ∑ q : Fin m × Fin d, ∑ r : Fin m × Fin d,
        a q.1 q.2 r.1 r.2 * P r.1 r.2 x * Q q.1 q.2 x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, fl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_mul _ _ _
  rw [e, e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  rw [hs]; ring

/-- **The Dirichlet problem with time as a parameter**, with jointly measurable solution. -/
private lemma DirForm.exists_sol_time (hF : DirForm D m a W c₀ Cp)
    (hs : ∀ α i β j, a α i β j = a β j α i) {f : Fin m → ℝ → E d → ℝ}
    {G : Fin m → Fin d → ℝ → E d → ℝ} (hf : ∀ α, MemLp (uncurry (f α)) 2 (Qm D T))
    (hG : ∀ α i, MemLp (uncurry (G α i)) 2 (Qm D T)) :
    ∃ (w : Fin m → ℝ → E d → ℝ) (Dw : Fin m → Fin d → ℝ → E d → ℝ),
      (∀ α, MemLp (uncurry (w α)) 2 (Qm D T)) ∧
      (∀ α i, D.IsSliceDeriv T i (w α) (Dw α i)) ∧
      (∀ᵐ t ∂tm T, ∀ α, Approx D W (w α t) fun i => Dw α i t) ∧
      ∀ᵐ t ∂tm T, WeakEq D a W (fun α i => Dw α i t) (fun α => f α t) fun α i => G α i t := by
  have hc := hF.form.pos
  have hCp := hF.Cp_nonneg
  have hsl : ∀ᵐ t ∂tm T, (∀ α, MemLp (f α t) 2 (om D)) ∧ ∀ α i, MemLp (G α i t) 2 (om D) :=
    (ae_all_iff.mpr fun α => slice_memLp (hf α)).and
      (ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => slice_memLp (hG α i))
  -- slice-wise solutions
  have hex : ∀ t, ∃ F : Fin m × Option (Fin d) → E d → ℝ,
      ((∀ α, MemLp (f α t) 2 (om D)) ∧ ∀ α i, MemLp (G α i t) 2 (om D)) →
      (∀ α, Approx D W (F (α, none)) fun i => F (α, some i)) ∧
        WeakEq D a W (fun α i => F (α, some i)) (fun α => f α t) fun α i => G α i t := by
    intro t
    by_cases h : (∀ α, MemLp (f α t) 2 (om D)) ∧ ∀ α i, MemLp (G α i t) 2 (om D)
    · obtain ⟨w, Dw, h1, h2⟩ := hF.exists_sol h.1 h.2
      exact ⟨arr w Dw, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose S hS using hex
  set C := (1 + Cp) * (m * d / c₀ * (1 + Cp)) with hC
  have hC0 : 0 ≤ C := by positivity
  let M (t : ℝ) := C * (∑ α, n2 (om D) (f α t) + ∑ α, ∑ i, n2 (om D) (G α i t))
  have hM : MemLp M 2 (tm T) := by
    refine MemLp.const_mul (MemLp.add ?_ ?_) C
    · exact memLp_finsetSum _ fun α _ => n2_slice_memLp (hf α)
    · exact memLp_finsetSum _ fun α _ => memLp_finsetSum _ fun i _ => n2_slice_memLp (hG α i)
  have hSm : ∀ᵐ t ∂tm T, ∀ q, MemLp (S t q) 2 (om D) ∧ n2 (om D) (S t q) ≤ M t := by
    filter_upwards [hsl] with t ht
    obtain ⟨h1, h2⟩ := hS t ht
    have hb := hF.bound h1 ht.1 ht.2 h2
    set K := ∑ α, n2 (om D) (f α t) + nA D fun α i => G α i t with hK
    have hK0 : 0 ≤ K := add_nonneg (Finset.sum_nonneg fun _ _ => n2_nonneg _) (nA_nonneg _)
    have hMK : M t = C * K := rfl
    rintro ⟨α, _ | i⟩
    · refine ⟨(h1 α).h1.mem, (hF.poinc _ _ (h1 α)).trans ?_⟩
      have h3 : ∑ i, n2 (om D) (S t (α, some i)) ≤ nA D fun α i => S t (α, some i) :=
        Finset.single_le_sum (f := fun α => ∑ i, n2 (om D) (S t (α, some i)))
          (fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _) (Finset.mem_univ α)
      refine (mul_le_mul_of_nonneg_left (h3.trans hb) hCp).trans ?_
      rw [hMK, hC]
      have : 0 ≤ m * d / c₀ * (1 + Cp) * K := by positivity
      linarith
    · refine ⟨(h1 α).h1.memD i,
        (n2_le_nA (fun α i => S t (α, some i)) α i).trans (hb.trans ?_)⟩
      rw [hMK, hC]
      have : 0 ≤ Cp * (m * d / c₀ * (1 + Cp) * K) := by positivity
      linarith
  -- weak measurability through the adjoint problem
  have hmeas (q) (ψ : E d → ℝ) (hψ : IsTestFunctionOn D.carrier ψ) :
      AEStronglyMeasurable (fun t => ∫ x in D.carrier, S t q x * ψ x) (tm T) := by
    have hψ' := (C1c.of_test hψ).memLp (om D)
    let r : Fin m × Option (Fin d) → E d → ℝ := fun p => if p = q then ψ else fun _ => 0
    have hr (p) : MemLp (r p) 2 (om D) := by
      simp only [r]; split_ifs
      · exact hψ'
      · exact MemLp.zero'
    obtain ⟨v, Dv, hv, hvw⟩ := hF.exists_sol (f := fun α => r (α, none))
      (G := fun α i => r (α, some i)) (fun α => hr _) fun α i => hr _
    have hDvm (α i) : MemLp (Dv α i) 2 (om D) := (hv α).h1.memD i
    have key : ∀ᵐ t ∂tm T, (∑ α, ∫ x in D.carrier, f α t x * v α x) +
        ∑ α, ∑ i, ∫ x in D.carrier, G α i t x * Dv α i x = ∫ x in D.carrier, S t q x * ψ x := by
      filter_upwards [hsl, hSm] with t ht hSt
      obtain ⟨h1, h2⟩ := hS t ht
      have e1 := h2.test (fun α i => (hSt _).1) ht.1 ht.2 hv
      have e2 := hvw.test hDvm (fun α => hr _) (fun α i => hr _) h1
      simp only [fl_symm hs (fun α i => S t (α, some i)) Dv] at e1
      rw [e1] at e2
      rw [integral_finsetSum _ fun α _ => imul (ht.1 α) (hv α).h1.mem,
        integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
          imul (ht.2 α i) (hDvm α i)] at e2
      have e3 : ∀ α, ∫ x in D.carrier, ∑ i, G α i t x * Dv α i x =
          ∑ i, ∫ x in D.carrier, G α i t x * Dv α i x := fun α =>
        integral_finsetSum _ fun i _ => imul (ht.2 α i) (hDvm α i)
      simp only [e3] at e2
      rw [e2, integral_finsetSum _ fun α _ => imul (hr _) (hSt _).1,
        integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => imul (hr _) (hSt _).1]
      have e4 : ∀ α, ∫ x in D.carrier, ∑ i, r (α, some i) x * S t (α, some i) x =
          ∑ i, ∫ x in D.carrier, r (α, some i) x * S t (α, some i) x := fun α =>
        integral_finsetSum _ fun i _ => imul (hr _) (hSt _).1
      simp only [e4]
      rw [← sum_index (fun p => ∫ x in D.carrier, r p x * S t p x), Finset.sum_eq_single q]
      · simp [r, mul_comm]
      · intro p _ hp; simp [r, hp]
      · simp
    refine AEStronglyMeasurable.congr (AEStronglyMeasurable.add ?_ ?_) key
    · exact Finset.aestronglyMeasurable_fun_sum _ fun α _ =>
        (integrable_slice_mul (hf α) (memLp_snd (hv α).h1.mem)).aestronglyMeasurable
    · exact Finset.aestronglyMeasurable_fun_sum _ fun α _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          (integrable_slice_mul (hG α i) (memLp_snd (hDvm α i))).aestronglyMeasurable
  choose U hU hUS using fun q => joint_of_weak hM (hSm.mono fun t ht => ht q) (hmeas q)
  have hUS' : ∀ᵐ t ∂tm T, ∀ q, U q t =ᵐ[om D] S t q := ae_all_iff.mpr hUS
  have hap : ∀ᵐ t ∂tm T, ∀ α, Approx D W (U (α, none) t) fun i => U (α, some i) t := by
    filter_upwards [hsl, hUS'] with t ht hUt α
    obtain ⟨η, h0, h1, h2⟩ := (hS t ht).1 α
    exact ⟨η, h0, h1.congr (fun _ => .rfl) (hUt _).symm,
      fun i => (h2 i).congr (fun _ => .rfl) (hUt _).symm⟩
  refine ⟨fun α => U (α, none), fun α i => U (α, some i), fun α => hU _, fun α i => ?_, hap, ?_⟩
  · exact sliceDeriv_iff.mpr ⟨hU _, hU _, hap.mono fun t ht => (ht α).h1.weak i⟩
  · filter_upwards [hsl, hUS'] with t ht hUt
    intro η hη
    rw [← (hS t ht).2 η hη]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hUt] with x hx
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by
      change a α i β j * U (β, some j) t x = _
      rw [hx]

end DirichletTimePart

/-! ### The displacement: first order

The bound of the gradients of the displacement and of the velocity, by Grönwall's inequality. -/

section DisplacementFirstPart

variable {d : ℕ} {D : C2Domain d} {m : ℕ} {T : ℝ}

private lemma Approx.add {W : Set (E d)} {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ}
    (h : Approx D W u Du) (h' : Approx D W v Dv) :
    Approx D W (fun x => u x + v x) (fun i x => Du i x + Dv i x) := by
  obtain ⟨η, hη, h0, h1⟩ := h
  obtain ⟨ξ, hξ, h0', h1'⟩ := h'
  refine ⟨fun k x => η k x + ξ k x, fun k => (hη k).add (hξ k), h0.add h0', fun i => ?_⟩
  exact ((h1 i).add (h1' i)).congr
    (fun k => .of_forall fun x => (pd_add (hη k).smooth (hξ k).smooth i x).symm) .rfl

/-- test functions of one domain as a vector space -/
private def tS (D : C2Domain d) : Submodule ℝ (E d → ℝ) where
  carrier := {η | C1c D.carrier η}
  add_mem' h h' := C1c.add h h'
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' c _ h := C1c.mul_left (contDiff_const (c := c)) h

/-- a weak derivative from a bound on the functional -/
private lemma weak_of_test_bound {f : E d → ℝ} (hf : MemLp f 2 (om D)) (i : Fin d) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ ψ, C1c D.carrier ψ →
      |∫ x in D.carrier, f x * partialDeriv i ψ x| ≤ C * n2 (om D) ψ) :
    ∃ g, MemLp g 2 (om D) ∧ n2 (om D) g ≤ C ∧ IsWeakPartialDerivOn D.carrier i f g := by
  let Λ : tS D →ₗ[ℝ] ℝ :=
    { toFun := fun ψ => -∫ x in D.carrier, f x * partialDeriv i ψ.1 x
      map_add' := fun ψ ξ => by
        have e : ∀ x, f x * partialDeriv i (ψ + ξ : tS D).1 x =
            f x * partialDeriv i ψ.1 x + f x * partialDeriv i ξ.1 x := fun x => by
          rw [← mul_add]; congr 1
          exact pd_add ψ.2.smooth ξ.2.smooth i x
        simp only [e]
        rw [integral_add (imul hf (ψ.2.memLp_pd i _)) (imul hf (ξ.2.memLp_pd i _))]; ring
      map_smul' := fun c ψ => by
        have e : ∀ x, f x * partialDeriv i (c • ψ : tS D).1 x =
            c * (f x * partialDeriv i ψ.1 x) := fun x => by
          have := pd_const_mul ψ.2.smooth c i x
          change f x * partialDeriv i (fun y => c * ψ.1 y) x = _
          rw [this]; ring
        simp only [e]
        rw [integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
  obtain ⟨g, h1, h2, h3⟩ := riesz_of_bound (μ := om D) (tS D).subtype (fun ψ => ψ.2.memLp _) Λ
    (fun ψ => by
      change |-∫ x in D.carrier, f x * partialDeriv i ψ.1 x| ≤ _
      rw [abs_neg]; exact h _ ψ.2) hC
  refine ⟨g, h1, h2, fun ψ hψ => ?_⟩
  have := h3 ⟨ψ, C1c.of_test hψ⟩
  change -∫ x in D.carrier, f x * partialDeriv i ψ x = ∫ x in D.carrier, g x * ψ x at this
  linarith

/-- `H¹` functions with bounded gradients converging in `L²` -/
private lemma H1_of_bdd_lim {f : ℕ → E d → ℝ} {Df : ℕ → Fin d → E d → ℝ} {g : E d → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ n, H1 D (f n) (Df n)) (hb : ∀ n i, n2 (om D) (Df n i) ≤ C)
    (hl : L2Lim (om D) f g) : ∃ Dg : Fin d → E d → ℝ, H1 D g Dg ∧ ∀ i, n2 (om D) (Dg i) ≤ C := by
  have key (i : Fin d) := weak_of_test_bound hl.mem_lim i hC fun ψ hψ => by
    refine le_of_tendsto (hl.integral_mul (L2Lim.const (hψ.memLp_pd i _))).abs
      (.of_forall fun n => ?_)
    rw [(h n).test hψ i, abs_neg]
    exact (abs_integral_mul_le ((h n).memD i) (hψ.memLp _)).trans
      (mul_le_mul_of_nonneg_right (hb n i) (n2_nonneg _))
  choose Dg h1 h2 h3 using key
  exact ⟨Dg, ⟨hl.mem_lim, h1, h3⟩, h2⟩

/-- Minkowski for finite families -/
private lemma sum_time_le {ι : Type*} [Fintype ι] {F : ι → ℝ → E d → ℝ}
    (hF : ∀ q, MemLp (uncurry (F q)) 2 (Qm D T)) {t : ℝ} (ht : t ≤ T) :
    ∑ q, n2 (om D) (fun x => ∫ s in Ioc 0 t, F q s x) ≤
      ∫ s in Ioc 0 t, ∑ q, n2 (om D) (F q s) := by
  have hi (q) : Integrable (fun s => n2 (om D) (F q s)) (volume.restrict (Ioc 0 t)) :=
    ((n2_slice_memLp (hF q)).integrable (by norm_num)).mono_measure (par_ioc_le ht)
  rw [integral_finsetSum _ fun q _ => hi q]
  exact Finset.sum_le_sum fun q _ => (n2_integral_le (hF q) le_rfl ht).2

private lemma nA_time_le {P : Fin m → Fin d → ℝ → E d → ℝ}
    (hP : ∀ α i, MemLp (uncurry (P α i)) 2 (Qm D T)) {t : ℝ} (ht : t ≤ T) :
    nA D (fun α i x => ∫ s in Ioc 0 t, P α i s x) ≤
      ∫ s in Ioc 0 t, nA D fun α i => P α i s := by
  have h := sum_time_le (F := fun q : Fin m × Fin d => P q.1 q.2) (fun q => hP _ _) ht
  simpa only [nA, Fintype.sum_prod_type] using h

private lemma nA_slice_memLp {P : Fin m → Fin d → ℝ → E d → ℝ}
    (hP : ∀ α i, MemLp (uncurry (P α i)) 2 (Qm D T)) :
    MemLp (fun t => nA D fun α i => P α i t) 2 (tm T) :=
  memLp_finsetSum _ fun α _ => memLp_finsetSum _ fun i _ => n2_slice_memLp (hP α i)

private lemma nA_add_le {P Q : Fin m → Fin d → E d → ℝ} (hP : ∀ α i, MemLp (P α i) 2 (om D))
    (hQ : ∀ α i, MemLp (Q α i) 2 (om D)) :
    nA D (fun α i x => P α i x + Q α i x) ≤ nA D P + nA D Q := by
  rw [nA, nA, nA, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => n2_add_le (hP α i) (hQ α i)

/-- joint square integrability of a primitive in time -/
private lemma memLp_time_integral {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) :
    MemLp (uncurry fun t x => ∫ s in Ioc 0 t, G s x) 2 (Qm D T) := by
  have hm : AEStronglyMeasurable
      (fun p : (ℝ × E d) × ℝ => (Ioc 0 p.1.1).indicator (fun s => G s p.1.2) p.2)
      ((Qm D T).prod (tm T)) := by
    have h1 : AEStronglyMeasurable (fun p : (ℝ × E d) × ℝ => G p.2 p.1.2)
        ((Qm D T).prod (tm T)) := by
      have : QuasiMeasurePreserving (fun p : (ℝ × E d) × ℝ => (p.2, p.1.2))
          ((Qm D T).prod (tm T)) (Qm D T) := by
        have h2 : QuasiMeasurePreserving (Prod.snd : ℝ × E d → E d) (Qm D T) (om D) :=
          Measure.quasiMeasurePreserving_snd
        have h3 := (h2.prodMap (QuasiMeasurePreserving.id (tm T)))
        have h4 := Measure.measurePreserving_swap (μ := om D) (ν := tm T)
        exact h4.quasiMeasurePreserving.comp h3
      exact hG.aestronglyMeasurable.comp_quasiMeasurePreserving this
    have hs : MeasurableSet {p : (ℝ × E d) × ℝ | p.2 ∈ Ioc 0 p.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    exact (h1.indicator hs).congr (.of_forall fun p => by simp [indicator])
  have hm2 := hm.integral_prod_right'
  have hae : AEStronglyMeasurable (uncurry fun t x => ∫ s in Ioc 0 t, G s x)
      (Qm D T) := by
    refine hm2.congr ?_
    have ht : ∀ᵐ y ∂Qm D T, y.1 ∈ Ioo 0 T := by
      have : ∀ᵐ t ∂tm T, t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
      exact Measure.quasiMeasurePreserving_fst.ae this
    filter_upwards [ht] with y hy
    change ∫ s in Ioo 0 T, (Ioc 0 y.1).indicator (fun s => G s y.2) s = ∫ s in Ioc 0 y.1, G s y.2
    rw [setIntegral_indicator measurableSet_Ioc]
    congr 2
    exact inter_eq_right.mpr fun s hs => ⟨hs.1, hs.2.trans_lt hy.2⟩
  refine (memLp_two_iff_integrable_sq hae).mpr ?_
  have hsq : AEStronglyMeasurable (fun y : ℝ × E d =>
      uncurry (fun t x => ∫ s in Ioc 0 t, G s x) y ^ 2) (Qm D T) := hae.pow 2
  rw [integrable_prod_iff hsq]
  have hb : ∀ᵐ t ∂tm T, MemLp (fun x => ∫ s in Ioc 0 t, G s x) 2 (om D) ∧
      n2 (om D) (fun x => ∫ s in Ioc 0 t, G s x) ≤ ∫ s in Ioo 0 T, n2 (om D) (G s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨h1, h2⟩ := n2_integral_le hG le_rfl ht.2.le
    refine ⟨h1, h2.trans ?_⟩
    exact integral_mono_measure (par_ioc_le ht.2.le) (.of_forall fun s => n2_nonneg _)
      ((n2_slice_memLp hG).integrable (by norm_num))
  refine ⟨hb.mono fun t ht => ht.1.integrable_sq, ?_⟩
  refine (integrable_const ((∫ s in Ioo 0 T, n2 (om D) (G s)) ^ 2)).mono
    hsq.norm.integral_prod_right' (hb.mono fun t ht => ?_)
  have h1 : ∫ x in D.carrier, ‖(uncurry (fun t x => ∫ s in Ioc 0 t, G s x) (t, x)) ^ 2‖ =
      n2 (om D) (fun x => ∫ s in Ioc 0 t, G s x) ^ 2 := by
    rw [n2_sq ht.1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [uncurry]
  change ‖∫ x in D.carrier, ‖(uncurry (fun t x => ∫ s in Ioc 0 t, G s x) (t, x)) ^ 2‖‖ ≤ _
  rw [h1, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (n2_nonneg _) ht.2 2

/-- first order data of the displacement problem -/
private structure Disp (D : C2Domain d) (T : ℝ) (a : Fin d → Fin d → Fin d → Fin d → ℝ)
    (Mb Bf B₀ : ℝ)
    (b : Fin d → Fin d → Fin d → Fin d → ℝ → E d → ℝ) (f : Fin d → ℝ → E d → ℝ)
    (u₀ : Fin d → E d → ℝ) (Du₀ : Fin d → Fin d → E d → ℝ) (w : Fin d → ℝ → E d → ℝ)
    (Dw : Fin d → Fin d → ℝ → E d → ℝ) : Prop where
  b_meas : ∀ α i k l, AEStronglyMeasurable (uncurry (b α i k l)) (Qm D T)
  b_bdd : ∀ α i k l, ∀ᵐ y ∂Qm D T, |b α i k l y.1 y.2| ≤ Mb
  f_mem : ∀ α, MemLp (uncurry (f α)) 2 (Qm D T)
  f_bd : ∀ᵐ t ∂tm T, ∑ α, n2 (om D) (f α t) ≤ Bf
  u0_ap : ∀ α, Approx D D.carrier (u₀ α) (Du₀ α)
  u0_bd : nA D Du₀ ≤ B₀
  w_mem : ∀ α, MemLp (uncurry (w α)) 2 (Qm D T)
  Dw_mem : ∀ α i, MemLp (uncurry (Dw α i)) 2 (Qm D T)
  w_ap : ∀ᵐ t ∂tm T, ∀ α, Approx D D.carrier (w α t) fun i => Dw α i t
  eq : ∀ᵐ t ∂tm T, WeakEq D a D.carrier (fun α i => Dw α i t) (fun α => f α t) fun α i x =>
    -∑ k, ∑ l, b α i k l t x * (Du₀ k l x + ∫ s in Ioc 0 t, Dw k l s x)

/-- the elastic stress of an array -/
private lemma stress_bound {Mb : ℝ} (hMb : 0 ≤ Mb) {b : Fin d → Fin d → Fin d → Fin d → E d → ℝ}
    (hb : ∀ α i k l, AEStronglyMeasurable (b α i k l) (om D))
    (hbb : ∀ α i k l, ∀ᵐ x ∂om D, |b α i k l x| ≤ Mb) {P : Fin d → Fin d → E d → ℝ}
    (hP : ∀ α i, MemLp (P α i) 2 (om D)) :
    (∀ α i, MemLp (fun x => -∑ k, ∑ l, b α i k l x * P k l x) 2 (om D)) ∧
      ∀ α i, n2 (om D) (fun x => -∑ k, ∑ l, b α i k l x * P k l x) ≤ Mb * nA D P := by
  have h1 (α i k l) : MemLp (fun x => b α i k l x * P k l x) 2 (om D) :=
    memLp_mul_bdd (hb α i k l) (hbb α i k l) (hP k l)
  refine ⟨fun α i => (memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ =>
    h1 α i k l).neg, fun α i => ?_⟩
  rw [n2_neg, nA, Finset.mul_sum]
  refine (n2_sum_le _ fun k _ => memLp_finsetSum _ fun l _ => h1 α i k l).trans
    (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.mul_sum]
  exact (n2_sum_le _ fun l _ => h1 α i k l).trans
    (Finset.sum_le_sum fun l _ => n2_mul_le hMb (hbb α i k l) (hP k l))

/-- **First order bound** for the displacement. -/
private lemma disp_first {a : Fin d → Fin d → Fin d → Fin d → ℝ} {c₀ Cp : ℝ}
    (hF : DirForm D d a D.carrier c₀ Cp) (hT : 0 < T) {Mb Bf B₀ : ℝ} (hMb : 0 ≤ Mb)
    (hBf : 0 ≤ Bf) (hB₀ : 0 ≤ B₀) :
    ∃ C, 0 ≤ C ∧ ∀ b f u₀ Du₀ w Dw, Disp D T a Mb Bf B₀ b f u₀ Du₀ w Dw →
      (∀ᵐ t ∂tm T, nA D (fun α i => Dw α i t) ≤ C) ∧
      ∀ t, t ≤ T → nA D (fun α i x => Du₀ α i x + ∫ s in Ioc 0 t, Dw α i s x) ≤ C := by
  have hc := hF.form.pos
  have hCp := hF.Cp_nonneg
  set K : ℝ := d * d / c₀ * (1 + Cp) with hK
  have hK0 : 0 ≤ K := by positivity
  set β : ℝ := K * (d * d * Mb) with hβ
  have hβ0 : 0 ≤ β := by positivity
  set C₁ : ℝ := (K * Bf + β * B₀) * Real.exp (β * T) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + B₀ + C₁ * T, by positivity, fun b f u₀ Du₀ w Dw h => ?_⟩
  have hDu₀ (α i) : MemLp (Du₀ α i) 2 (om D) := (h.u0_ap α).h1.memD i
  have hI (t : ℝ) (ht : t ≤ T) (α i) : MemLp (fun x => ∫ s in Ioc 0 t, Dw α i s x) 2 (om D) :=
    (n2_integral_le (h.Dw_mem α i) le_rfl ht).1
  have hDU (t : ℝ) (ht : t ≤ T) : nA D (fun α i x => Du₀ α i x + ∫ s in Ioc 0 t, Dw α i s x) ≤
      B₀ + ∫ s in Ioc 0 t, nA D fun α i => Dw α i s :=
    (nA_add_le hDu₀ (hI t ht)).trans (add_le_add h.u0_bd (nA_time_le h.Dw_mem ht))
  have hbm : ∀ᵐ t ∂tm T, ∀ α i k l, AEStronglyMeasurable (b α i k l t) (om D) :=
    ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
      ae_all_iff.mpr fun l => slice_aesm (h.b_meas α i k l)
  have hfs : ∀ᵐ t ∂tm T, ∀ α, MemLp (f α t) 2 (om D) :=
    ae_all_iff.mpr fun α => slice_memLp (h.f_mem α)
  have hbb : ∀ᵐ t ∂tm T, ∀ α i k l, ∀ᵐ x ∂om D, |b α i k l t x| ≤ Mb :=
    ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
      ae_all_iff.mpr fun l => ae_slice (h.b_bdd α i k l)
  have hi : Integrable (fun t => nA D fun α i => Dw α i t) (tm T) :=
    (nA_slice_memLp h.Dw_mem).integrable (by norm_num)
  have h1 : ∀ᵐ t ∂tm T, nA D (fun α i => Dw α i t) ≤
      (K * Bf + β * B₀) + β * ∫ s in Ioc 0 t, nA D fun α i => Dw α i s := by
    filter_upwards [h.w_ap, h.eq, h.f_bd, hbm, hbb, hfs, ae_restrict_mem measurableSet_Ioo]
      with t h2 h3 h4 h5 h6 h7 ht
    have hP (α i) : MemLp (fun x => Du₀ α i x + ∫ s in Ioc 0 t, Dw α i s x) 2 (om D) :=
      (hDu₀ α i).add (hI t ht.2.le α i)
    obtain ⟨g1, g2⟩ := stress_bound hMb h5 h6 hP
    refine (hF.bound h2 h7 g1 h3).trans ?_
    have g3 := nA_le g2
    have g4 := hDU t ht.2.le
    have e1 : (d : ℝ) * d * (Mb * nA D fun α i x => Du₀ α i x + ∫ s in Ioc 0 t, Dw α i s x) ≤
        d * d * Mb * (B₀ + ∫ s in Ioc 0 t, nA D fun α i => Dw α i s) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left g4 (by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add h4 (g3.trans e1)) hK0).trans (le_of_eq ?_)
    rw [hβ]; ring
  have h2 := gronwall_ae hi (.of_forall fun t => nA_nonneg _) (by positivity) hβ0 h1
  refine ⟨h2.mono fun t ht => ht.trans (by nlinarith [mul_nonneg hC₁0 hT.le]), fun t ht => ?_⟩
  refine (hDU t ht).trans ?_
  have h3 : ∫ s in Ioc 0 t, nA D (fun α i => Dw α i s) ≤ ∫ s in Ioo 0 T, C₁ :=
    (integral_mono_measure (par_ioc_le ht) (.of_forall fun s => nA_nonneg _) hi).trans
      (integral_mono_ae hi (integrable_const _) h2)
  have h4 : ∫ s in Ioo 0 T, C₁ = C₁ * T := by simp [hT.le, mul_comm]
  linarith

end DisplacementFirstPart

/-! ### The displacement: one elliptic step

The `H²(Ω)` size of the velocity is bounded by that of the displacement in the elastic stress. -/

section DisplacementStepPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- full `H²` size of a vector field -/
private noncomputable def nN (D : C2Domain d) (w : Fin d → E d → ℝ) (Dw : Fin d → Fin d → E d → ℝ)
    (D2w : Fin d → Fin d → Fin d → E d → ℝ) : ℝ :=
  ∑ α, n2 (om D) (w α) + nA D Dw + ∑ α, nA D (D2w α)

private lemma sum_n2_nonneg {m : ℕ} (w : Fin m → E d → ℝ) : 0 ≤ ∑ α, n2 (om D) (w α) :=
  Finset.sum_nonneg fun _ _ => n2_nonneg _

private lemma sum_nA_nonneg {m k : ℕ} (P : Fin m → Fin k → Fin d → E d → ℝ) : 0 ≤ ∑ α, nA D (P α) :=
  Finset.sum_nonneg fun _ _ => nA_nonneg _

private lemma nN_nonneg (w : Fin d → E d → ℝ) (Dw : Fin d → Fin d → E d → ℝ)
    (D2w : Fin d → Fin d → Fin d → E d → ℝ) : 0 ≤ nN D w Dw D2w :=
  add_nonneg (add_nonneg (sum_n2_nonneg _) (nA_nonneg _)) (sum_nA_nonneg _)

/-- slice data of the elasticity coefficients: bounded, with gradient in `L⁴` -/
private structure Coef (D : C2Domain d) (Mb K₄ : ℝ) (b : Fin d → Fin d → Fin d → Fin d → E d → ℝ)
    (Db : Fin d → Fin d → Fin d → Fin d → Fin d → E d → ℝ) : Prop where
  h1 : ∀ α i k l, H1 D (b α i k l) (Db α i k l)
  bdd : ∀ α i k l, ∀ᵐ x ∂om D, |b α i k l x| ≤ Mb
  sq : ∀ α i k l j, MemLp (fun x => Db α i k l j x ^ 2) 2 (om D) ∧
    n2 (om D) (fun x => Db α i k l j x ^ 2) ≤ K₄

/-- **One elliptic step**: the `H²` size of the velocity is controlled by that of the
displacement entering the elastic stress. -/
private lemma ell_step (hd : d = 2 ∨ d = 3) {a : Fin d → Fin d → Fin d → Fin d → ℝ} {c₀ Cp : ℝ}
    (hF : DirForm D d a D.carrier c₀ Cp) {Mb K₄ Bf : ℝ} (hMb : 0 ≤ Mb) (hK₄ : 0 ≤ K₄)
    (hBf : 0 ≤ Bf) : ∃ C, 0 ≤ C ∧ ∀ b Db (f : Fin d → E d → ℝ) U DU D2U W DW, Coef D Mb K₄ b Db →
      (∀ α, MemLp (f α) 2 (om D)) → ∑ α, n2 (om D) (f α) ≤ Bf →
      (∀ α, Approx D D.carrier (U α) (DU α)) → (∀ α i, H1 D (DU α i) (D2U α i)) →
      (∀ α, Approx D D.carrier (W α) (DW α)) →
      WeakEq D a D.carrier DW f (fun α i x => -∑ k, ∑ l, b α i k l x * DU k l x) →
      ∃ D2W : Fin d → Fin d → Fin d → E d → ℝ, (∀ α i, H1 D (DW α i) (D2W α i)) ∧
        nN D W DW D2W ≤ C * (1 + nN D U DU D2U) := by
  have hc := hF.form.pos
  have hCp := hF.Cp_nonneg
  obtain ⟨CL, hCL, hL4⟩ := dirichlet_L4 D hd
  obtain ⟨CH, hCH, hreg⟩ := H2reg hF.form
  set K : ℝ := d * d / c₀ * (1 + Cp) with hK
  have hK0 : 0 ≤ K := by positivity
  set g₁ : ℝ := d * d * Mb with hg₁
  set g₂ : ℝ := d * (d * d * (d * (d * √(K₄ * CL)) + Mb)) with hg₂
  have hg₁0 : 0 ≤ g₁ := by positivity
  have hg₂0 : 0 ≤ g₂ := by positivity
  set k₁ : ℝ := K * (Bf + g₁) with hk₁
  have hk₁0 : 0 ≤ k₁ := by positivity
  refine ⟨Cp * k₁ + k₁ + d * (d * d * (CH * (k₁ + Bf + g₁ + g₂))), by positivity,
    fun b Db f U DU D2U W DW hb hf hfB hU hDU hW heq => ?_⟩
  set N := nN D U DU D2U with hN
  have hN0 : 0 ≤ N := nN_nonneg _ _ _
  have hDUm (α i) : MemLp (DU α i) 2 (om D) := (hU α).h1.memD i
  have hDUN : nA D DU ≤ N := by
    have h1 := sum_n2_nonneg (D := D) U
    have h2 := sum_nA_nonneg (D := D) D2U
    rw [hN, nN]; linarith
  have hD2UN (α) : nA D (D2U α) ≤ N := by
    have h1 := sum_n2_nonneg (D := D) U
    have h2 := nA_nonneg (D := D) DU
    have h3 := Finset.single_le_sum (f := fun α => nA D (D2U α)) (fun _ _ => nA_nonneg _)
      (Finset.mem_univ α)
    rw [hN, nN]; linarith
  have hUN (α) : n2 (om D) (U α) + ∑ i, n2 (om D) (DU α i) + ∑ i, ∑ j, n2 (om D) (D2U α i j) ≤
      N := by
    have h1 := Finset.single_le_sum (f := fun α => n2 (om D) (U α)) (fun _ _ => n2_nonneg _)
      (Finset.mem_univ α)
    have h2 := Finset.single_le_sum (f := fun α => ∑ i, n2 (om D) (DU α i))
      (fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _) (Finset.mem_univ α)
    have h3 := Finset.single_le_sum (f := fun α => nA D (D2U α)) (fun _ _ => nA_nonneg _)
      (Finset.mem_univ α)
    exact add_le_add (add_le_add h1 h2) h3
  -- `L⁴` bound of `DU`
  have hL (α i) : MemLp (fun x => DU α i x ^ 2) 2 (om D) ∧
      n2 (om D) (fun x => DU α i x ^ 2) ≤ CL * N ^ 2 := by
    obtain ⟨h1, h2⟩ := hL4 _ _ _ (hU α) (hDU α) i
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (hUN α) 2) hCL)⟩
    exact add_nonneg (add_nonneg (n2_nonneg _) (Finset.sum_nonneg fun _ _ => n2_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _)
  have hprod (α i k l j) : MemLp (fun x => Db α i k l j x * DU k l x) 2 (om D) ∧
      n2 (om D) (fun x => Db α i k l j x * DU k l x) ≤ √(K₄ * CL) * N := by
    obtain ⟨h1, h2⟩ := mul_L4 ((hb.h1 α i k l).memD j) (hDUm k l) (hb.sq α i k l j).1 (hL k l).1
    refine ⟨h1, abs_le_of_sq_le_sq' ?_ (by positivity) |>.2⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine h2.trans ((mul_le_mul (hb.sq α i k l j).2 (hL k l).2 (n2_nonneg _) hK₄).trans
      (le_of_eq (by ring)))
  -- the stress
  let G (α i : Fin d) (x : E d) : ℝ := -∑ k, ∑ l, b α i k l x * DU k l x
  let DG (α i j : Fin d) (x : E d) : ℝ :=
    -∑ k, ∑ l, (Db α i k l j x * DU k l x + b α i k l x * D2U k l j x)
  have hG (α i) : H1 D (G α i) (DG α i) :=
    (H1.sum _ fun k _ => H1.sum _ fun l _ =>
      (hb.h1 α i k l).mul_bdd (hDU k l) (hb.bdd α i k l) fun j => (hprod α i k l j).1).neg
  obtain ⟨-, hGn⟩ := stress_bound hMb (fun α i k l => (hb.h1 α i k l).mem.aestronglyMeasurable)
    hb.bdd hDUm
  have hGA : nA D G ≤ g₁ * N := by
    refine (nA_le hGn).trans ?_
    rw [hg₁, mul_assoc ((d : ℝ) * d)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDUN hMb) (by positivity)
  have hbD (α i k l j) : MemLp (fun x => b α i k l x * D2U k l j x) 2 (om D) :=
    memLp_mul_bdd (hb.h1 α i k l).mem.aestronglyMeasurable (hb.bdd α i k l) ((hDU k l).memD j)
  have hDGn (α i j) : n2 (om D) (DG α i j) ≤ (d * (d * √(K₄ * CL)) + Mb) * N := by
    have e : n2 (om D) (DG α i j) = n2 (om D) fun x => (∑ k, ∑ l, Db α i k l j x * DU k l x) +
        ∑ k, ∑ l, b α i k l x * D2U k l j x := by
      rw [← n2_neg]
      congr 1; ext x
      simp only [DG, neg_neg, Finset.sum_add_distrib]
    rw [e]
    refine (n2_add_le
      (memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ => (hprod α i k l j).1)
      (memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ => hbD α i k l j)).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · refine (n2_sum_le _ fun k _ => memLp_finsetSum _ fun l _ => (hprod α i k l j).1).trans
        ((Finset.sum_le_sum fun k _ => (n2_sum_le _ fun l _ => (hprod α i k l j).1).trans
          (Finset.sum_le_sum fun l _ => (hprod α i k l j).2)).trans (le_of_eq ?_))
      simp; ring
    · refine (n2_sum_le _ fun k _ => memLp_finsetSum _ fun l _ => hbD α i k l j).trans
        ((Finset.sum_le_sum fun k _ => (n2_sum_le _ fun l _ => hbD α i k l j).trans
          (Finset.sum_le_sum fun l _ =>
            n2_mul_le hMb (hb.bdd α i k l) ((hDU k l).memD j))).trans ?_)
      simp only [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hMb
      refine le_trans ?_ (show ∑ α, nA D (D2U α) ≤ N from ?_)
      · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        exact Finset.single_le_sum (f := fun j => n2 (om D) (D2U k l j)) (fun _ _ => n2_nonneg _)
          (Finset.mem_univ j)
      · have h1 := sum_n2_nonneg (D := D) U
        have h2 := nA_nonneg (D := D) DU
        rw [hN, nN]; linarith
  have hDGA : ∑ α, nA D (DG α) ≤ g₂ * N := by
    refine (Finset.sum_le_sum fun α _ => nA_le fun i j => hDGn α i j).trans (le_of_eq ?_)
    rw [hg₂]; simp; ring
  -- first order bound of `W`
  have hDW : nA D DW ≤ k₁ * (1 + N) := by
    refine (hF.bound hW hf (fun α i => (hG α i).mem) heq).trans ?_
    rw [hk₁, mul_assoc K]
    change K * _ ≤ _
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have : 0 ≤ Bf * N := by positivity
    linarith
  obtain ⟨D2W, h1, h2⟩ := hreg W DW f G DG hW hf hG heq
  have hnD : nD D DW f G DG ≤ (k₁ + Bf + g₁ + g₂) * (1 + N) := by
    have : 0 ≤ Bf * N := by positivity
    rw [nD]; linarith
  refine ⟨D2W, h1, ?_⟩
  have hWs : ∑ α, n2 (om D) (W α) ≤ Cp * nA D DW := by
    rw [nA, Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => hF.poinc _ _ (hW α)
  have hD2 : ∑ α, nA D (D2W α) ≤ d * (d * d * (CH * ((k₁ + Bf + g₁ + g₂) * (1 + N)))) := by
    refine (Finset.sum_le_sum fun α _ => nA_le fun i j =>
      (h2 α i j).trans (mul_le_mul_of_nonneg_left hnD hCH)).trans (le_of_eq ?_)
    simp
  have hWs' := hWs.trans (mul_le_mul_of_nonneg_left hDW hCp)
  rw [nN]
  refine (add_le_add (add_le_add hWs' hDW) hD2).trans (le_of_eq ?_)
  ring

end DisplacementStepPart

/-! ### The displacement: second derivatives

Picard iteration for the velocity, with bounds in `H²(Ω)` that do not depend on the step. -/

section DisplacementSecondPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

private lemma weak_unique {i : Fin d} {u g g' : E d → ℝ} (hg : MemLp g 2 (om D))
    (hg' : MemLp g' 2 (om D))
    (h : IsWeakPartialDerivOn D.carrier i u g) (h' : IsWeakPartialDerivOn D.carrier i u g') :
    g =ᵐ[om D] g' := by
  refine ae_eq_of_test hg hg' fun ψ hψ => ?_
  have h1 := h ψ hψ
  have h2 := h' ψ hψ
  linarith

/-- linearity of the weak equation -/
private lemma WeakEq.sub {m : ℕ} {a : Fin m → Fin d → Fin m → Fin d → ℝ} {W : Set (E d)}
    {P P' G G' : Fin m → Fin d → E d → ℝ} {f f' : Fin m → E d → ℝ} (h : WeakEq D a W P f G)
    (h' : WeakEq D a W P' f' G') (hP : ∀ α i, MemLp (P α i) 2 (om D))
    (hP' : ∀ α i, MemLp (P' α i) 2 (om D)) (hf : ∀ α, MemLp (f α) 2 (om D))
    (hf' : ∀ α, MemLp (f' α) 2 (om D)) (hG : ∀ α i, MemLp (G α i) 2 (om D))
    (hG' : ∀ α i, MemLp (G' α i) 2 (om D)) :
    WeakEq D a W (fun α i x => P α i x - P' α i x) (fun α x => f α x - f' α x)
      fun α i x => G α i x - G' α i x := by
  intro η hη
  have hp (α i) : MemLp (partialDeriv i (η α)) 2 (om D) := (hη α).memLp_pd i _
  have hm (α) : MemLp (η α) 2 (om D) := (hη α).memLp _
  have s2 {Q Q' : Fin m → Fin d → E d → ℝ} (hQ : ∀ α i, MemLp (Q α i) 2 (om D))
      (hQ' : ∀ α i, MemLp (Q' α i) 2 (om D)) :
      ∫ x in D.carrier, ∑ α, ∑ i, (Q α i x - Q' α i x) * partialDeriv i (η α) x =
        (∫ x in D.carrier, ∑ α, ∑ i, Q α i x * partialDeriv i (η α) x) -
          ∫ x in D.carrier, ∑ α, ∑ i, Q' α i x * partialDeriv i (η α) x := by
    rw [← integral_sub (pair_integrable hQ hp) (pair_integrable hQ' hp)]
    simp only [sub_mul, Finset.sum_sub_distrib]
  have s1 : ∫ x in D.carrier, ∑ α, (f α x - f' α x) * η α x =
      (∫ x in D.carrier, ∑ α, f α x * η α x) - ∫ x in D.carrier, ∑ α, f' α x * η α x := by
    rw [← integral_sub (integrable_finsetSum _ fun α _ => imul (hf α) (hm α))
      (integrable_finsetSum _ fun α _ => imul (hf' α) (hm α))]
    simp only [sub_mul, Finset.sum_sub_distrib]
  have e : ∀ α i x, fl a (fun α i x => P α i x - P' α i x) α i x =
      fl a P α i x - fl a P' α i x := fun α i x => by
    simp only [fl, mul_sub, Finset.sum_sub_distrib]
  simp only [e]
  rw [s2 (fun α i => fl_memLp a hP α i) (fun α i => fl_memLp a hP' α i), s1, s2 hG hG', h η hη,
    h' η hη]
  ring

private lemma nN_time_le {W : Fin d → ℝ → E d → ℝ} {DW : Fin d → Fin d → ℝ → E d → ℝ}
    {D2W : Fin d → Fin d → Fin d → ℝ → E d → ℝ}
    (h0 : ∀ α, MemLp (uncurry (W α)) 2 (Qm D T))
    (h1 : ∀ α i, MemLp (uncurry (DW α i)) 2 (Qm D T))
    (h2 : ∀ α i j, MemLp (uncurry (D2W α i j)) 2 (Qm D T)) {t : ℝ} (ht : t ≤ T) :
    nN D (fun α x => ∫ s in Ioc 0 t, W α s x) (fun α i x => ∫ s in Ioc 0 t, DW α i s x)
      (fun α i j x => ∫ s in Ioc 0 t, D2W α i j s x) ≤
      ∫ s in Ioc 0 t, nN D (fun α => W α s) (fun α i => DW α i s) fun α i j => D2W α i j s := by
  have i0 : Integrable (fun s => ∑ α, n2 (om D) (W α s)) (volume.restrict (Ioc 0 t)) :=
    integrable_finsetSum _ fun α _ =>
      ((n2_slice_memLp (h0 α)).integrable (by norm_num)).mono_measure (par_ioc_le ht)
  have i1 : Integrable (fun s => nA D fun α i => DW α i s) (volume.restrict (Ioc 0 t)) :=
    ((nA_slice_memLp h1).integrable (by norm_num)).mono_measure (par_ioc_le ht)
  have i2' (α) : Integrable (fun s => nA D fun i j => D2W α i j s) (volume.restrict (Ioc 0 t)) :=
    ((nA_slice_memLp (h2 α)).integrable (by norm_num)).mono_measure (par_ioc_le ht)
  have i2 : Integrable (fun s => ∑ α, nA D fun i j => D2W α i j s) (volume.restrict (Ioc 0 t)) :=
    integrable_finsetSum _ fun α _ => i2' α
  have i01 : Integrable (fun s => ∑ α, n2 (om D) (W α s) + nA D fun α i => DW α i s)
      (volume.restrict (Ioc 0 t)) := i0.add i1
  simp only [nN]
  rw [integral_add i01 i2, integral_add i0 i1]
  refine add_le_add (add_le_add (sum_time_le h0 ht) (nA_time_le h1 ht)) ?_
  rw [integral_finsetSum _ fun α _ => i2' α]
  exact Finset.sum_le_sum fun α _ => nA_time_le (h2 α) ht

private lemma nN_slice_integrable {W : Fin d → ℝ → E d → ℝ} {DW : Fin d → Fin d → ℝ → E d → ℝ}
    {D2W : Fin d → Fin d → Fin d → ℝ → E d → ℝ}
    (h0 : ∀ α, MemLp (uncurry (W α)) 2 (Qm D T))
    (h1 : ∀ α i, MemLp (uncurry (DW α i)) 2 (Qm D T))
    (h2 : ∀ α i j, MemLp (uncurry (D2W α i j)) 2 (Qm D T)) :
    Integrable (fun s => nN D (fun α => W α s) (fun α i => DW α i s) fun α i j => D2W α i j s)
      (tm T) :=
  (((integrable_finsetSum _ fun α _ => (n2_slice_memLp (h0 α)).integrable (by norm_num)).add
    ((nA_slice_memLp h1).integrable (by norm_num))).add (integrable_finsetSum _ fun α _ =>
      (nA_slice_memLp (h2 α)).integrable (by norm_num)))

private lemma nN_add_le {w w' : Fin d → E d → ℝ} {Dw Dw' : Fin d → Fin d → E d → ℝ}
    {D2w D2w' : Fin d → Fin d → Fin d → E d → ℝ} (h0 : ∀ α, MemLp (w α) 2 (om D))
    (h0' : ∀ α, MemLp (w' α) 2 (om D)) (h1 : ∀ α i, MemLp (Dw α i) 2 (om D))
    (h1' : ∀ α i, MemLp (Dw' α i) 2 (om D)) (h2 : ∀ α i j, MemLp (D2w α i j) 2 (om D))
    (h2' : ∀ α i j, MemLp (D2w' α i j) 2 (om D)) :
    nN D (fun α x => w α x + w' α x) (fun α i x => Dw α i x + Dw' α i x)
      (fun α i j x => D2w α i j x + D2w' α i j x) ≤ nN D w Dw D2w + nN D w' Dw' D2w' := by
  have e0 : ∑ α, n2 (om D) (fun x => w α x + w' α x) ≤
      ∑ α, n2 (om D) (w α) + ∑ α, n2 (om D) (w' α) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α _ => n2_add_le (h0 α) (h0' α)
  have e2 : ∑ α, nA D (fun i j x => D2w α i j x + D2w' α i j x) ≤
      ∑ α, nA D (D2w α) + ∑ α, nA D (D2w' α) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α _ => nA_add_le (h2 α) (h2' α)
  have e1 := nA_add_le h1 h1'
  rw [nN, nN, nN]; linarith

private lemma exp_time_integral {c l : ℝ} (hc : 0 ≤ c) (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioc 0 t, c * Real.exp (l * s) ≤ c / l * Real.exp (l * t) := by
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul]
  have h1 : ∫ s in (0 : ℝ)..t, Real.exp (l * s) = l⁻¹ * (Real.exp (l * t) - 1) := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hl.ne', integral_exp]
    simp
  rw [h1, div_mul_eq_mul_div, le_div_iff₀ hl]
  calc c * (l⁻¹ * (Real.exp (l * t) - 1)) * l = c * (Real.exp (l * t) - 1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc

/-- the property carried by the Picard iterates -/
private def PicProp (D : C2Domain d) (T M l Y : ℝ) (Dw : Fin d → Fin d → ℝ → E d → ℝ) : Prop :=
  ∃ (W : Fin d → ℝ → E d → ℝ) (DW : Fin d → Fin d → ℝ → E d → ℝ)
    (D2W : Fin d → Fin d → Fin d → ℝ → E d → ℝ),
    (∀ α, MemLp (uncurry (W α)) 2 (Qm D T)) ∧
    (∀ α i, D.IsSliceDeriv T i (W α) (DW α i)) ∧
    (∀ α i j, D.IsSliceDeriv T j (DW α i) (D2W α i j)) ∧
    (∀ᵐ t ∂tm T, ∀ α, Approx D D.carrier (W α t) fun i => DW α i t) ∧
    (∀ᵐ t ∂tm T, nN D (fun α => W α t) (fun α i => DW α i t) (fun α i j => D2W α i j t) ≤
      M * Real.exp (l * t)) ∧
    ∀ᵐ t ∂tm T, nA D (fun α i x => DW α i t x - Dw α i t x) ≤ Y * Real.exp (l * t)

/-- one Picard step -/
private lemma pic_step (hd : d = 2 ∨ d = 3) {a : Fin d → Fin d → Fin d → Fin d → ℝ} {c₀ Cp : ℝ}
    (hF : DirForm D d a D.carrier c₀ Cp) (hs : ∀ α i β j, a α i β j = a β j α i)
    {Mb K₄ Bf B₀ B₂ : ℝ} (hMb : 0 ≤ Mb) (hK₄ : 0 ≤ K₄) (hBf : 0 ≤ Bf) (hB₂ : 0 ≤ B₂) :
    ∃ M l, 0 ≤ M ∧ 0 < l ∧ ∀ b (Db : Fin d → Fin d → Fin d → Fin d → Fin d → ℝ → E d → ℝ)
      f u₀ Du₀ D2u₀ w Dw, Disp D T a Mb Bf B₀ b f u₀ Du₀ w Dw →
      (∀ᵐ t ∂tm T, Coef D Mb K₄ (fun α i k l => b α i k l t) fun α i k l j => Db α i k l j t) →
      (∀ α i, H1 D (Du₀ α i) (D2u₀ α i)) → nN D u₀ Du₀ D2u₀ ≤ B₂ →
      ∀ Y, 0 ≤ Y → PicProp D T M l Y Dw → PicProp D T M l (Y / 2) Dw := by
  have hc := hF.form.pos
  have hCp := hF.Cp_nonneg
  obtain ⟨C₂, hC₂, hell⟩ := ell_step hd hF hMb hK₄ hBf
  set K : ℝ := d * d / c₀ * (1 + Cp) * (d * d * Mb) with hK
  have hK0 : 0 ≤ K := by positivity
  set κ : ℝ := C₂ + K + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set M : ℝ := 2 * κ * (1 + B₂) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, 2 * κ, hM0, by positivity, ?_⟩
  intro b Db f u₀ Du₀ D2u₀ w Dw h hCo hD2 hN₂ Y hY hP
  obtain ⟨W, DW, D2W, hW, hWD, hWD2, hWa, hWN, hWe⟩ := hP
  have hDWm (α i) := (sliceDeriv_iff.mp (hWD α i)).2.1
  have hD2Wm (α i j) := (sliceDeriv_iff.mp (hWD2 α i j)).2.1
  have hDu₀ (α i) : MemLp (Du₀ α i) 2 (om D) := (h.u0_ap α).h1.memD i
  have hu₀ (α) : MemLp (u₀ α) 2 (om D) := (h.u0_ap α).h1.mem
  let U (α : Fin d) (t : ℝ) (x : E d) := u₀ α x + ∫ s in Ioc 0 t, W α s x
  let DU (α i : Fin d) (t : ℝ) (x : E d) := Du₀ α i x + ∫ s in Ioc 0 t, DW α i s x
  let D2U (α i j : Fin d) (t : ℝ) (x : E d) := D2u₀ α i j x + ∫ s in Ioc 0 t, D2W α i j s x
  -- the new displacement
  have hUa (t : ℝ) (ht : t ≤ T) (α) : Approx D D.carrier (U α t) fun i => DU α i t := by
    refine (h.u0_ap α).add (Kc_time_integral (F := fun q : Fin d × Option (Fin d) =>
      q.2.elim (W q.1) (DW q.1)) ?_ hWa ht α)
    rintro ⟨β, _ | i⟩
    · exact hW β
    · exact hDWm β i
  have hDUD (t : ℝ) (ht : t ≤ T) (α i) : H1 D (DU α i t) fun j => D2U α i j t :=
    (hD2 α i).add (H1_time_integral (hDWm α i) (hWD2 α i) ht)
  have hUN (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ T) : nN D (fun α => U α t) (fun α i => DU α i t)
      (fun α i j => D2U α i j t) ≤ B₂ + M / (2 * κ) * Real.exp (2 * κ * t) := by
    refine (nN_add_le hu₀ (fun α => (n2_integral_le (hW α) le_rfl ht).1) hDu₀
      (fun α i => (n2_integral_le (hDWm α i) le_rfl ht).1) (fun α i j => (hD2 α i).memD j)
      fun α i j => (n2_integral_le (hD2Wm α i j) le_rfl ht).1).trans (add_le_add hN₂ ?_)
    refine (nN_time_le hW hDWm hD2Wm ht).trans (le_trans ?_ (exp_time_integral hM0
      (by positivity) ht0))
    refine integral_mono_ae ((nN_slice_integrable hW hDWm hD2Wm).mono_measure (par_ioc_le ht)) ?_
      (ae_Ioc hWN ht)
    exact (Continuous.integrableOn_Ioc (by fun_prop))
  -- the new stress, jointly
  have hDUm (α i) : MemLp (uncurry (DU α i)) 2 (Qm D T) :=
    (memLp_snd (hDu₀ α i)).add (memLp_time_integral (hDWm α i))
  have hGm (α i) : MemLp (uncurry fun t x => -∑ k, ∑ l, b α i k l t x * DU k l t x) 2
      (Qm D T) :=
    (memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ =>
      memLp_mul_bdd (h.b_meas α i k l) (h.b_bdd α i k l) (hDUm k l)).neg
  obtain ⟨V, DV, hV, hVD, hVa, hVe⟩ := hF.exists_sol_time hs h.f_mem hGm
  have hfs : ∀ᵐ t ∂tm T, ∀ α, MemLp (f α t) 2 (om D) :=
    ae_all_iff.mpr fun α => slice_memLp (h.f_mem α)
  have hDVm (α i) := (sliceDeriv_iff.mp (hVD α i)).2.1
  have hexp (t : ℝ) (ht : 0 ≤ t) : (1 : ℝ) ≤ Real.exp (2 * κ * t) :=
    Real.one_le_exp (by positivity)
  -- slice-wise `H²` bound
  have hstep : ∀ᵐ t ∂tm T, ∃ D2V : Fin d → Fin d → Fin d → E d → ℝ,
      (∀ α i, H1 D (DV α i t) (D2V α i)) ∧
        nN D (fun α => V α t) (fun α i => DV α i t) D2V ≤ M * Real.exp (2 * κ * t) := by
    filter_upwards [hCo, hfs, h.f_bd, hVa, hVe, ae_restrict_mem measurableSet_Ioo]
      with t h1 h2 h3 h4 h5 ht
    obtain ⟨D2V, h6, h7⟩ := hell _ _ _ _ _ _ _ _ h1 h2 h3 (hUa t ht.2.le) (hDUD t ht.2.le) h4 h5
    refine ⟨D2V, h6, h7.trans ?_⟩
    have h8 := hUN t ht.1.le ht.2.le
    have h9 : C₂ * (1 + nN D (fun α => U α t) (fun α i => DU α i t) fun α i j => D2U α i j t) ≤
        κ * (1 + (B₂ + M / (2 * κ) * Real.exp (2 * κ * t))) :=
      mul_le_mul (by linarith) (by linarith) (add_nonneg zero_le_one (nN_nonneg _ _ _)) hκ0.le
    refine h9.trans ?_
    have e : κ * (1 + (B₂ + M / (2 * κ) * Real.exp (2 * κ * t))) =
        M / 2 + M / 2 * Real.exp (2 * κ * t) := by
      have e0 : M / (2 * κ) = 1 + B₂ := by rw [hM]; field_simp
      rw [e0, hM]; ring
    rw [e]
    nlinarith [hexp t ht.1.le]
  have hexpm : MemLp (fun t => M * Real.exp (2 * κ * t)) 2 (tm T) := by
    have hct : Continuous fun t => M * Real.exp (2 * κ * t) := by fun_prop
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      hct.continuousOn
    exact MemLp.of_bound hct.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Ioo_subset_Icc_self ht))
  have hjd (α i j) := joint_deriv (f := DV α i) (hDVm α i) j hexpm (hstep.mono fun t ht => by
    obtain ⟨D2V, h1, h2⟩ := ht
    refine ⟨D2V α i j, (h1 α i).memD j, le_trans ?_ h2, (h1 α i).weak j⟩
    have h3 := n2_le_nA (D := D) (D2V α) i j
    have h4 := Finset.single_le_sum (f := fun α => nA D (D2V α)) (fun _ _ => nA_nonneg _)
      (Finset.mem_univ α)
    have h5 := sum_n2_nonneg (D := D) fun α => V α t
    have h6 := nA_nonneg (D := D) fun α i => DV α i t
    rw [nN]; linarith)
  choose D2V hD2V hD2Vn using hjd
  refine ⟨V, DV, D2V, hV, hVD, hD2V, hVa, ?_, ?_⟩
  · have hw : ∀ᵐ t ∂tm T, ∀ α i j, IsWeakPartialDerivOn D.carrier j (DV α i t) (D2V α i j t) :=
      ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
        (sliceDeriv_iff.mp (hD2V α i j)).2.2
    have hm : ∀ᵐ t ∂tm T, ∀ α i j, MemLp (D2V α i j t) 2 (om D) :=
      ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
        (hD2Vn α i j).mono fun t ht => ht.1
    filter_upwards [hstep, hw, hm] with t h1 h2 h3
    obtain ⟨S, h4, h5⟩ := h1
    refine le_trans (le_of_eq ?_) h5
    have e (α i j) : n2 (om D) (D2V α i j t) = n2 (om D) (S α i j) :=
      n2_congr (weak_unique (h3 α i j) ((h4 α i).memD j) (h2 α i j) ((h4 α i).weak j))
    simp only [nN, nA, e]
  · -- the error
    have hbm : ∀ᵐ t ∂tm T, ∀ α i k l, AEStronglyMeasurable (b α i k l t) (om D) :=
      ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
        ae_all_iff.mpr fun l => slice_aesm (h.b_meas α i k l)
    have hbb : ∀ᵐ t ∂tm T, ∀ α i k l, ∀ᵐ x ∂om D, |b α i k l t x| ≤ Mb :=
      ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
        ae_all_iff.mpr fun l => ae_slice (h.b_bdd α i k l)
    filter_upwards [hfs, hVa, hVe, h.w_ap, h.eq, hbm, hbb, ae_restrict_mem measurableSet_Ioo]
      with t h2 h4 h5 h6 h7 h8 h9 ht
    have hI (α i) : MemLp (fun x => ∫ s in Ioc 0 t, Dw α i s x) 2 (om D) :=
      (n2_integral_le (h.Dw_mem α i) le_rfl ht.2.le).1
    have hDu (α i) : MemLp (fun x => Du₀ α i x + ∫ s in Ioc 0 t, Dw α i s x) 2 (om D) :=
      (hDu₀ α i).add (hI α i)
    have hDUt (α i) : MemLp (DU α i t) 2 (om D) := (hUa t ht.2.le α).h1.memD i
    obtain ⟨s1, -⟩ := stress_bound hMb h8 h9 hDUt
    obtain ⟨s2, -⟩ := stress_bound hMb h8 h9 hDu
    have hdiffm (α i) : MemLp (fun x => DU α i t x -
        (Du₀ α i x + ∫ s in Ioc 0 t, Dw α i s x)) 2 (om D) := (hDUt α i).sub (hDu α i)
    obtain ⟨s3, s4⟩ := stress_bound hMb h8 h9 hdiffm
    have hq := h5.sub h7 (fun α i => (h4 α).h1.memD i) (fun α i => (h6 α).h1.memD i) h2 h2 s1 s2
    have hq' : WeakEq D a D.carrier (fun α i x => DV α i t x - Dw α i t x) (fun _ _ => 0)
        fun α i x => -∑ k, ∑ l, b α i k l t x *
          (DU k l t x - (Du₀ k l x + ∫ s in Ioc 0 t, Dw k l s x)) := by
      have e1 : (fun (_ : Fin d) (_ : E d) => (0 : ℝ)) = fun α x => f α t x - f α t x := by
        ext α x; ring
      have e2 : (fun (α i : Fin d) (x : E d) => -∑ k, ∑ l, b α i k l t x *
          (DU k l t x - (Du₀ k l x + ∫ s in Ioc 0 t, Dw k l s x))) = fun α i x =>
          -∑ k, ∑ l, b α i k l t x * DU k l t x -
            -∑ k, ∑ l, b α i k l t x * (Du₀ k l x + ∫ s in Ioc 0 t, Dw k l s x) := by
        ext α i x
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [e1, e2]
      exact hq
    have hb := hF.bound (fun α => (h4 α).sub (h6 α)) (fun _ => MemLp.zero') s3 hq'
    refine hb.trans ?_
    simp only [n2_zero, Finset.sum_const_zero, zero_add]
    have g1 := nA_le s4
    have g2 : nA D (fun α i x => DU α i t x - (Du₀ α i x + ∫ s in Ioc 0 t, Dw α i s x)) ≤
        Y / (2 * κ) * Real.exp (2 * κ * t) := by
      have hsubm (α i) : MemLp (uncurry fun s x => DW α i s x - Dw α i s x) 2 (Qm D T) :=
        (hDWm α i).sub (h.Dw_mem α i)
      have e : ∀ α i, (fun x => DU α i t x - (Du₀ α i x + ∫ s in Ioc 0 t, Dw α i s x)) =ᵐ[om D]
          fun x => ∫ s in Ioc 0 t, (DW α i s x - Dw α i s x) := by
        intro α i
        have hint {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) :
            ∀ᵐ x ∂om D, Integrable (fun s => G s x) (volume.restrict (Ioc 0 t)) :=
          ((hG.integrable (by norm_num)).prod_left_ae).mono fun x hx =>
            hx.mono_measure (par_ioc_le ht.2.le)
        filter_upwards [hint (hDWm α i), hint (h.Dw_mem α i)] with x h1 h2
        rw [integral_sub h1 h2]
        simp only [DU]; ring
      have e' : nA D (fun α i x => DU α i t x - (Du₀ α i x + ∫ s in Ioc 0 t, Dw α i s x)) =
          nA D fun α i x => ∫ s in Ioc 0 t, (DW α i s x - Dw α i s x) := by
        simp only [nA]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => n2_congr (e α i)
      rw [e']
      refine (nA_time_le hsubm ht.2.le).trans (le_trans ?_ (exp_time_integral hY
        (by positivity) ht.1.le))
      refine integral_mono_ae (((nA_slice_memLp hsubm).integrable (by norm_num)).mono_measure
        (par_ioc_le ht.2.le)) ?_ (ae_Ioc hWe ht.2.le)
      exact (Continuous.integrableOn_Ioc (by fun_prop))
    calc _ ≤ d * d / c₀ * (1 + Cp) * (d * d * (Mb * (Y / (2 * κ) * Real.exp (2 * κ * t)))) := by
          refine mul_le_mul_of_nonneg_left (g1.trans ?_) (by positivity)
          gcongr
      _ = K / κ * (Y / 2 * Real.exp (2 * κ * t)) := by rw [hK]; field_simp
      _ ≤ 1 * (Y / 2 * Real.exp (2 * κ * t)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one hκ0]; linarith
      _ = _ := one_mul _

/-- **`H²` bound for the velocity.** -/
private lemma disp_H2 (hd : d = 2 ∨ d = 3) {a : Fin d → Fin d → Fin d → Fin d → ℝ} {c₀ Cp : ℝ}
    (hF : DirForm D d a D.carrier c₀ Cp) (hs : ∀ α i β j, a α i β j = a β j α i) (hT : 0 < T)
    {Mb K₄ Bf B₀ B₂ : ℝ} (hMb : 0 ≤ Mb) (hK₄ : 0 ≤ K₄) (hBf : 0 ≤ Bf) (hB₀ : 0 ≤ B₀)
    (hB₂ : 0 ≤ B₂) :
    ∃ C, 0 ≤ C ∧ ∀ b (Db : Fin d → Fin d → Fin d → Fin d → Fin d → ℝ → E d → ℝ)
      f u₀ Du₀ D2u₀ w Dw, Disp D T a Mb Bf B₀ b f u₀ Du₀ w Dw →
      (∀ᵐ t ∂tm T, Coef D Mb K₄ (fun α i k l => b α i k l t) fun α i k l j => Db α i k l j t) →
      (∀ α i, H1 D (Du₀ α i) (D2u₀ α i)) → nN D u₀ Du₀ D2u₀ ≤ B₂ →
      ∀ᵐ t ∂tm T, ∀ α i, ∃ D2 : Fin d → E d → ℝ, H1 D (Dw α i t) D2 ∧
        ∀ j, n2 (om D) (D2 j) ≤ C := by
  obtain ⟨M, l, hM, hl, hstep⟩ := pic_step (T := T) (B₀ := B₀) hd hF hs hMb hK₄ hBf hB₂
  obtain ⟨Y, hY, hfirst⟩ := disp_first hF hT hMb hBf hB₀
  refine ⟨M * Real.exp (l * T), by positivity, ?_⟩
  intro b Db f u₀ Du₀ D2u₀ w Dw h hCo hD2 hN₂
  have hall (n : ℕ) : PicProp D T M l (Y / 2 ^ n) Dw := by
    induction n with
    | zero =>
      have hz : MemLp (uncurry fun (_ : ℝ) (_ : E d) => (0 : ℝ)) 2 (Qm D T) :=
        MemLp.zero'
      have hsd (i : Fin d) : D.IsSliceDeriv T i (fun _ _ => 0) fun _ _ => 0 :=
        sliceDeriv_iff.mpr ⟨hz, hz, .of_forall fun _ => H1.zero.weak i⟩
      refine ⟨fun _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ _ => 0, fun _ => hz, fun _ i => hsd i,
        fun _ _ j => hsd j, .of_forall fun t α => ?_, .of_forall fun t => ?_, ?_⟩
      · refine ⟨fun _ _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩,
          L2Lim.const MemLp.zero', fun i => ?_⟩
        exact (L2Lim.const (MemLp.zero' (p := 2) (μ := om D) (ε := ℝ))).congr
          (fun _ => .of_forall fun x => by simp [partialDeriv]) .rfl
      · simp only [nN, nA, n2_zero, Finset.sum_const_zero, add_zero]; positivity
      · filter_upwards [(hfirst b f u₀ Du₀ w Dw h).1, ae_restrict_mem measurableSet_Ioo]
          with t h1 ht
        simp only [zero_sub, pow_zero, div_one, nA, n2_neg]
        refine h1.trans (le_mul_of_one_le_right hY (Real.one_le_exp ?_))
        exact mul_nonneg hl.le ht.1.le
    | succ n ih =>
      have := hstep b Db f u₀ Du₀ D2u₀ w Dw h hCo hD2 hN₂ _ (by positivity) ih
      rwa [div_div, ← pow_succ] at this
  choose W DW D2W hW hWD hWD2 hWa hWN hWe using hall
  have hDs : ∀ᵐ t ∂tm T, ∀ n α i, H1 D (DW n α i t) fun j => D2W n α i j t :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun α => ae_all_iff.mpr fun i =>
      slice_H1 (hWD2 n α i) (sliceDeriv_iff.mp (hWD n α i)).2.1
  have hDwm : ∀ᵐ t ∂tm T, ∀ α i, MemLp (Dw α i t) 2 (om D) :=
    ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => slice_memLp (h.Dw_mem α i)
  filter_upwards [hDs, hDwm, ae_all_iff.mpr hWN, ae_all_iff.mpr hWe,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4 ht α i
  refine H1_of_bdd_lim (f := fun n => DW n α i t) (Df := fun n j => D2W n α i j t) (by positivity)
    (fun n => h1 n α i) (fun n j => ?_) ⟨fun n => (h1 n α i).mem, h2 α i, ?_⟩
  · have e1 := n2_le_nA (D := D) (fun i j => D2W n α i j t) i j
    have e2 := Finset.single_le_sum (f := fun α => nA D fun i j => D2W n α i j t)
      (fun _ _ => nA_nonneg _) (Finset.mem_univ α)
    have e3 := sum_n2_nonneg (D := D) fun α => W n α t
    have e4 := nA_nonneg (D := D) fun α i => DW n α i t
    have e5 := h3 n
    rw [nN] at e5
    have e6 : M * Real.exp (l * t) ≤ M * Real.exp (l * T) := by
      have := ht.2.le
      gcongr
    linarith
  · have hz : Tendsto (fun n : ℕ => Y / 2 ^ n * Real.exp (l * t)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := Y)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
      simpa using this.mul_const (Real.exp (l * t))
    exact squeeze_zero (fun _ => n2_nonneg _) (fun n =>
      (n2_le_nA (D := D) (fun α i x => DW n α i t x - Dw α i t x) α i).trans (h4 n)) hz

end DisplacementSecondPart

/-! ### The lactate equation

A field with normal component one on the boundary, the formula for the trace of an `H¹(Ω)`
function, smooth functions on the cylinder, and the reduced form of the lactate equation. -/

section LactateEquationPart

open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-! #### Real functions -/

/-- The derivative of `s ↦ (max s 0)²`. -/
private lemma sg_hasDeriv (s : ℝ) : HasDerivAt (fun s : ℝ => max s 0 ^ 2) (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · have : (fun s : ℝ => max s 0 ^ 2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with r hr
      simp [max_eq_right (le_of_lt hr)]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq this
  · have h1 : (fun s : ℝ => max s 0 ^ 2) =O[𝓝 0] fun s => ‖s - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun s => ?_)
      rw [one_mul, norm_pow, norm_pow, norm_norm, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    simpa using (h1.hasFDerivAt (by norm_num)).hasDerivAt
  · have : (fun s : ℝ => max s 0 ^ 2) =ᶠ[𝓝 s] fun s => s ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with r hr
      rw [max_eq_left (le_of_lt hr)]
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_pow 2 s).congr_of_eventuallyEq this

/-- The function `s ↦ (max s 0)²` is `C¹`. -/
private lemma sg_C1 : ContDiff ℝ 1 fun s : ℝ => max s 0 ^ 2 := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (sg_hasDeriv s).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ => max s 0 ^ 2) = fun s => 2 * max s 0 from
    funext fun s => (sg_hasDeriv s).deriv]
  fun_prop

/-! #### Nonnegative `H¹(Ω)` functions -/

/-- `H¹(Ω)`-limits of nonnegative `C¹_c` functions. -/
private def SgNN (D : C2Domain d) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : Prop :=
  ∃ η : ℕ → E d → ℝ, (∀ k, C1c univ (η k) ∧ ∀ x, 0 ≤ η k x) ∧ L2Lim (om D) η u ∧
    ∀ i, L2Lim (om D) (fun k => partialDeriv i (η k)) (Du i)

/-! #### The boundary field -/

/-- A `C¹` field which on the boundary has normal component one. -/
private lemma sg_field (D : C2Domain d) : ∃ N : Fin d → E d → ℝ, (∀ i, ContDiff ℝ 1 (N i)) ∧
    (∀ x ∈ D.carrier, 0 ≤ dotρ D N x) ∧ (∀ x ∈ frontier D.carrier, 0 < dotρ D N x) ∧
    ∀ x ∈ frontier D.carrier, ∑ i, N i x * D.normal x i = 1 := by
  have hpk (k : Fin d) : ContDiff ℝ 1 (partialDeriv k D.ρ) :=
    (D.contDiff_ρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let q : E d → ℝ := fun x => ∑ k, partialDeriv k D.ρ x ^ 2
  have hq : ContDiff ℝ 1 q := ContDiff.sum fun k _ => (hpk k).pow 2
  have hgi (x : E d) (k : Fin d) : gradient D.ρ x k = partialDeriv k D.ρ x := by
    have : inner ℝ (gradient D.ρ x) (EuclideanSpace.single k (1 : ℝ)) =
        fderiv ℝ D.ρ x (EuclideanSpace.single k 1) := InnerProductSpace.toDual_symm_apply
    rw [partialDeriv, ← this, EuclideanSpace.inner_single_right]; simp
  have hgn (x : E d) : ‖gradient D.ρ x‖ ^ 2 = q x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [hgi, q]
  have hq0 (x : E d) : 0 ≤ q x := by rw [← hgn]; positivity
  have hqf : ∀ x ∈ frontier D.carrier, 0 < q x := fun x hx => by
    rw [← hgn]
    have h1 : ‖gradient D.ρ x‖ = ‖fderiv ℝ D.ρ x‖ := by simp [gradient]
    have := norm_pos_iff.mpr (D.fderiv_ne_zero x (sm_rho_zero hx))
    rw [h1]; positivity
  obtain ⟨m, hm, hm'⟩ := (sm_K_compact D).exists_forall_le' hq.continuous.continuousOn (a := 0) hqf
  let p : E d → ℝ := fun x => q x + max (m - q x) 0 ^ 2 / m
  have hp : ContDiff ℝ 1 p := hq.add ((sg_C1.comp (contDiff_const.sub hq)).div_const m)
  have hp0 (x : E d) : 0 < p x := by
    rcases (hq0 x).eq_or_lt with h | h
    · have : p x = m := by
        simp only [p, ← h, sub_zero, max_eq_left hm.le]; field_simp; ring
      rw [this]; exact hm
    · have : 0 ≤ max (m - q x) 0 ^ 2 / m := by positivity
      simp only [p]; linarith
  have hpf : ∀ x ∈ frontier D.carrier, p x = q x := fun x hx => by
    simp [p, max_eq_right (sub_nonpos.mpr (hm' x hx))]
  have hdot (x : E d) : dotρ D (fun i x => partialDeriv i D.ρ x / √(p x)) x = q x / √(p x) := by
    simp only [dotρ, q]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨fun i x => partialDeriv i D.ρ x / √(p x), fun i => (hpk i).div
    (hp.sqrt fun x => (hp0 x).ne') fun x => (Real.sqrt_pos.mpr (hp0 x)).ne', fun x _ => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [hdot]; exact div_nonneg (hq0 x) (Real.sqrt_nonneg _)
  · rw [hdot]; exact div_pos (hqf x hx) (Real.sqrt_pos.mpr (hp0 x))
  · have h1 : √(p x) = ‖gradient D.ρ x‖ := by
      rw [hpf x hx, ← hgn, Real.sqrt_sq (norm_nonneg _)]
    have h2 : 0 < ‖gradient D.ρ x‖ ^ 2 := by rw [hgn]; exact hqf x hx
    have h3 : (‖gradient D.ρ x‖ ^ 2)⁻¹ * q x = 1 := by rw [← hgn]; exact inv_mul_cancel₀ h2.ne'
    rw [← h3]
    simp only [q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C2Domain.normal, PiLp.smul_apply, smul_eq_mul, hgi, h1]
    ring

/-! #### Slices and time integrals -/

/-- Slices of a square integrable function are square integrable. -/
private lemma sg_slice {ν : Measure (E d)} [IsFiniteMeasure ν] {F : ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 ((tm T).prod ν)) : ∀ᵐ t ∂tm T, MemLp (F t) 2 ν := by
  filter_upwards [hF.aestronglyMeasurable.prodMk_left, hF.integrable_sq.prod_right_ae] with t h1 h2
  exact (memLp_two_iff_integrable_sq h1).mpr h2

/-- A function of `x` alone, as a space-time function. -/
private lemma sg_snd {ν : Measure (E d)} [IsFiniteMeasure ν] {f : E d → ℝ} (hf : MemLp f 2 ν) :
    MemLp (fun y : ℝ × E d => f y.2) 2 ((tm T).prod ν) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.comp_snd).mpr
    (hf.integrable_sq.comp_snd (tm T))

/-- Lebesgue measure on a subinterval of `[0, T]`. -/
private lemma sg_Ioc_le {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) : volume.restrict (Ioc s t) ≤ tm T := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl

/-! #### Traces -/

/-- The components of the normal are measurable. -/
private lemma sg_normal_meas (D : C2Domain d) (i : Fin d) : Measurable fun x => D.normal x i := by
  have hc : Continuous (gradient D.ρ) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      ((rho_C1 D).continuous_fderiv one_ne_zero)
  have h1 : Measurable D.normal := hc.norm.measurable.inv.smul hc.measurable
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp h1

/-- The components of the normal are at most one in absolute value. -/
private lemma sg_normal_le (D : C2Domain d) (i : Fin d) (x : E d) : |D.normal x i| ≤ 1 := by
  refine (PiLp.norm_apply_le (D.normal x) i).trans ?_
  rw [C2Domain.normal, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- The Gauss–Green formula with `C¹_c` fields. -/
private lemma sg_trace_C1 [IsFiniteMeasure D.surface] {u ub : E d → ℝ} {Du : Fin d → E d → ℝ}
    (hu : MemLp u 2 (om D)) (hDu : ∀ i, MemLp (Du i) 2 (om D)) (hub : MemLp ub 2 D.surface)
    (h : ∀ Φ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn univ (Φ i)) →
      ∫ x in D.carrier, (u x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Du i x * Φ i x) =
        ∫ x, ub x * ∑ i, Φ i x * D.normal x i ∂D.surface)
    {Φ : Fin d → E d → ℝ} (hΦ : ∀ i, C1c univ (Φ i)) :
    ∫ x in D.carrier, (u x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Du i x * Φ i x) =
      ∫ x, ub x * ∑ i, Φ i x * D.normal x i ∂D.surface := by
  choose η hη hlim using fun i => (hΦ i).exists_smooth isOpen_univ
  have hη' (i k) := C1c.of_test (hη i k)
  have h0 (i) : L2Lim (om D) (η i) (Φ i) := L2Lim.of_unif (fun k => (hη' i k).memLp _)
    ((hΦ i).memLp _) fun ε hε => (hlim i ε hε).mono fun k hk x => (hk x).1
  have h1 (i) : L2Lim (om D) (fun k => partialDeriv i (η i k)) (partialDeriv i (Φ i)) :=
    L2Lim.of_unif (fun k => (hη' i k).memLp_pd i _)
      ((hΦ i).memLp_pd i _) fun ε hε => (hlim i ε hε).mono fun k hk x => (hk x).2 i
  have hm {ξ : E d → ℝ} (hξ : C1c univ ξ) (i : Fin d) :
      MemLp (fun x => ξ x * D.normal x i) 2 D.surface := by
    simpa only [mul_comm] using memLp_mul_bdd (sg_normal_meas D i).aestronglyMeasurable
      (.of_forall (sg_normal_le D i)) (hξ.memLp D.surface)
  have h2 (i) : L2Lim D.surface (fun k x => η i k x * D.normal x i)
      (fun x => Φ i x * D.normal x i) :=
    L2Lim.of_unif (fun k => hm (hη' i k) i) (hm (hΦ i) i) fun ε hε =>
      (hlim i ε hε).mono fun k hk x => by
        rw [← sub_mul, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (sg_normal_le D i x)).trans (hk x).1
  have hsplit {Ψ : Fin d → E d → ℝ} (hΨ : ∀ i, C1c univ (Ψ i)) :
      ∫ x in D.carrier, (u x * ∑ i, partialDeriv i (Ψ i) x + ∑ i, Du i x * Ψ i x) =
        (∫ x in D.carrier, u x * ∑ i, partialDeriv i (Ψ i) x) +
          ∑ i, ∫ x in D.carrier, Du i x * Ψ i x := by
    have hi (i) : Integrable (fun x => Du i x * Ψ i x) (om D) := imul (hDu i) ((hΨ i).memLp _)
    rw [integral_add (imul hu (memLp_finsetSum _ fun i _ => (hΨ i).memLp_pd i _))
      (integrable_finsetSum _ fun i _ => hi i), integral_finsetSum _ fun i _ => hi i]
  refine tendsto_nhds_unique ?_
    ((L2Lim.const hub).integral_mul (L2Lim.sum Finset.univ fun i _ => h2 i))
  rw [hsplit hΦ]
  refine (((L2Lim.const hu).integral_mul (L2Lim.sum Finset.univ fun i _ => h1 i)).add
    (tendsto_finsetSum Finset.univ fun i _ => (L2Lim.const (hDu i)).integral_mul (h0 i))).congr
    fun k => ?_
  rw [← h _ fun i => hη i k, hsplit fun i => hη' i k]

/-- The boundary integral of a trace against a test function, as an integral over the domain. -/
private lemma sg_trace [IsFiniteMeasure D.surface] {N : Fin d → E d → ℝ}
    (hN : ∀ i, ContDiff ℝ 1 (N i))
    (hN1 : ∀ x ∈ frontier D.carrier, ∑ i, N i x * D.normal x i = 1)
    {u ub : E d → ℝ} {Du : Fin d → E d → ℝ}
    (hu : MemLp u 2 (om D)) (hDu : ∀ i, MemLp (Du i) 2 (om D)) (hub : MemLp ub 2 D.surface)
    (h : ∀ Φ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn univ (Φ i)) →
      ∫ x in D.carrier, (u x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Du i x * Φ i x) =
        ∫ x, ub x * ∑ i, Φ i x * D.normal x i ∂D.surface)
    {η : E d → ℝ} (hη : C1c univ η) : ∫ x, ub x * η x ∂D.surface =
      ∫ x in D.carrier, (u x * divF N η x + (∑ i, Du i x * N i x) * η x) := by
  have h1 := sg_trace_C1 hu hDu hub h (Φ := fun i x => η x * N i x) fun i => hη.mul_right (hN i)
  have h2 : ∫ x, ub x * ∑ i, η x * N i x * D.normal x i ∂D.surface =
      ∫ x, ub x * η x ∂D.surface := by
    refine integral_congr_ae (Measure.ae_smul_measure ?_ _)
    filter_upwards [ae_restrict_mem (sm_K_compact D).measurableSet] with x hx
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hN1 x hx, mul_one]
  rw [← h2, ← h1]
  congr 1; ext x
  simp only [pd_mul hη.smooth (hN _)]
  rw [divF, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-! #### Products with continuous functions -/

/-- The divergence of a `C¹` field is continuous. -/
private lemma sg_divN_cont {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i)) :
    Continuous fun x => ∑ i, partialDeriv i (N i) x :=
  continuous_finsetSum _ fun i _ => pd_cont (hN i) i

/-- Product of an `L²` function with a continuous function of `x`. -/
private lemma sg_mul_cont {ν : Measure ℝ} [IsFiniteMeasure ν] {a : ℝ → E d → ℝ} {f : E d → ℝ}
    (hf : Continuous f) (ha : MemLp (uncurry a) 2 (ν.prod (om D))) :
    MemLp (uncurry fun t x => a t x * f x) 2 (ν.prod (om D)) := by
  obtain ⟨C, _, hC⟩ := cont_bdd D hf
  have := memLp_mul_bdd (a := fun y : ℝ × E d => f y.2)
    (hf.comp continuous_snd).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_snd.ae hC) ha
  exact this.congr_norm (by
    refine ha.aestronglyMeasurable.mul (hf.comp continuous_snd).aestronglyMeasurable)
    (.of_forall fun y => by simp [uncurry, mul_comm])

/-! #### The equation in time -/

/-- The lactate equation in reduced form; `g` collects the zeroth-order terms. -/
private structure SgEq (D : C2Domain d) (T : ℝ) (σ₀ : E d → ℝ) (σΓ g σ : ℝ → E d → ℝ)
    (Dσ : Fin d → ℝ → E d → ℝ) (σb : ℝ → E d → ℝ) : Prop where
  mem : MemLp (uncurry σ) 2 (Qm D T)
  memD : ∀ i, MemLp (uncurry (Dσ i)) 2 (Qm D T)
  h1 : ∀ᵐ t ∂tm T, H1 D (σ t) fun i => Dσ i t
  slice : ∀ t ∈ Icc 0 T, MemLp (σ t) 2 (om D)
  init : MemLp σ₀ 2 (om D)
  bdd : ∃ M, ∀ᵐ y ∂Qm D T, 0 ≤ σ y.1 y.2 ∧ σ y.1 y.2 ≤ M
  memg : MemLp (uncurry g) 2 (Qm D T)
  memb : MemLp (uncurry σb) 2 ((tm T).prod D.surface)
  memΓ : MemLp (uncurry σΓ) 2 ((tm T).prod D.surface)
  trace : ∀ᵐ t ∂tm T, ∀ Φ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn univ (Φ i)) →
    ∫ x in D.carrier, (σ t x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Dσ i t x * Φ i x) =
      ∫ x, σb t x * ∑ i, Φ i x * D.normal x i ∂D.surface
  eq : ∀ t ∈ Icc 0 T, ∀ η : E d → ℝ, IsTestFunctionOn univ η →
    (∫ x in D.carrier, σ t x * η x) - (∫ x in D.carrier, σ₀ x * η x) +
      ∫ r in Ioc 0 t, ((∫ x in D.carrier, (∑ i, Dσ i r x * partialDeriv i η x + g r x * η x)) +
        ∫ x, (σb r x - σΓ r x) * η x ∂D.surface) = 0

/-! #### Smooth functions on the cylinder -/

/-- Time derivative of a space-time function. -/
private noncomputable def sgDt (ψ : ℝ × E d → ℝ) (y : ℝ × E d) : ℝ := fderiv ℝ ψ y (1, 0)

/-- Test functions on the open cylinder over the whole space. -/
private structure SgT (T : ℝ) (ψ : ℝ × E d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  supp : tsupport ψ ⊆ Ioo 0 T ×ˢ univ

section
variable {ψ : ℝ × E d → ℝ}

/-- Test functions are `C¹`. -/
private lemma SgT.c1 (h : SgT T ψ) : ContDiff ℝ 1 ψ := h.smooth.of_le (by simp)

/-- Directional derivatives of test functions are test functions. -/
private lemma SgT.deriv (h : SgT T ψ) (v : ℝ × E d) : SgT T fun y => fderiv ℝ ψ y v :=
  ⟨(h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    h.compact.fderiv_apply (𝕜 := ℝ) v, (tsupport_fderiv_apply_subset ℝ v).trans h.supp⟩

/-- Time derivatives of test functions are test functions. -/
private lemma SgT.dt (h : SgT T ψ) : SgT T (sgDt ψ) := h.deriv _

/-- Test functions vanish outside the time interval. -/
private lemma SgT.zero (h : SgT T ψ) {t : ℝ} (ht : t ∉ Ioo 0 T) (x : E d) : ψ (t, x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => ht (h.supp h').1

/-- Test functions are square integrable for finite measures. -/
private lemma SgT.memLp (h : SgT T ψ) (μ : Measure (ℝ × E d)) [IsFiniteMeasure μ] : MemLp ψ 2 μ :=
  h.smooth.continuous.memLp_of_hasCompactSupport h.compact

/-- The fundamental theorem of calculus in time. -/
private lemma SgT.ftc (h : SgT T ψ) {a b : ℝ} (hab : a ≤ b) (x : E d) :
    ∫ t in Ioc a b, sgDt ψ (t, x) = ψ (b, x) - ψ (a, x) := by
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ψ (t, x)) (fun t _ => ?_)
    ((h.dt.smooth.continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, x))).intervalIntegrable
      _ _)
  exact (h.c1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

variable {σ₀ : E d → ℝ} {σΓ g σ σb : ℝ → E d → ℝ} {Dσ : Fin d → ℝ → E d → ℝ}

end
/-! #### Weak solutions -/

/-- The zeroth-order terms of the lactate equation. -/
private noncomputable def sgG (P : Model d) (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d)
    (t : ℝ) (x : E d) : ℝ :=
  P.uptake (s.φ t x) (s.σ t x) (s.z t x) - χ.2 t x * P.S (s.φ t x) (s.z t x)

/-- The lactate of a weak solution solves the reduced equation. -/
private lemma sg_of_weak {P : Model d} (hP : P.Hypotheses) {R k S : ℝ}
    (hk : ∀ a b, 0 ≤ P.k₁ a b ∧ P.k₁ a b ≤ k) (hS : ∀ a b, 0 ≤ P.S a b ∧ P.S a b ≤ S)
    {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d} (hχ : P.ControlBound R χ)
    (hw : P.IsWeakSolution χ s) :
    SgEq P.dom P.T P.σ₀ P.σΓ (sgG P χ s) s.σ s.Dσ s.σb ∧
      (∀ᵐ y ∂Qm P.dom P.T, -(|R| * S) ≤ sgG P χ s y.1 y.2) ∧
      ∀ᵐ y ∂Qm P.dom P.T, |sgG P χ s y.1 y.2| ≤ k + |R| * S := by
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  have hσm := (sliceDeriv_iff.mp (hw.σ_grad ⟨0, hd⟩)).1
  have hφm := (sliceDeriv_iff.mp (hw.φ_grad ⟨0, hd⟩)).1
  have hzm := (sliceDeriv_iff.mp (hw.z_grad ⟨0, hd⟩)).1
  have hσb := hw.σ_bounds
  obtain ⟨-, hχm, hχb⟩ := hχ
  simp only [cyl_eq] at hσb hχm hχb
  obtain ⟨M, hM⟩ := hσb
  obtain ⟨c₁, c₂, hc₁, hk₂⟩ := hP.k₂_bounds
  have hS0 : 0 ≤ S := (hS 0 0).1.trans (hS 0 0).2
  have hb : ∀ᵐ y ∂Qm P.dom P.T, -(|R| * S) ≤ sgG P χ s y.1 y.2 ∧
      |sgG P χ s y.1 y.2| ≤ k + |R| * S := by
    filter_upwards [hM, hχb] with y h1 h2
    have h3 := P.uptake_mem_Icc (φ := s.φ y.1 y.2) (z := s.z y.1 y.2) (hk _ _).1 (hk _ _).2
      (hc₁.trans_le (hk₂ _ _).1) h1.1
    have h4 : |χ.2 y.1 y.2 * P.S (s.φ y.1 y.2) (s.z y.1 y.2)| ≤ |R| * S := by
      rw [abs_mul, abs_of_nonneg (hS _ _).1]
      exact mul_le_mul (h2.2.trans (le_abs_self R)) (hS _ _).2 (hS _ _).1 (abs_nonneg _)
    rw [abs_le] at h4
    refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩ <;> simp only [sgG] <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hφz : AEStronglyMeasurable (fun y : ℝ × E d => (s.φ y.1 y.2, s.z y.1 y.2))
      (Qm P.dom P.T) := hφm.aestronglyMeasurable.prodMk hzm.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (uncurry (sgG P χ s)) (Qm P.dom P.T) := by
    have m1 := (hP.k₁_contDiff.continuous.comp_aestronglyMeasurable hφz).aemeasurable
    have m2 := (hP.k₂_contDiff.continuous.comp_aestronglyMeasurable hφz).aemeasurable
    have m3 := hP.S_contDiff.continuous.comp_aestronglyMeasurable hφz
    have m4 := hσm.aestronglyMeasurable.aemeasurable
    exact ((m1.mul m4).div (m2.add m4)).aestronglyMeasurable.sub (hχm.mul m3)
  refine ⟨⟨hσm, fun i => (sliceDeriv_iff.mp (hw.σ_grad i)).2.1, slice_H1 hw.σ_grad hσm,
    hw.σ_slice, hP.σ₀_memLp, ⟨M, hM⟩, MemLp.of_bound hgm _ (hb.mono fun y hy => hy.2),
    hw.σb_memLp, hP.σΓ_memLp, hw.σb_trace, fun t ht η hη => ?_⟩, hb.mono fun y hy => hy.1,
    hb.mono fun y hy => hy.2⟩
  have e (r : ℝ) (x : E d) : ∑ i, s.Dσ i r x * partialDeriv i η x + sgG P χ s r x * η x =
      ∑ i, s.Dσ i r x * partialDeriv i η x + P.uptake (s.φ r x) (s.σ r x) (s.z r x) * η x -
        χ.2 r x * P.S (s.φ r x) (s.z r x) * η x := by
    rw [sgG]; ring
  simp only [e]
  exact hw.σ_eq t ht η hη

end LactateEquationPart

/-! ### Sources and slices of a solution

The slices of a weak solution are square integrable, the damage source is bounded, and a bounded
solution of the Neumann problem has gradients in `L⁴(Ω)`. -/

section SourcesPart

open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
variable {d : ℕ} {D : C2Domain d}

/-- slice-wise bounds for bounded solutions of the Neumann problem -/
private lemma neu_slice (D : C2Domain d) {M G : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G) : ∃ C, 0 ≤ C ∧
    ∀ (v : E d → ℝ) (Dv : Fin d → E d → ℝ) (D2v : Fin d → Fin d → E d → ℝ) (g : E d → ℝ),
      H1 D v Dv → (∀ i, H1 D (Dv i) (D2v i)) → MemLp g 2 (om D) → NEq D Dv g (fun _ _ => 0) →
      (∀ᵐ x ∂om D, |v x| ≤ M) → n2 (om D) g ≤ G →
      (∀ i, n2 (om D) (Dv i) ≤ C) ∧ (∀ i j, n2 (om D) (D2v i j) ≤ C) ∧
        ∀ i, MemLp (fun x => Dv i x ^ 2) 2 (om D) ∧ n2 (om D) (fun x => Dv i x ^ 2) ≤ C := by
  obtain ⟨C₂, hC₂, h2⟩ := neumannH2 D
  obtain ⟨C₄, hC₄, h4⟩ := neumann_L4 d
  set m := √((om D).real univ) with hm
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  set c₁ : ℝ := G + M * m with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set c₂ : ℝ := C₂ * (d * c₁ + G) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set c₃ : ℝ := C₄ * M * (d * (d * c₂)) with hc₃
  have hc₃0 : 0 ≤ c₃ := by positivity
  refine ⟨c₁ + c₂ + c₃, by positivity, fun v Dv D2v g hv hDv hg heq hvM hgG => ?_⟩
  have hvn : n2 (om D) v ≤ M * m := n2_le_of_abs_le hM hvM
  have b1 (i) : n2 (om D) (Dv i) ≤ c₁ := by
    have e := heq.test_H1 hv.memD hg hv
    have e1 : ∑ i, n2 (om D) (Dv i) ^ 2 = ∫ x, g x * v x ∂om D := by
      rw [← e]
      exact Finset.sum_congr rfl fun i _ => by rw [n2_sq (hv.memD i)]; simp only [pow_two]
    have e2 : n2 (om D) (Dv i) ^ 2 ≤ G * (M * m) := by
      refine (Finset.single_le_sum (f := fun i => n2 (om D) (Dv i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
      rw [e1]
      exact (le_abs_self _).trans ((abs_integral_mul_le hg hv.mem).trans
        (mul_le_mul hgG hvn (n2_nonneg _) hG))
    refine abs_le_of_sq_le_sq' (e2.trans ?_) hc₁0 |>.2
    rw [hc₁]
    nlinarith [mul_nonneg hM hm0, mul_nonneg hG (mul_nonneg hM hm0), sq_nonneg (M * m), sq_nonneg G]
  have b2 (i j) : n2 (om D) (D2v i j) ≤ c₂ := by
    obtain ⟨S, h5, h6⟩ := h2 v Dv g (fun _ _ => 0) (fun _ _ _ => 0) hv hg (fun _ => H1.zero) heq
    have e : n2 (om D) (D2v i j) = n2 (om D) (S i j) :=
      n2_congr (weak_unique ((hDv i).memD j) ((h5 i).memD j) ((hDv i).weak j) ((h5 i).weak j))
    rw [e]
    refine (h6 i j).trans (mul_le_mul_of_nonneg_left ?_ hC₂)
    simp only [n2_zero, Finset.sum_const_zero, add_zero]
    refine add_le_add ((Finset.sum_le_sum fun i _ => b1 i).trans ?_) hgG
    simp
  refine ⟨fun i => (b1 i).trans (by linarith), fun i j => (b2 i j).trans (by linarith),
    fun i => ?_⟩
  obtain ⟨h7, h8⟩ := h4 D v Dv D2v g M hM hv hDv hg heq hvM i
  refine ⟨h7, h8.trans (le_trans ?_ (show c₃ ≤ c₁ + c₂ + c₃ by linarith))⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => b2 i j).trans ?_
  simp

/-- a measurable function bounded almost everywhere on the cylinder -/
private lemma memLp_of_bdd {T : ℝ} {F : ℝ → E d → ℝ} {C : ℝ}
    (hF : AEStronglyMeasurable (uncurry F) (Qm D T))
    (h : ∀ᵐ y ∂Qm D T, |F y.1 y.2| ≤ C) : MemLp (uncurry F) 2 (Qm D T) :=
  MemLp.of_bound hF C h

/-- slices of a bounded function are bounded in `L²(Ω)` -/
private lemma slice_n2_le {T : ℝ} {F : ℝ → E d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ y ∂Qm D T, |F y.1 y.2| ≤ C) :
    ∀ᵐ t ∂tm T, n2 (om D) (F t) ≤ C * √((om D).real univ) :=
  (ae_slice h).mono fun _ ht => n2_le_of_abs_le hC ht

variable {P : Model d}

private lemma dim_pos (hP : P.Hypotheses) : 0 < d := by rcases hP.dim with h | h <;> omega

section facts
variable {R : ℝ} {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}

private lemma IsWS.φ_mem (hP : P.Hypotheses) (h : P.IsWeakSolution χ s) :
    MemLp (uncurry s.φ) 2 (Qm P.dom P.T) :=
  (sliceDeriv_iff.mp (h.φ_grad ⟨0, dim_pos hP⟩)).1

private lemma IsWS.σ_mem (hP : P.Hypotheses) (h : P.IsWeakSolution χ s) :
    MemLp (uncurry s.σ) 2 (Qm P.dom P.T) :=
  (sliceDeriv_iff.mp (h.σ_grad ⟨0, dim_pos hP⟩)).1

private lemma IsWS.z_mem (hP : P.Hypotheses) (h : P.IsWeakSolution χ s) :
    MemLp (uncurry s.z) 2 (Qm P.dom P.T) :=
  (sliceDeriv_iff.mp (h.z_grad ⟨0, dim_pos hP⟩)).1

private lemma IsWS.Du_mem (h : P.IsWeakSolution χ s) (i j : Fin d) :
    MemLp (uncurry (s.Du i j)) 2 (Qm P.dom P.T) := (sliceDeriv_iff.mp (h.u_grad i j)).2.1

private lemma IsWS.φ_bd (h : P.IsWeakSolution χ s) :
    ∀ᵐ y ∂Qm P.dom P.T, 0 ≤ s.φ y.1 y.2 ∧ s.φ y.1 y.2 ≤ P.N := by
  rw [← cyl_eq]; exact h.φ_bounds

private lemma IsWS.z_bd (h : P.IsWeakSolution χ s) :
    ∀ᵐ y ∂Qm P.dom P.T, 0 < s.z y.1 y.2 ∧ s.z y.1 y.2 < 1 := by
  rw [← cyl_eq]; exact h.z_bounds

private lemma IsWS.φt_mem (h : P.IsWeakSolution χ s) :
    MemLp (uncurry s.φt) 2 (Qm P.dom P.T) := by
  rw [← cyl_eq]; exact h.φ_time.1

private lemma IsWS.zt_mem (h : P.IsWeakSolution χ s) :
    MemLp (uncurry s.zt) 2 (Qm P.dom P.T) := by
  rw [← cyl_eq]; exact h.z_time.1

end facts

/-- the damage source -/
private noncomputable def Γs (P : Model d) (s : State d) (t : ℝ) (x : E d) : ℝ :=
  P.ι t x - P.Ψ (x, s.φ t x, strain s.Du t x)

/-- the nonlinearity `β + π` -/
private noncomputable def bπ (P : Model d) (r : ℝ) : ℝ := P.beta r + P.perturb r

private lemma mem_dom_ae (D : C2Domain d) (T : ℝ) :
    ∀ᵐ y ∂Qm D T, y.1 ∈ Ioo 0 T ∧ y.2 ∈ D.carrier := by
  rw [← cyl_eq]
  exact (ae_restrict_mem (D.measurableSet_cylinder T)).mono fun y hy => hy

/-- measurability and boundedness of `Ψ(x, φ, ε(u))` -/
private lemma Ψ_meas (hP : P.Hypotheses) {χ} {s : State d} (h : P.IsWeakSolution χ s) :
    AEStronglyMeasurable (fun y : ℝ × E d => P.Ψ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2))
      (Qm P.dom P.T) := by
  have hO : MeasurableSet (P.dom.carrier ×ˢ (univ : Set (ℝ × (Fin d → Fin d → ℝ)))) :=
    P.dom.isOpen.measurableSet.prod MeasurableSet.univ
  have h1 : Measurable
      ((P.dom.carrier ×ˢ (univ : Set (ℝ × (Fin d → Fin d → ℝ)))).indicator P.Ψ) := by
    classical
    have := hP.Ψ_contDiffOn.continuousOn.measurable_piecewise
      (g := fun _ => (0 : ℝ)) continuousOn_const hO
    rwa [← piecewise_eq_indicator]
  have h2 : AEMeasurable (fun y : ℝ × E d => strain s.Du y.1 y.2) (Qm P.dom P.T) := by
    refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
    exact ((IsWS.Du_mem h i j).aestronglyMeasurable.aemeasurable.add
      (IsWS.Du_mem h j i).aestronglyMeasurable.aemeasurable).div_const 2
  have h3 := h1.comp_aemeasurable (measurable_snd.aemeasurable.prodMk
    ((IsWS.φ_mem hP h).aestronglyMeasurable.aemeasurable.prodMk h2))
  refine h3.aestronglyMeasurable.congr ?_
  filter_upwards [mem_dom_ae P.dom P.T] with y hy
  exact indicator_of_mem (mk_mem_prod hy.2 (mem_univ _)) _

private lemma Γ_bdd (hP : P.Hypotheses) : ∃ C, 0 ≤ C ∧ ∀ χ s, P.IsWeakSolution χ s →
    MemLp (uncurry (Γs P s)) 2 (Qm P.dom P.T) ∧
      ∀ᵐ y ∂Qm P.dom P.T, |Γs P s y.1 y.2| ≤ C := by
  obtain ⟨CΨ, hΨ⟩ := hP.Ψ_bounded
  have hι : MemLp (uncurry P.ι) ⊤ (Qm P.dom P.T) := by rw [← cyl_eq]; exact hP.ι_memLp_top
  set Cι := (eLpNormEssSup (uncurry P.ι) (Qm P.dom P.T)).toReal with hCιd
  have hfin : eLpNormEssSup (uncurry P.ι) (Qm P.dom P.T) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hι.aestronglyMeasurable]; exact hι.eLpNorm_lt_top.ne
  have hCι : ∀ᵐ y ∂Qm P.dom P.T, |P.ι y.1 y.2| ≤ Cι := by
    filter_upwards [ae_le_eLpNormEssSup (f := uncurry P.ι) (μ := Qm P.dom P.T)] with y hy
    simpa [Cι, Real.norm_eq_abs, uncurry] using ENNReal.toReal_mono hfin hy
  refine ⟨|Cι| + |CΨ|, by positivity, fun χ s h => ?_⟩
  have hb : ∀ᵐ y ∂Qm P.dom P.T, |Γs P s y.1 y.2| ≤ |Cι| + |CΨ| := by
    filter_upwards [hCι, mem_dom_ae P.dom P.T] with y h1 h2
    have h3 := hΨ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2) ⟨h2.2, mem_univ _⟩
    exact (abs_sub _ _).trans (add_le_add (h1.trans (le_abs_self _))
      (h3.trans (le_abs_self _)))
  exact ⟨memLp_of_bdd (hι.aestronglyMeasurable.sub (Ψ_meas hP h)) hb, hb⟩

/-- `β` is continuous and monotone on `(0,1)` -/
private lemma beta_cont (hP : P.Hypotheses) : ContinuousOn P.beta (Ioo 0 1) :=
  (hP.βhat_contDiffOn.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).continuousOn_deriv_of_isOpen isOpen_Ioo
    le_rfl

end SourcesPart

/-! ### The equations of the density and of the damage

Products and compositions of bounded `H¹(Ω)` functions, and the Neumann problems that the slices
of the density and of the damage of a weak solution solve. -/

section TumourEquationPart

variable {d : ℕ} {D : C2Domain d} {P : Model d}

/-! #### Bounded `H¹` functions -/

/-- `u ∈ H¹ ∩ L^∞` with `|u| ≤ M` and gradient at most `c S` -/
private structure BH (D : C2Domain d) (M c S : ℝ) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : Prop where
  h1 : H1 D u Du
  bdd : ∀ᵐ x ∂om D, |u x| ≤ M
  der : ∀ i, n2 (om D) (Du i) ≤ c * S

private lemma BH.add {M c M' c' S : ℝ} {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ}
    (h : BH D M c S u Du)
    (h' : BH D M' c' S v Dv) :
    BH D (M + M') (c + c') S (fun x => u x + v x) fun i x => Du i x + Dv i x := by
  refine ⟨h.h1.add h'.h1, ?_, fun i => ?_⟩
  · filter_upwards [h.bdd, h'.bdd] with x h1 h2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · refine (n2_add_le (h.h1.memD i) (h'.h1.memD i)).trans ?_
    rw [add_mul]; exact add_le_add (h.der i) (h'.der i)

private lemma BH.neg {M c S : ℝ} {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : BH D M c S u Du) :
    BH D M c S (fun x => -u x) fun i x => -Du i x :=
  ⟨h.h1.neg, h.bdd.mono fun x hx => by rwa [abs_neg], fun i => by rw [n2_neg]; exact h.der i⟩

private lemma BH.sub {M c M' c' S : ℝ} {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ}
    (h : BH D M c S u Du)
    (h' : BH D M' c' S v Dv) :
    BH D (M + M') (c + c') S (fun x => u x - v x) fun i x => Du i x - Dv i x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

private lemma BH.mul {M c M' c' S : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') {u v : E d → ℝ}
    {Du Dv : Fin d → E d → ℝ} (h : BH D M c S u Du) (h' : BH D M' c' S v Dv) :
    BH D (M * M') (M' * c + M * c') S (fun x => u x * v x)
      fun i x => Du i x * v x + u x * Dv i x := by
  have hm (i) : MemLp (fun x => Du i x * v x) 2 (om D) := by
    simpa only [mul_comm] using
      memLp_mul_bdd h'.h1.mem.aestronglyMeasurable h'.bdd (h.h1.memD i)
  refine ⟨h.h1.mul_bdd h'.h1 h.bdd hm, ?_, fun i => ?_⟩
  · filter_upwards [h.bdd, h'.bdd] with x h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hM
  · refine (n2_add_le (hm i) (memLp_mul_bdd h.h1.mem.aestronglyMeasurable h.bdd
      (h'.h1.memD i))).trans ?_
    rw [add_mul, mul_assoc, mul_assoc]
    refine add_le_add ?_ ((n2_mul_le hM h.bdd (h'.h1.memD i)).trans
      (mul_le_mul_of_nonneg_left (h'.der i) hM))
    have := n2_mul_le hM' h'.bdd (h.h1.memD i)
    simp only [mul_comm (v _)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (h.der i) hM')

private lemma BH.const (D : C2Domain d) {S : ℝ} (k : ℝ) :
    BH D |k| 0 S (fun _ => k) fun _ _ => 0 := by
  refine ⟨(H1.of_smooth (D := D) (contDiff_const (c := k))).congr .rfl fun i =>
    .of_forall fun x => by simp [partialDeriv], .of_forall fun _ => le_rfl, fun i => ?_⟩
  rw [n2_zero, zero_mul]

private lemma BH.const_mul {M c S : ℝ} {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : BH D M c S u Du)
    (k : ℝ) : BH D (|k| * M) (|k| * c) S (fun x => k * u x) fun i x => k * Du i x := by
  refine ⟨h.h1.const_mul k, h.bdd.mono fun x hx => ?_, fun i => ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  · rw [n2_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.der i) (abs_nonneg _)

/-- derivative of a Lipschitz `C¹` function of two `H¹` functions -/
private lemma H1.comp2 {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 2 (uncurry G)) {K : ℝ≥0}
    (hK : LipschitzWith K (uncurry G)) {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ}
    (hu : H1 D u Du) (hv : H1 D v Dv) :
    ∃ (g₁ g₂ : E d → ℝ), AEStronglyMeasurable g₁ (om D) ∧ AEStronglyMeasurable g₂ (om D) ∧
      (∀ x, |g₁ x| ≤ K) ∧ (∀ x, |g₂ x| ≤ K) ∧
      H1 D (fun x => G (u x) (v x)) fun i x => g₁ x * Du i x + g₂ x * Dv i x := by
  let H : (Fin 2 → ℝ) → ℝ := fun p => G (p 0) (p 1)
  have hpr : ContDiff ℝ 1 fun p : Fin 2 → ℝ => (p 0, p 1) := by fun_prop
  have hH : ContDiff ℝ 1 H := (hG.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp hpr
  have hl : LipschitzWith K H := by
    refine LipschitzWith.of_dist_le_mul fun p q => (hK.dist_le_mul (p 0, p 1) (q 0, q 1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
    rw [Prod.dist_eq]
    exact max_le (dist_le_pi_dist p q 0) (dist_le_pi_dist p q 1)
  have hb : ∀ p, ‖fderiv ℝ H p‖ ≤ K := fun p => norm_fderiv_le_of_lipschitz ℝ hl
  have h := H1.chain (D := D) hH hb (u := ![u, v]) (Du := ![Du, Dv]) (by
    intro k; fin_cases k
    · exact hu
    · exact hv)
  have hm : AEStronglyMeasurable (fun x => fun k : Fin 2 => (![u, v] : Fin 2 → E d → ℝ) k x)
      (om D) := by
    refine (AEMeasurable.of_eval fun k => ?_).aestronglyMeasurable
    fin_cases k
    · exact hu.mem.aestronglyMeasurable.aemeasurable
    · exact hv.mem.aestronglyMeasurable.aemeasurable
  have hc (k : Fin 2) : Continuous fun p => fderiv ℝ H p (Pi.single k 1) :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨_, _, (hc 0).comp_aestronglyMeasurable hm, (hc 1).comp_aestronglyMeasurable hm,
    fun x => fderiv_single_le hb _ _, fun x => fderiv_single_le hb _ _, h.congr .rfl fun i =>
      .of_forall fun x => ?_⟩
  simp [Fin.sum_univ_two]

/-! #### Slice equations -/

/-- the Neumann equation of the damage, slice by slice -/
private lemma z_neq (hP : P.Hypotheses) {χ} {s : State d} (h : P.IsWeakSolution χ s) :
    MemLp (uncurry fun t x => bπ P (s.z t x)) 2 (Qm P.dom P.T) ∧
    ∀ᵐ t ∂tm P.T, NEq P.dom (fun i => s.Dz i t)
      (fun x => Γs P s t x - bπ P (s.z t x) - s.zt t x) fun _ _ => 0 := by
  obtain ⟨CΓ, -, hΓ⟩ := Γ_bdd hP
  have hΓm := (hΓ χ s h).1
  have hβ : MemLp (uncurry fun t x => P.beta (s.z t x)) 2 (Qm P.dom P.T) := by
    rw [← cyl_eq]; exact h.beta_memLp
  obtain ⟨L, hL⟩ := hP.perturb_lipschitz
  have hπ : MemLp (uncurry fun t x => P.perturb (s.z t x)) 2 (Qm P.dom P.T) := by
    refine memLp_of_bdd (C := |P.perturb 0| + L)
      (hL.continuous.comp_aestronglyMeasurable (IsWS.z_mem hP h).aestronglyMeasurable) ?_
    filter_upwards [IsWS.z_bd h] with y hy
    have h1 := hL.norm_sub_le (s.z y.1 y.2) 0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hy.1] at h1
    have h2 := abs_sub_abs_le_abs_sub (P.perturb (s.z y.1 y.2)) (P.perturb 0)
    have h3 : (L : ℝ) * s.z y.1 y.2 ≤ L := mul_le_of_le_one_right L.coe_nonneg hy.2.le
    linarith
  have hb : MemLp (uncurry fun t x => bπ P (s.z t x)) 2 (Qm P.dom P.T) := hβ.add hπ
  refine ⟨hb, ?_⟩
  have hDz : ∀ᵐ t ∂tm P.T, ∀ i, MemLp (s.Dz i t) 2 (om P.dom) :=
    ae_all_iff.mpr fun i => slice_memLp (sliceDeriv_iff.mp (h.z_grad i)).2.1
  filter_upwards [h.z_eq, slice_memLp hΓm, slice_memLp hβ, slice_memLp hπ,
    slice_memLp (IsWS.zt_mem h), hDz] with t h1 h2 h3 h4 h5 h6
  have h7 : MemLp (fun x => Γs P s t x - bπ P (s.z t x) - s.zt t x) 2 (om P.dom) :=
    (h2.sub (h3.add h4)).sub h5
  refine h3_neq_of_smooth h6 h7 (fun _ => MemLp.zero') fun η hη => ?_
  have hη' := C1c.of_test hη
  have hm := hη'.memLp (om P.dom)
  have hs : Integrable (fun x => ∑ i, s.Dz i t x * partialDeriv i η x) (om P.dom) :=
    integrable_finsetSum _ fun i _ => imul (h6 i) (hη'.memLp_pd i _)
  have e1 := h1 η hη
  have i1 := imul h5 hm
  have i2 := imul h3 hm
  have i3 := imul h4 hm
  have i12 : Integrable (fun x => s.zt t x * η x + ∑ i, s.Dz i t x * partialDeriv i η x)
      (om P.dom) := i1.add hs
  have i123 : Integrable (fun x => s.zt t x * η x + ∑ i, s.Dz i t x * partialDeriv i η x +
      P.beta (s.z t x) * η x) (om P.dom) := i12.add i2
  rw [integral_add i123 i3, integral_add i12 i2, integral_add i1 hs] at e1
  simp only [zero_mul, Finset.sum_const_zero, integral_zero, add_zero]
  have e2 : ∫ x in P.dom.carrier, (Γs P s t x - bπ P (s.z t x) - s.zt t x) * η x =
      (∫ x in P.dom.carrier, Γs P s t x * η x) - (∫ x in P.dom.carrier, P.beta (s.z t x) * η x) -
        (∫ x in P.dom.carrier, P.perturb (s.z t x) * η x) -
        ∫ x in P.dom.carrier, s.zt t x * η x := by
    have i4 := imul h2 hm
    have i5 : Integrable (fun x => Γs P s t x * η x - P.beta (s.z t x) * η x) (om P.dom) :=
      i4.sub i2
    have i6 : Integrable (fun x => Γs P s t x * η x - P.beta (s.z t x) * η x -
      P.perturb (s.z t x) * η x) (om P.dom) := i5.sub i3
    rw [← integral_sub i4 i2, ← integral_sub i5 i3, ← integral_sub i6 i1]
    congr 1; ext x; simp only [bπ]; ring
  rw [e2]
  change _ = ∫ x in P.dom.carrier, Γs P s t x * η x at e1
  linarith

/-- the tumour source of a solution -/
private noncomputable def Fs (P : Model d) (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d) (t : ℝ)
    (x : E d) : ℝ := P.source (s.φ t x) (s.σ t x) (s.z t x) (χ.1 t x)

/-- the control component `χ₁` -/
private lemma χ_facts {R : ℝ} {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} (hd : 0 < d)
    (h : P.ControlBound R χ) :
    MemLp (uncurry χ.1) 2 (Qm P.dom P.T) ∧ (∀ᵐ y ∂Qm P.dom P.T, |χ.1 y.1 y.2| ≤ |R|) ∧
      ∃ Dχ : Fin d → ℝ → E d → ℝ, (∀ i, P.dom.IsSliceDeriv P.T i χ.1 (Dχ i)) ∧
        ∀ i, n2 (Qm P.dom P.T) (uncurry (Dχ i)) ≤ |R| := by
  obtain ⟨⟨Dχ, h1, h2⟩, h3, h4⟩ := h
  have hm := fun i => sliceDeriv_iff.mp (h1 i)
  have h0 := (hm ⟨0, hd⟩).1
  rw [cyl_eq] at h2 h4
  refine ⟨h0, h4.mono fun y hy => hy.1.trans (le_abs_self R), Dχ, h1, fun i => ?_⟩
  refine n2_le_of_sq_le (hm i).2.1 (abs_nonneg _) ?_
  rw [sq_abs]
  refine le_trans (integral_mono_ae (hm i).2.1.integrable_sq (h0.integrable_sq.add
    (integrable_finsetSum _ fun j _ => (hm j).2.1.integrable_sq)) (.of_forall fun y => ?_)) h2
  have e1 := Finset.single_le_sum (f := fun i => Dχ i y.1 y.2 ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  have e2 := sq_nonneg (χ.1 y.1 y.2)
  change Dχ i y.1 y.2 ^ 2 ≤ χ.1 y.1 y.2 ^ 2 + ∑ i, Dχ i y.1 y.2 ^ 2
  linarith

/-- the source is bounded, uniformly in the solution -/
private lemma F_bdd (hP : P.Hypotheses) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ χ s, P.ControlBound R χ →
    P.IsWeakSolution χ s → MemLp (uncurry (Fs P χ s)) 2 (Qm P.dom P.T) ∧
      ∀ᵐ y ∂Qm P.dom P.T, |Fs P χ s y.1 y.2| ≤ C := by
  obtain ⟨Mp, hMp, hp⟩ := hP.p_bounds
  obtain ⟨Mg, hMg, hg⟩ := hP.g_bounds
  have hN := hP.N_pos
  refine ⟨(Mp + |R|) * P.N + P.N * Mg, by positivity, fun χ s hc hs => ?_⟩
  obtain ⟨c1, c2, -⟩ := χ_facts (dim_pos hP) hc
  have hb : ∀ᵐ y ∂Qm P.dom P.T, |Fs P χ s y.1 y.2| ≤ (Mp + |R|) * P.N + P.N * Mg := by
    filter_upwards [IsWS.φ_bd hs, c2] with y h1 h2
    have e1 : |P.p (s.σ y.1 y.2) (s.z y.1 y.2) - χ.1 y.1 y.2| ≤ Mp + |R| := by
      refine (abs_sub _ _).trans (add_le_add ?_ h2)
      rw [abs_of_nonneg (hp _ _).1]; exact (hp _ _).2
    have e2 : |s.φ y.1 y.2 * (1 - s.φ y.1 y.2 / P.N)| ≤ P.N := by
      have h3 : 0 ≤ 1 - s.φ y.1 y.2 / P.N := by
        rw [sub_nonneg, div_le_one hN]; exact h1.2
      have h4 : 1 - s.φ y.1 y.2 / P.N ≤ 1 := by
        have := div_nonneg h1.1 hN.le; linarith
      rw [abs_of_nonneg (mul_nonneg h1.1 h3)]
      exact (mul_le_of_le_one_right h1.1 h4).trans h1.2
    have e3 : |s.φ y.1 y.2 * P.g (s.σ y.1 y.2) (s.z y.1 y.2)| ≤ P.N * Mg := by
      rw [abs_of_nonneg (mul_nonneg h1.1 (hg _ _).1)]
      exact mul_le_mul h1.2 (hg _ _).2 (hg _ _).1 hN.le
    simp only [Fs, Model.source]
    refine (abs_sub _ _).trans (add_le_add ?_ e3)
    rw [mul_assoc, abs_mul]
    exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
  refine ⟨memLp_of_bdd ?_ hb, hb⟩
  have mφ := (IsWS.φ_mem hP hs).aestronglyMeasurable
  have mσ := (IsWS.σ_mem hP hs).aestronglyMeasurable
  have mz := (IsWS.z_mem hP hs).aestronglyMeasurable
  have mp : AEStronglyMeasurable (fun y : ℝ × E d => P.p (s.σ y.1 y.2) (s.z y.1 y.2))
      (Qm P.dom P.T) := hP.p_contDiff.continuous.comp_aestronglyMeasurable (mσ.prodMk mz)
  have mg : AEStronglyMeasurable (fun y : ℝ × E d => P.g (s.σ y.1 y.2) (s.z y.1 y.2))
      (Qm P.dom P.T) := hP.g_contDiff.continuous.comp_aestronglyMeasurable (mσ.prodMk mz)
  have mq := (mφ.aemeasurable.div_const P.N).aestronglyMeasurable
  exact (((mp.sub c1.aestronglyMeasurable).mul mφ).mul
    (aestronglyMeasurable_const.sub mq)).sub (mφ.mul mg)

/-- the Neumann equation of the tumour density, slice by slice -/
private lemma φ_neq (hP : P.Hypotheses) {R : ℝ} {χ} {s : State d} (hc : P.ControlBound R χ)
    (h : P.IsWeakSolution χ s) : ∀ᵐ t ∂tm P.T, NEq P.dom (fun i => s.Dφ i t)
      (fun x => Fs P χ s t x - s.φt t x) fun _ _ => 0 := by
  obtain ⟨CF, -, hF⟩ := F_bdd hP R
  have hFm := (hF χ s hc h).1
  have hDφ : ∀ᵐ t ∂tm P.T, ∀ i, MemLp (s.Dφ i t) 2 (om P.dom) :=
    ae_all_iff.mpr fun i => slice_memLp (sliceDeriv_iff.mp (h.φ_grad i)).2.1
  filter_upwards [h.φ_eq, slice_memLp hFm, slice_memLp (IsWS.φt_mem h), hDφ] with t h1 h2 h3 h4
  refine h3_neq_of_smooth h4 (h2.sub h3) (fun _ => MemLp.zero') fun η hη => ?_
  have hη' := C1c.of_test hη
  have hm := hη'.memLp (om P.dom)
  have hs : Integrable (fun x => ∑ i, s.Dφ i t x * partialDeriv i η x) (om P.dom) :=
    integrable_finsetSum _ fun i _ => imul (h4 i) (hη'.memLp_pd i _)
  have e1 := h1 η hη
  rw [integral_add (imul h3 hm) hs] at e1
  simp only [zero_mul, Finset.sum_const_zero, integral_zero, add_zero, sub_mul]
  rw [integral_sub (imul h2 hm) (imul h3 hm)]
  change _ = ∫ x in P.dom.carrier, Fs P χ s t x * η x at e1
  linarith

/-- space-time `L²` bound of a uniformly bounded function -/
private lemma n2_Q_le {T : ℝ} {F : ℝ → E d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ y ∂Qm D T, |F y.1 y.2| ≤ C) :
    n2 (Qm D T) (uncurry F) ≤ C * √((Qm D T).real univ) := n2_le_of_abs_le hC h

/-- initial data in `W` -/
private lemma neumann_data {v : E d → ℝ} (h : MemNeumannH2 D.carrier v) :
    ∃ (Dv : Fin d → E d → ℝ) (g : E d → ℝ), H1 D v Dv ∧ MemLp g 2 (om D) ∧
      NEq D Dv g fun _ _ => 0 := by
  obtain ⟨h0, Dv, D2v, h1, h2, h3⟩ := h
  have hg : MemLp (fun x => -∑ i, D2v i i x) 2 (om D) :=
    (memLp_finsetSum _ fun i _ => (h2 i i).1).neg
  refine ⟨Dv, fun x => -∑ i, D2v i i x, ⟨h0, fun i => (h1 i).1, fun i => (h1 i).2⟩, hg,
    h3_neq_of_smooth (fun i => (h1 i).1) hg (fun _ => MemLp.zero') fun η hη => ?_⟩
  have hη' := C1c.of_test hη
  have hm := hη'.memLp (om D)
  have e := h3 η hη
  rw [integral_add (imul (memLp_finsetSum _ fun i _ => (h2 i i).1) hm)
    (integrable_finsetSum _ fun i _ => imul (h1 i).1 (hη'.memLp_pd i _))] at e
  simp only [zero_mul, Finset.sum_const_zero, integral_zero, add_zero, neg_mul, integral_neg]
  linarith

end TumourEquationPart

/-! ### Sums of slice norms

The sum of the slice norms of finitely many functions is square integrable in time. -/

section SliceSumsPart

variable {d : ℕ} {D : C2Domain d} {P : Model d}

/-- slice-wise bounds of a function `f(t)` by a combination of slice norms -/
private lemma sum_slice {ι : Type*} [Fintype ι] {T : ℝ} {F : ι → ℝ → E d → ℝ}
    (hF : ∀ q, MemLp (uncurry (F q)) 2 (Qm D T)) :
    MemLp (fun t => ∑ q, n2 (om D) (F q t)) 2 (tm T) ∧
      n2 (tm T) (fun t => ∑ q, n2 (om D) (F q t)) ≤
        ∑ q, n2 (Qm D T) (uncurry (F q)) := by
  refine ⟨memLp_finsetSum _ fun q _ => n2_slice_memLp (hF q), ?_⟩
  refine (n2_sum_le _ fun q _ => n2_slice_memLp (hF q)).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun q _ => n2_slice (hF q)

end SliceSumsPart

/-! ### The displacement of a solution

The displacement of a weak solution satisfies the assumptions of the abstract first order bound. -/

section DisplacementOfPart

open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (apply4 contract)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
variable {d : ℕ} {D : C2Domain d} {P : Model d}

private lemma approx_of_H10 {u : E d → ℝ} (h : MemH10On D.carrier u) :
    ∃ Du, Approx D D.carrier u Du := by
  obtain ⟨h0, Du, h1, φ, h2, h3, h4⟩ := h
  have hc := fun k => C1c.of_test (h2 k)
  exact ⟨Du, φ, hc, L2Lim.of_eLpNorm (fun k => (hc k).memLp _) h0 h3, fun i =>
    L2Lim.of_eLpNorm (fun k => (hc k).memLp_pd i _) (h1 i).1 (h4 i)⟩

private lemma Approx.congr_grad {W : Set (E d)} {u : E d → ℝ} {Du Dv : Fin d → E d → ℝ}
    (h : Approx D W u Du) (h' : H1 D u Dv) : Approx D W u Dv := by
  have h1 := h.h1
  obtain ⟨η, e1, e2, e3⟩ := h
  exact ⟨η, e1, e2, fun i => (e3 i).congr (fun _ => .rfl) (h1.unique h' i)⟩

/-- initial displacement: gradient and Hessian -/
private lemma u0_data (hP : P.Hypotheses) : ∃ (Du₀ : Fin d → Fin d → E d → ℝ)
    (D2u₀ : Fin d → Fin d → Fin d → E d → ℝ),
    (∀ α, Approx P.dom P.dom.carrier (fun x => P.u₀ x α) (Du₀ α)) ∧
      ∀ α i, H1 P.dom (Du₀ α i) (D2u₀ α i) := by
  have key (α : Fin d) : ∃ (Dv : Fin d → E d → ℝ) (D2v : Fin d → Fin d → E d → ℝ),
      Approx P.dom P.dom.carrier (fun x => P.u₀ x α) Dv ∧ ∀ i, H1 P.dom (Dv i) (D2v i) := by
    obtain ⟨⟨h0, Du, D2u, h1, h2⟩, h3⟩ := hP.u₀_mem α
    obtain ⟨Dv, hv⟩ := approx_of_H10 h3
    exact ⟨Du, D2u, hv.congr_grad ⟨h0, fun i => (h1 i).1, fun i => (h1 i).2⟩,
      fun i => ⟨(h1 i).1, fun j => (h2 i j).1, fun j => (h2 i j).2⟩⟩
  choose Dv D2v h1 h2 using key
  exact ⟨Dv, D2v, h1, h2⟩

/-- the elasticity form of the model -/
private lemma model_form (hP : P.Hypotheses) :
    ∃ c₀ Cp, DirForm P.dom d P.A P.dom.carrier c₀ Cp := by
  obtain ⟨c, hc, h⟩ := hP.A_posDef
  obtain ⟨Cp, hCp, hp⟩ := poincare P.dom (dim_pos hP)
  exact ⟨c / 2, Cp, elas_form P.dom hP.A_symm hc h, hCp, hp⟩

/-- slices bounded in `L²(Ω)` give an `L²(Q)` function -/
private lemma memLp_of_slice {T : ℝ} {F : ℝ → E d → ℝ} {C : ℝ}
    (hF : AEStronglyMeasurable (uncurry F) (Qm D T))
    (h : ∀ᵐ t ∂tm T, MemLp (F t) 2 (om D) ∧ n2 (om D) (F t) ≤ C) :
    MemLp (uncurry F) 2 (Qm D T) := by
  refine (memLp_two_iff_integrable_sq hF).mpr ?_
  have hsq : AEStronglyMeasurable (fun y : ℝ × E d => uncurry F y ^ 2) (Qm D T) := hF.pow 2
  rw [integrable_prod_iff hsq]
  refine ⟨h.mono fun t ht => ht.1.integrable_sq, ?_⟩
  refine (integrable_const (C ^ 2)).mono hsq.norm.integral_prod_right' (h.mono fun t ht => ?_)
  have h1 : ∫ x in D.carrier, ‖uncurry F (t, x) ^ 2‖ = n2 (om D) (F t) ^ 2 := by
    rw [n2_sq ht.1]
    exact integral_congr_ae (.of_forall fun x => by simp [uncurry])
  change ‖∫ x in D.carrier, ‖uncurry F (t, x) ^ 2‖‖ ≤ _
  rw [h1, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (n2_nonneg _) ht.2 2

/-- the body force -/
private lemma force_facts (hP : P.Hypotheses) : ∃ Bf, 0 ≤ Bf ∧
    (∀ α, MemLp (uncurry fun t x => P.f t x α) 2 (Qm P.dom P.T)) ∧
      ∀ᵐ t ∂tm P.T, ∑ α, n2 (om P.dom) (fun x => P.f t x α) ≤ Bf := by
  have key (α : Fin d) : ∀ᵐ t ∂tm P.T, MemLp (fun x => P.f t x α) 2 (om P.dom) ∧
      n2 (om P.dom) (fun x => P.f t x α) ≤ (P.dom.linftyL2 P.T fun t x => P.f t x α).toReal := by
    have hfin := hP.f_bounded α
    filter_upwards [ENNReal.ae_le_essSup (μ := tm P.T)
      fun t => eLpNorm (fun x => P.f t x α) 2 (om P.dom)] with t ht
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (ht.trans_lt hfin),
      ENNReal.toReal_mono hfin.ne ht⟩
  refine ⟨∑ α, (P.dom.linftyL2 P.T fun t x => P.f t x α).toReal,
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun α => ?_, ?_⟩
  · refine memLp_of_slice ?_ (key α)
    have := hP.f_measurable α
    rwa [cyl_eq] at this
  · filter_upwards [ae_all_iff.mpr key] with t ht
    exact Finset.sum_le_sum fun α _ => (ht α).2

/-- extension of a weak equation from smooth to `C¹_c` test fields -/
private lemma weakEq_of_smooth {m : ℕ} {W : Set (E d)} (hW : IsOpen W)
    {a : Fin m → Fin d → Fin m → Fin d → ℝ}
    {Dv G : Fin m → Fin d → E d → ℝ} {f : Fin m → E d → ℝ} (hDv : ∀ α i, MemLp (Dv α i) 2 (om D))
    (hf : ∀ α, MemLp (f α) 2 (om D)) (hG : ∀ α i, MemLp (G α i) 2 (om D))
    (h : ∀ η : Fin m → E d → ℝ, (∀ α, IsTestFunctionOn W (η α)) →
      ∫ x in D.carrier, ∑ α, ∑ i, fl a Dv α i x * partialDeriv i (η α) x =
        (∫ x in D.carrier, ∑ α, f α x * η α x) +
          ∫ x in D.carrier, ∑ α, ∑ i, G α i x * partialDeriv i (η α) x) :
    WeakEq D a W Dv f G := by
  intro η hη
  choose ξ hξ hlim using fun α => (hη α).exists_smooth hW
  have h0 (α) : L2Lim (om D) (ξ α) (η α) :=
    L2Lim.of_unif (fun n => (C1c.of_test (hξ α n)).memLp _) ((hη α).memLp _) fun ε hε =>
      (hlim α ε hε).mono fun n hn x => (hn x).1
  have h1 (α i) : L2Lim (om D) (fun n => partialDeriv i (ξ α n)) (partialDeriv i (η α)) :=
    L2Lim.of_unif (fun n => (C1c.of_test (hξ α n)).memLp_pd i _) ((hη α).memLp_pd i _) fun ε hε =>
      (hlim α ε hε).mono fun n hn x => (hn x).2 i
  have lim (Q : Fin m → Fin d → E d → ℝ) (hQ : ∀ α i, MemLp (Q α i) 2 (om D)) :
      Tendsto (fun n => ∫ x in D.carrier, ∑ α, ∑ i, Q α i x * partialDeriv i (ξ α n) x) atTop
        (𝓝 (∫ x in D.carrier, ∑ α, ∑ i, Q α i x * partialDeriv i (η α) x)) := by
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
      imul (hQ α i) (h1 α i).mem_lim]
    refine (tendsto_finsetSum Finset.univ fun α _ => ?_).congr fun n => (integral_finsetSum _
      fun α _ => integrable_finsetSum _ fun i _ => imul (hQ α i) ((h1 α i).mem n)).symm
    rw [integral_finsetSum _ fun i _ => imul (hQ α i) (h1 α i).mem_lim]
    refine (tendsto_finsetSum Finset.univ fun i _ => ?_).congr fun n => (integral_finsetSum _
      fun i _ => imul (hQ α i) ((h1 α i).mem n)).symm
    exact (L2Lim.const (hQ α i)).integral_mul (h1 α i)
  have lim' : Tendsto (fun n => ∫ x in D.carrier, ∑ α, f α x * ξ α n x) atTop
      (𝓝 (∫ x in D.carrier, ∑ α, f α x * η α x)) := by
    rw [integral_finsetSum _ fun α _ => imul (hf α) (h0 α).mem_lim]
    refine (tendsto_finsetSum Finset.univ fun α _ => ?_).congr fun n => (integral_finsetSum _
      fun α _ => imul (hf α) ((h0 α).mem n)).symm
    exact (L2Lim.const (hf α)).integral_mul (h0 α)
  exact tendsto_nhds_unique (lim _ fun α i => fl_memLp a hDv α i)
    ((lim'.add (lim _ hG)).congr fun n => (h (fun α => ξ α n) fun α => hξ α n).symm)

/-- **The displacement of a weak solution fits the abstract setting.** -/
private lemma disp_of_sol (hP : P.Hypotheses) {Bf : ℝ}
    (hf : ∀ α, MemLp (uncurry fun t x => P.f t x α) 2 (Qm P.dom P.T))
    (hfB : ∀ᵐ t ∂tm P.T, ∑ α, n2 (om P.dom) (fun x => P.f t x α) ≤ Bf) {Mb : ℝ}
    (hMb : ∀ a b i j k l, |P.B a b i j k l| ≤ Mb) {Du₀ : Fin d → Fin d → E d → ℝ}
    (hDu₀ : ∀ α, Approx P.dom P.dom.carrier (fun x => P.u₀ x α) (Du₀ α)) {χ} {s : State d}
    (hs : P.IsWeakSolution χ s) :
    Disp P.dom P.T P.A Mb Bf (nA P.dom Du₀)
      (fun α i k l t x => P.B (s.φ t x) (s.z t x) α i k l) (fun α t x => P.f t x α)
      (fun α x => P.u₀ x α) Du₀ (fun α t x => s.w t x α) s.Dw ∧
    ∀ᵐ t ∂tm P.T, ∀ α i, s.Du α i t =ᵐ[om P.dom]
      fun x => Du₀ α i x + ∫ r in Ioc 0 t, s.Dw α i r x := by
  have mφ := (IsWS.φ_mem hP hs).aestronglyMeasurable
  have mz := (IsWS.z_mem hP hs).aestronglyMeasurable
  have hwm (α i) := sliceDeriv_iff.mp (hs.w_grad α i)
  have i₀ : Fin d := ⟨0, dim_pos hP⟩
  have hprim : ∀ᵐ t ∂tm P.T, ∀ α i, s.Du α i t =ᵐ[om P.dom]
      fun x => Du₀ α i x + ∫ r in Ioc 0 t, s.Dw α i r x :=
    ae_all_iff.mpr fun α => ae_all_iff.mpr fun i =>
      prim_sliceDeriv (hs.u_time α) (hDu₀ α).h1.mem ((hDu₀ α).h1.memD i) ((hDu₀ α).h1.weak i)
        (hs.u_grad α i) (hs.w_grad α i)
  have hbm (α i k l) : AEStronglyMeasurable
      (uncurry fun t x => P.B (s.φ t x) (s.z t x) α i k l) (Qm P.dom P.T) :=
    (hP.B_contDiff α i k l).continuous.comp_aestronglyMeasurable (mφ.prodMk mz)
  have hwH (α) := slice_H1 (hs.w_grad α) (hwm α i₀).1
  refine ⟨⟨hbm, fun α i k l => .of_forall fun y => hMb _ _ _ _ _ _, hf, hfB, hDu₀, le_rfl,
    fun α => (hwm α i₀).1, fun α i => (hwm α i).2.1, ?_, ?_⟩, hprim⟩
  · filter_upwards [hs.w_dirichlet, ae_all_iff.mpr hwH] with t h1 h2 α
    obtain ⟨Dv, hv⟩ := approx_of_H10 (h1 α)
    exact hv.congr_grad (h2 α)
  · have hbs : ∀ᵐ t ∂tm P.T, ∀ α i k l, AEStronglyMeasurable
        (fun x => P.B (s.φ t x) (s.z t x) α i k l) (om P.dom) :=
      ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
        ae_all_iff.mpr fun l => slice_aesm (hbm α i k l)
    have hDus : ∀ᵐ t ∂tm P.T, ∀ α i, MemLp (s.Du α i t) 2 (om P.dom) :=
      ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => slice_memLp (IsWS.Du_mem hs α i)
    filter_upwards [hs.u_eq, ae_all_iff.mpr hwH, hbs, hDus, hprim,
      ae_all_iff.mpr fun α => slice_memLp (hf α)] with t h1 h2 h3 h4 h5 h6
    have hMb0 : 0 ≤ Mb := (abs_nonneg _).trans (hMb 0 0 i₀ i₀ i₀ i₀)
    have hDw (α i) : MemLp (s.Dw α i t) 2 (om P.dom) := (h2 α).memD i
    obtain ⟨g1, -⟩ := stress_bound (D := P.dom) hMb0 h3
      (fun α i k l => .of_forall fun x => hMb _ _ _ _ _ _) h4
    have g2 (α i) : (fun x =>
        -∑ k, ∑ l, P.B (s.φ t x) (s.z t x) α i k l * s.Du k l t x) =ᵐ[om P.dom]
        fun x => -∑ k, ∑ l, P.B (s.φ t x) (s.z t x) α i k l *
          (Du₀ k l x + ∫ r in Ioc 0 t, s.Dw k l r x) := by
      filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => h5 k l] with x hx
      simp only [hx]
    have hEq : WeakEq P.dom P.A P.dom.carrier (fun α i => s.Dw α i t) (fun α x => P.f t x α)
        fun α i x => -∑ k, ∑ l, P.B (s.φ t x) (s.z t x) α i k l * s.Du k l t x := by
      refine weakEq_of_smooth P.dom.isOpen hDw h6 g1 fun η hη => ?_
      have hp (α i) : MemLp (partialDeriv i (η α)) 2 (om P.dom) := (C1c.of_test (hη α)).memLp_pd i _
      have e1 := h1 η hη
      have e2 : ∀ x, contract (apply4 P.A (strain s.Dw t x) +
          apply4 (P.B (s.φ t x) (s.z t x)) (strain s.Du t x))
          (symPart fun i j => partialDeriv j (η i) x) =
          (∑ α, ∑ i, fl P.A (fun α i => s.Dw α i t) α i x * partialDeriv i (η α) x) -
            ∑ α, ∑ i, (-∑ k, ∑ l, P.B (s.φ t x) (s.z t x) α i k l * s.Du k l t x) *
              partialDeriv i (η α) x := fun x => by
        have s1 : strain s.Dw t x = symPart fun i j => s.Dw i j t x := rfl
        have s2 : strain s.Du t x = symPart fun i j => s.Du i j t x := rfl
        rw [s1, s2, contract_symPart fun i j => by
          rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, apply4_symm hP.A_symm,
            apply4_symm (hP.B_symm _ _)], ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, Pi.add_apply, apply4_symPart hP.A_symm, apply4_symPart (hP.B_symm _ _)]
        simp only [fl]; ring
      simp only [e2] at e1
      rw [integral_sub (pair_integrable (fun α i => fl_memLp P.A hDw α i) hp)
        (pair_integrable g1 hp)] at e1
      linarith
    intro η hη
    have hp (α i) : MemLp (partialDeriv i (η α)) 2 (om P.dom) := (hη α).memLp_pd i _
    rw [hEq η hη]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => g2 α i] with x hx
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by rw [hx α i]

end DisplacementOfPart

/-! ### Time differences and the elastic coefficients

Difference quotients in time of functions that are primitives in time, and the gradients of the
elastic coefficients. -/

section TimeShiftPart

open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
variable {d : ℕ} {D : C2Domain d} {P : Model d} {T : ℝ}

/-- slice-wise equality of `L²(Q)` functions is equality on the cylinder -/
private lemma ae_of_slice_eq {F G : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T))
    (hG : MemLp (uncurry G) 2 (Qm D T)) (h : ∀ᵐ t ∂tm T, F t =ᵐ[om D] G t) :
    ∀ᵐ y ∂Qm D T, F y.1 y.2 = G y.1 y.2 := by
  have hm : MemLp (uncurry fun t x => F t x - G t x) 2 (Qm D T) := hF.sub hG
  have h0 : n2 (Qm D T) (uncurry fun t x => F t x - G t x) = 0 := by
    rw [← sq_eq_zero_iff, n2_sq_int hm]
    refine (integral_congr_ae (h.mono fun t ht => ?_)).trans (integral_zero _ _)
    have : n2 (om D) (fun x => F t x - G t x) = 0 := by
      rw [n2_congr (ht.mono fun x hx => by simp only [hx, sub_self] :
        (fun x => F t x - G t x) =ᵐ[om D] fun _ => 0), n2_zero]
    change n2 (om D) (fun x => F t x - G t x) ^ 2 = 0
    rw [this]; norm_num
  filter_upwards [ae_eq_zero_of_n2 hm h0] with y hy
  exact sub_eq_zero.mp hy

private lemma Q_mono {p : ℝ × E d → Prop} (h : ∀ᵐ y ∂Qm D T, p y) {T' : ℝ} (hT : T' ≤ T) :
    ∀ᵐ y ∂Qm D T', p y :=
  ae_mono (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl) le_rfl) h

private lemma Q_shift {p : ℝ × E d → Prop} (h : ∀ᵐ y ∂Qm D T, p y) {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ y ∂Qm D (T - k), p (y.1 + k, y.2) := by
  have h1 : QuasiMeasurePreserving (fun t : ℝ => t + k) (tm (T - k)) (tm T) := by
    refine ⟨(measurable_add_const k).aemeasurable, ?_⟩
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.map_apply (measurable_add_const k) hs]
    have h2 := par_ae_shift (T := T) (p := fun t => t ∉ s) (measure_eq_zero_iff_ae_notMem.mp h0) hk
    exact measure_eq_zero_iff_ae_notMem.mpr h2
  exact (h1.prodMap (QuasiMeasurePreserving.id (om D))).ae h

/-- a primitive in time of `L²(Q)` data, as an instance of `IsTimePrimitive` -/
private lemma prim_of_integral {f₀ : E d → ℝ} {g : ℝ → E d → ℝ} (hf₀ : MemLp f₀ 2 (om D))
    (hg : MemLp (uncurry g) 2 (Qm D T)) :
    D.IsTimePrimitive T f₀ g (fun t x => f₀ x + ∫ s in Ioc 0 t, g s x) ∧
      MemLp (uncurry fun t x => f₀ x + ∫ s in Ioc 0 t, g s x) 2 (Qm D T) := by
  refine ⟨⟨by rw [cyl_eq]; exact hg, fun t _ => .of_forall fun x => rfl⟩, ?_⟩
  exact (memLp_snd hf₀).add (memLp_time_integral hg)

/-- time difference quotients of a function that is a primitive almost everywhere -/
private lemma diffquot_of_ae {f₀ : E d → ℝ} {g f : ℝ → E d → ℝ} (hf₀ : MemLp f₀ 2 (om D))
    (hg : MemLp (uncurry g) 2 (Qm D T))
    (h : ∀ᵐ y ∂Qm D T, f y.1 y.2 = f₀ y.2 + ∫ s in Ioc 0 y.1, g s y.2) {k : ℝ} (hk : 0 < k)
    (hkT : k < T) :
    MemLp (uncurry fun t x => f (t + k) x - f t x) 2 (Qm D (T - k)) ∧
      n2 (Qm D (T - k)) (uncurry fun t x => f (t + k) x - f t x) ≤
        k * n2 (Qm D T) (uncurry g) := by
  obtain ⟨h1, h2⟩ := prim_of_integral hf₀ hg
  have e : (uncurry fun t x => f (t + k) x - f t x) =ᵐ[Qm D (T - k)]
      uncurry fun t x => (f₀ x + ∫ s in Ioc 0 (t + k), g s x) -
        (f₀ x + ∫ s in Ioc 0 t, g s x) := by
    filter_upwards [Q_shift h hk.le, Q_mono h (sub_le_self T hk.le)] with y h3 h4
    simp only [uncurry]
    rw [h4]; exact congrArg (· - _) h3
  refine ⟨((prim_shift h1 h2 hk hkT).2).ae_eq e.symm, ?_⟩
  rw [n2_congr e]
  exact prim_diffquot_le h1 h2 hk hkT

/-- elasticity coefficients along a solution -/
private lemma coef_slice (hP : P.Hypotheses) {Mb Cg : ℝ}
    (hMb : ∀ a b i j k l, |P.B a b i j k l| ≤ Mb)
    (hCg : 0 ≤ Cg) : ∃ K₄, 0 ≤ K₄ ∧ ∀ (φ z : E d → ℝ) (Dφ Dz : Fin d → E d → ℝ),
      H1 P.dom φ Dφ → H1 P.dom z Dz →
      (∀ i, MemLp (fun x => Dφ i x ^ 2) 2 (om P.dom) ∧
        n2 (om P.dom) (fun x => Dφ i x ^ 2) ≤ Cg) →
      (∀ i, MemLp (fun x => Dz i x ^ 2) 2 (om P.dom) ∧
        n2 (om P.dom) (fun x => Dz i x ^ 2) ≤ Cg) →
      ∃ Db, Coef P.dom Mb K₄ (fun α i k l x => P.B (φ x) (z x) α i k l) Db := by
  choose K hK using hP.B_lipschitz
  refine ⟨∑ α, ∑ i, ∑ k, ∑ l, 2 * (K α i k l : ℝ) ^ 2 * (Cg + Cg), by positivity,
    fun φ z Dφ Dz h1 h2 h3 h4 => ?_⟩
  have key (α i k l) := H1.comp2 (D := P.dom) (G := fun a b => P.B a b α i k l)
    (hP.B_contDiff α i k l) (hK α i k l) h1 h2
  choose g₁ g₂ m1 m2 b1 b2 hH using key
  refine ⟨_, hH, fun α i k l => .of_forall fun x => hMb _ _ _ _ _ _, fun α i k l j => ?_⟩
  have hB : MemLp (fun x => 2 * (K α i k l : ℝ) ^ 2 * (Dφ j x ^ 2 + Dz j x ^ 2)) 2 (om P.dom) :=
    ((h3 j).1.add (h4 j).1).const_mul _
  have hle : ∀ x, |(g₁ α i k l x * Dφ j x + g₂ α i k l x * Dz j x) ^ 2| ≤
      |2 * (K α i k l : ℝ) ^ 2 * (Dφ j x ^ 2 + Dz j x ^ 2)| := fun x => by
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
    have e1 : (g₁ α i k l x) ^ 2 ≤ (K α i k l : ℝ) ^ 2 := sq_le_sq' (by
      linarith [(abs_le.mp (b1 α i k l x)).1]) (abs_le.mp (b1 α i k l x)).2
    have e2 : (g₂ α i k l x) ^ 2 ≤ (K α i k l : ℝ) ^ 2 := sq_le_sq' (by
      linarith [(abs_le.mp (b2 α i k l x)).1]) (abs_le.mp (b2 α i k l x)).2
    have e3 := mul_le_mul_of_nonneg_right e1 (sq_nonneg (Dφ j x))
    have e4 := mul_le_mul_of_nonneg_right e2 (sq_nonneg (Dz j x))
    nlinarith [sq_nonneg (g₁ α i k l x * Dφ j x - g₂ α i k l x * Dz j x)]
  refine ⟨hB.mono (((hH α i k l).memD j).aestronglyMeasurable.pow 2) (.of_forall hle),
    (n2_le_of_ae hB (.of_forall hle)).trans ?_⟩
  have e5 := n2_const_mul (μ := om P.dom) (2 * (K α i k l : ℝ) ^ 2)
    (fun x => Dφ j x ^ 2 + Dz j x ^ 2)
  rw [e5, abs_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ((n2_add_le (h3 j).1 (h4 j).1).trans
    (add_le_add (h3 j).2 (h4 j).2)) (by positivity)) ?_
  refine (Finset.single_le_sum (f := fun l => 2 * (K α i k l : ℝ) ^ 2 * (Cg + Cg))
    (fun _ _ => by positivity) (Finset.mem_univ l)).trans ?_
  refine (Finset.single_le_sum (f := fun k => ∑ l, 2 * (K α i k l : ℝ) ^ 2 * (Cg + Cg))
    (fun _ _ => by positivity) (Finset.mem_univ k)).trans ?_
  refine (Finset.single_le_sum (f := fun i => ∑ k, ∑ l, 2 * (K α i k l : ℝ) ^ 2 * (Cg + Cg))
    (fun _ _ => by positivity) (Finset.mem_univ i)).trans ?_
  exact Finset.single_le_sum
    (f := fun α => ∑ i, ∑ k, ∑ l, 2 * (K α i k l : ℝ) ^ 2 * (Cg + Cg))
    (fun _ _ => by positivity) (Finset.mem_univ α)

end TimeShiftPart

/-! ### The linear step

The boundary field `NF`, the bilinear form `aF`, the solution notions `PSol` and `SSol` of the
linear parabolic problems, the fixed data `Ctx`, the step `Step` from an input to an output
state, and the weighted distance `dst`. -/

section StepPart

open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- A `C¹` field with normal component one on the boundary, whose divergence functional is
comparable with the surface measure. -/
private structure NF (D : C2Domain d) (N : Fin d → E d → ℝ) (cS : ℝ) : Prop where
  fin : IsFiniteMeasure D.surface
  c1 : ∀ i, ContDiff ℝ 1 (N i)
  nn : ∀ x ∈ D.carrier, 0 ≤ dotρ D N x
  one : ∀ x ∈ frontier D.carrier, ∑ i, N i x * D.normal x i = 1
  cS0 : 0 ≤ cS
  le : ∀ η : E d → ℝ, ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
    ∫ x, η x ∂D.surface ≤ cS * ∫ x in D.carrier, divF N η x
  ge : ∀ η : E d → ℝ, ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
    ∫ x in D.carrier, divF N η x ≤ cS * ∫ x, η x ∂D.surface

/-- density of the divergence of `u v N` -/
private noncomputable def bI (N : Fin d → E d → ℝ) (u : E d → ℝ) (Du : Fin d → E d → ℝ)
    (v : E d → ℝ)
    (Dv : Fin d → E d → ℝ) (x : E d) : ℝ :=
  ∑ i, (N i x * (Du i x * v x + u x * Dv i x) + u x * v x * partialDeriv i (N i) x)

/-- the boundary form `∫_Ω div (u v N)` -/
private noncomputable def bF (D : C2Domain d) (N : Fin d → E d → ℝ) (u : E d → ℝ)
    (Du : Fin d → E d → ℝ)
    (v : E d → ℝ) (Dv : Fin d → E d → ℝ) : ℝ := ∫ x in D.carrier, bI N u Du v Dv x

/-- the form `∫ ∇u·∇v + u v + κ div (u v N)` -/
private noncomputable def aF (D : C2Domain d) (κ : ℝ) (N : Fin d → E d → ℝ) (u : E d → ℝ)
    (Du : Fin d → E d → ℝ) (v : E d → ℝ) (Dv : Fin d → E d → ℝ) : ℝ :=
  ∫ x in D.carrier, ((∑ i, Du i x * Dv i x) + u x * v x + κ * bI N u Du v Dv x)

/-- the functional `∫ F₀ v + F₁·∇v` -/
private noncomputable def pF (D : C2Domain d) (F₀ : E d → ℝ) (F₁ : Fin d → E d → ℝ) (v : E d → ℝ)
    (Dv : Fin d → E d → ℝ) : ℝ := ∫ x in D.carrier, (F₀ x * v x + ∑ i, F₁ i x * Dv i x)

/-- Solutions of `y' + A y + y = F` with `y(0) = y₀`, integrated in time. -/
private structure PSol (D : C2Domain d) (T κ : ℝ) (N : Fin d → E d → ℝ) (y₀ : E d → ℝ)
    (F₀ : ℝ → E d → ℝ) (F₁ : Fin d → ℝ → E d → ℝ) (y : ℝ → E d → ℝ) (Dy : Fin d → ℝ → E d → ℝ) :
    Prop where
  mem : MemLp (uncurry y) 2 (Qm D T)
  memD : ∀ i, MemLp (uncurry (Dy i)) 2 (Qm D T)
  h1 : ∀ᵐ t ∂tm T, H1 D (y t) fun i => Dy i t
  slice : ∀ t ∈ Icc 0 T, MemLp (y t) 2 (om D)
  eq : ∀ t ∈ Icc 0 T, ∀ η Dη, H1 D η Dη →
    (∫ x in D.carrier, y t x * η x) - (∫ x in D.carrier, y₀ x * η x) +
      ∫ r in Ioc 0 t, aF D κ N (y r) (fun i => Dy i r) η Dη =
      ∫ r in Ioc 0 t, pF D (F₀ r) (fun i => F₁ i r) η Dη

/-- Strong solutions of the Neumann problem `y' - Δy + y = F`, `y(0) = y₀`. -/
private structure SSol (D : C2Domain d) (T : ℝ) (y₀ : E d → ℝ) (F y yt : ℝ → E d → ℝ)
    (Dy : Fin d → ℝ → E d → ℝ) : Prop where
  prim : D.IsTimePrimitive T y₀ yt y
  mem : MemLp (uncurry y) 2 (Qm D T)
  der : ∀ i, D.IsSliceDeriv T i y (Dy i)
  eq : ∀ᵐ t ∂tm T, NEq D (fun i => Dy i t) (fun x => F t x - y t x - yt t x) fun _ _ => 0

/-- projection onto `[lo, hi]` -/
private noncomputable def pr (lo hi r : ℝ) : ℝ := max lo (min r hi)

/-- the fixed data of the iteration -/
private structure Ctx (d : ℕ) where
  /-- the model -/
  P : Model d
  /-- the control -/
  χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)
  /-- bound of the control -/
  R : ℝ
  /-- lower damage barrier -/
  r₁ : ℝ
  /-- upper damage barrier -/
  r₂ : ℝ
  /-- boundary field -/
  N : Fin d → E d → ℝ
  /-- comparison constant -/
  cS : ℝ
  /-- boundary data, zeroth order -/
  Γ₀ : ℝ → E d → ℝ
  /-- boundary data, first order -/
  Γ₁ : Fin d → ℝ → E d → ℝ
  /-- gradient of the initial displacement -/
  Du₀ : Fin d → Fin d → E d → ℝ
  /-- bound of the elasticity tensor -/
  Mb : ℝ
  /-- bound of the force -/
  Bf : ℝ

/-- the properties of the fixed data -/
private structure Ctx.Ok (c : Ctx d) : Prop where
  hyp : c.P.Hypotheses
  ctrl : c.P.ControlBound c.R c.χ
  nonneg : ∀ᵐ y ∂Qm c.P.dom c.P.T, 0 ≤ c.χ.2 y.1 y.2
  nf : NF c.P.dom c.N c.cS
  Γ₀_mem : MemLp (uncurry c.Γ₀) 2 (Qm c.P.dom c.P.T)
  Γ₁_mem : ∀ i, MemLp (uncurry (c.Γ₁ i)) 2 (Qm c.P.dom c.P.T)
  Γ_eq : ∀ᵐ t ∂tm c.P.T, ∀ η, C1c univ η → ∫ x, c.P.σΓ t x * η x ∂c.P.dom.surface =
    pF c.P.dom (c.Γ₀ t) (fun i => c.Γ₁ i t) η fun i => partialDeriv i η
  r₁_pos : 0 < c.r₁
  r₂_lt : c.r₂ < 1
  r_le : c.r₁ ≤ c.r₂
  z₀_mem : ∀ᵐ x ∂om c.P.dom, c.P.z₀ x ∈ Icc c.r₁ c.r₂
  lo : ∀ᵐ y ∂Qm c.P.dom c.P.T, ∀ φ e, 0 ≤ c.P.ι y.1 y.2 - c.P.Ψ (y.2, φ, e) - bπ c.P c.r₁
  hi : ∀ᵐ y ∂Qm c.P.dom c.P.T, ∀ φ e, c.P.ι y.1 y.2 - c.P.Ψ (y.2, φ, e) - bπ c.P c.r₂ ≤ 0
  sep : ∀ s, c.P.IsWeakSolution c.χ s →
    ∀ᵐ y ∂Qm c.P.dom c.P.T, s.z y.1 y.2 ∈ Icc c.r₁ c.r₂
  du₀ : ∀ α, Approx c.P.dom c.P.dom.carrier (fun x => c.P.u₀ x α) (c.Du₀ α)
  Mb0 : 0 ≤ c.Mb
  Mb_le : ∀ a b i j k l, |c.P.B a b i j k l| ≤ c.Mb
  Bf0 : 0 ≤ c.Bf
  f_mem : ∀ α, MemLp (uncurry fun t x => c.P.f t x α) 2 (Qm c.P.dom c.P.T)
  f_le : ∀ᵐ t ∂tm c.P.T, ∑ α, n2 (om c.P.dom) (fun x => c.P.f t x α) ≤ c.Bf

/-- truncated source of the density equation, plus the density -/
private noncomputable def gφ (c : Ctx d) (a : State d) (t : ℝ) (x : E d) : ℝ :=
  c.P.source (pr 0 c.P.N (a.φ t x)) (max (a.σ t x) 0) (a.z t x) (c.χ.1 t x) + pr 0 c.P.N (a.φ t x)

/-- truncated source of the lactate equation, plus the lactate -/
private noncomputable def gσ (c : Ctx d) (a : State d) (t : ℝ) (x : E d) : ℝ :=
  c.χ.2 t x * c.P.S (a.φ t x) (a.z t x) - c.P.uptake (a.φ t x) (max (a.σ t x) 0) (a.z t x) + a.σ t x

/-- truncated source of the damage equation, plus the damage -/
private noncomputable def gz (c : Ctx d) (a b : State d) (t : ℝ) (x : E d) : ℝ :=
  c.P.ι t x - c.P.Ψ (x, a.φ t x, strain b.Du t x) - bπ c.P (pr c.r₁ c.r₂ (a.z t x)) +
    pr c.r₁ c.r₂ (a.z t x)

/-- admissible input of a step -/
private structure Inp (c : Ctx d) (a : State d) : Prop where
  φ_mem : MemLp (uncurry a.φ) 2 (Qm c.P.dom c.P.T)
  σ_mem : MemLp (uncurry a.σ) 2 (Qm c.P.dom c.P.T)
  z_mem : MemLp (uncurry a.z) 2 (Qm c.P.dom c.P.T)
  φ_D : ∀ i, c.P.dom.IsSliceDeriv c.P.T i a.φ (a.Dφ i)
  σ_D : ∀ i, c.P.dom.IsSliceDeriv c.P.T i a.σ (a.Dσ i)
  z_D : ∀ i, c.P.dom.IsSliceDeriv c.P.T i a.z (a.Dz i)

/-- `b` solves the four linear problems, with coefficients and sources from `a` and the damage
source also using the newly computed displacement gradient `b.Du`. -/
private structure Step (c : Ctx d) (a b : State d) : Prop where
  φ : SSol c.P.dom c.P.T c.P.φ₀ (gφ c a) b.φ b.φt b.Dφ
  σ : PSol c.P.dom c.P.T 1 c.N c.P.σ₀ (fun t x => gσ c a t x + c.Γ₀ t x) c.Γ₁ b.σ b.Dσ
  z : SSol c.P.dom c.P.T c.P.z₀ (gz c a b) b.z b.zt b.Dz
  disp : Disp c.P.dom c.P.T c.P.A c.Mb c.Bf (nA c.P.dom c.Du₀)
    (fun α i k l t x => c.P.B (a.φ t x) (a.z t x) α i k l) (fun α t x => c.P.f t x α)
    (fun α x => c.P.u₀ x α) c.Du₀ (fun α t x => b.w t x α) b.Dw
  u_eq : ∀ t ∈ Icc 0 c.P.T, ∀ α, (fun x => b.u t x α) =ᵐ[om c.P.dom]
    fun x => c.P.u₀ x α + ∫ r in Ioc 0 t, b.w r x α
  Du_eq : ∀ᵐ t ∂tm c.P.T, ∀ α i, b.Du α i t =ᵐ[om c.P.dom]
    fun x => c.Du₀ α i x + ∫ r in Ioc 0 t, b.Dw α i r x
  Du_mem : ∀ α i, MemLp (uncurry (b.Du α i)) 2 (Qm c.P.dom c.P.T)

/-- first-order bounds of a state -/
private structure R1 (c : Ctx d) (C : ℝ) (a : State d) : Prop where
  Dφ : ∀ i, n2 (Qm c.P.dom c.P.T) (uncurry (a.Dφ i)) ≤ C
  Dσ : ∀ i, n2 (Qm c.P.dom c.P.T) (uncurry (a.Dσ i)) ≤ C
  Dz : ∀ i, n2 (Qm c.P.dom c.P.T) (uncurry (a.Dz i)) ≤ C
  φh : ∀ h, 0 < h → h < c.P.T → n2 (Qm c.P.dom (c.P.T - h))
    (uncurry fun t x => a.φ (t + h) x - a.φ t x) ≤ h * C
  zh : ∀ h, 0 < h → h < c.P.T → n2 (Qm c.P.dom (c.P.T - h))
    (uncurry fun t x => a.z (t + h) x - a.z t x) ≤ h * C

/-- slicewise `L⁴` bounds of the gradients of the density and the damage -/
private def G4 (c : Ctx d) (C : ℝ) (a : State d) : Prop :=
  ∀ᵐ t ∂tm c.P.T, ∀ i, (MemLp (fun x => a.Dφ i t x ^ 2) 2 (om c.P.dom) ∧
    n2 (om c.P.dom) (fun x => a.Dφ i t x ^ 2) ≤ C) ∧
    MemLp (fun x => a.Dz i t x ^ 2) 2 (om c.P.dom) ∧ n2 (om c.P.dom) (fun x => a.Dz i t x ^ 2) ≤ C

/-- slicewise `L⁴` bound of the displacement gradient -/
private def U4 (c : Ctx d) (C : ℝ) (b : State d) : Prop :=
  ∀ᵐ t ∂tm c.P.T, ∀ α i, MemLp (fun x => b.Du α i t x ^ 2) 2 (om c.P.dom) ∧
    n2 (om c.P.dom) (fun x => b.Du α i t x ^ 2) ≤ C

/-- squared `H¹(Ω)` norm of the difference of two slices -/
private noncomputable def e1 (D : C2Domain d) (y y' : ℝ → E d → ℝ) (Dy Dy' : Fin d → ℝ → E d → ℝ)
    (t : ℝ) : ℝ := n2 (om D) (fun x => y t x - y' t x) ^ 2 +
  ∑ i, n2 (om D) (fun x => Dy i t x - Dy' i t x) ^ 2

/-- weighted squared distance in `L²(0,T;H¹)` of two states -/
private noncomputable def dst (c : Ctx d) (l : ℝ) (a a' : State d) : ℝ :=
  ∫ t in Ioo 0 c.P.T, Real.exp (-(l * t)) * (e1 c.P.dom a.φ a'.φ a.Dφ a'.Dφ t +
    e1 c.P.dom a.σ a'.σ a.Dσ a'.Dσ t + e1 c.P.dom a.z a'.z a.Dz a'.Dz t)

end StepPart

/-! ### The boundary functional is bounded by the surface measure

The layer measures have a limit that is carried by the boundary. A ball of radius `r` has
measure at most `C r ^ (d - 1)` for it, so the mass distribution principle bounds it by the
surface measure. -/

section SurfaceUpperPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- A continuous function is integrable for a finite measure carried by a compact set. -/
private lemma xa_integrable {m : Measure (E d)} [IsFiniteMeasure m] {K : Set (E d)}
    (hK : IsCompact K)
    (h0 : m Kᶜ = 0) {f : E d → ℝ} (hf : Continuous f) : Integrable f m := by
  have h : m.restrict K = m := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact h0)
  rw [← h]
  exact hf.continuousOn.integrableOn_compact hK

/-- A continuous function agrees on a compact set with a bounded continuous function. -/
private lemma xa_clip {K : Set (E d)} (hK : IsCompact K) {f : E d → ℝ} (hf : Continuous f) :
    ∃ g : BoundedContinuousFunction (E d) ℝ, ∀ x ∈ K, g x = f x := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-|M|) (min (f x) |M|)) (by fun_prop) |M| fun x => ?_, fun x hx => ?_⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg M]) (min_le_right _ _)⟩
  · have h := (hM x hx).trans (le_abs_self M)
    rw [Real.norm_eq_abs, abs_le] at h
    change max (-|M|) (min (f x) |M|) = f x
    rw [min_eq_left h.2, max_eq_right h.1]

/-- Signed integrals against the layer measures. -/
private lemma xa_layM_integral {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    (hN0 : ∀ x ∈ D.carrier, 0 ≤ dotρ D N x) (f : E d → ℝ) (n : ℕ) :
    ∫ x, f x ∂layM D N n = ∫ x in D.carrier, lay D (n + 1) x * dotρ D N x * f x := by
  have hc : Continuous fun x => lay D (n + 1) x * dotρ D N x :=
    (lay_cont D (n + 1)).mul (dotρ_cont D hN)
  rw [layM, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun D.isOpen.measurableSet fun x hx => ?_
  change (ENNReal.ofReal _).toReal • f x = _
  rw [ENNReal.toReal_ofReal (mul_nonneg (lay_nonneg _ _) (hN0 x hx)), smul_eq_mul]

/-- The divergence functional is integration against a finite measure. -/
private lemma xa_meas {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    (hN0 : ∀ x ∈ D.carrier, 0 ≤ dotρ D N x) :
    ∃ m : Measure (E d), IsFiniteMeasure m ∧ m (closure D.carrier)ᶜ = 0 ∧
      ∀ η : E d → ℝ, ContDiff ℝ 1 η → ∫ x, η x ∂m = ∫ x in D.carrier, divF N η x := by
  have hK := D.isBounded.isCompact_closure
  have hmass (n : ℕ) : layM D N n univ =
      ENNReal.ofReal (∫ x in D.carrier, lay D (n + 1) x * dotρ D N x * 1) := by
    rw [← sm_lintegral hN hN0 (f := fun _ => 1) continuous_const (fun _ => zero_le_one) n]
    simp
  obtain ⟨M, hM⟩ := (layer_limit (D := D) hN (F := fun _ => 1) contDiff_const).bddAbove_range
  have hM' (n : ℕ) : layM D N n univ ≤ (M.toNNReal : ℝ≥0∞) := by
    rw [hmass]; exact ENNReal.ofReal_le_ofReal (hM ⟨n, rfl⟩)
  have hfin (n : ℕ) : IsFiniteMeasure (layM D N n) := ⟨(hM' n).trans_lt ENNReal.coe_lt_top⟩
  have hKc (n : ℕ) : layM D N n (closure D.carrier)ᶜ = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply hK.isClosed.isOpen_compl.measurableSet]
    convert measure_empty (μ := (volume : Measure (E d)))
    ext x; simpa using fun h h' => h (subset_closure h')
  let P (n : ℕ) : FiniteMeasure (E d) := ⟨layM D N n, hfin n⟩
  have hS := isCompact_setOfPred_finiteMeasure_le_of_isCompact M.toNNReal hK
  obtain ⟨m, hm, hlim⟩ := hS.ultrafilter_le_nhds ((hyperfilter ℕ).map P) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    refine univ_mem' fun n => ⟨?_, ?_⟩
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]; exact hM' n
    · rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; exact hKc n)
  have hmK : (m : Measure (E d)) (closure D.carrier)ᶜ = 0 := by
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hm.2]; rfl
  refine ⟨m, inferInstance, hmK, fun η hη => ?_⟩
  obtain ⟨g, hg⟩ := xa_clip hK hη.continuous
  have h1 : Tendsto (fun n => ∫ x, g x ∂layM D N n) (hyperfilter ℕ) (𝓝 (∫ x, g x ∂m)) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (show Tendsto P (hyperfilter ℕ) (𝓝 m) from hlim) g
  have h2 {ν : Measure (E d)} (hν : ν (closure D.carrier)ᶜ = 0) :
      ∫ x, g x ∂ν = ∫ x, η x ∂ν := by
    refine integral_congr_ae ?_
    have : ∀ᵐ x ∂ν, x ∈ closure D.carrier := by rw [ae_iff]; exact hν
    filter_upwards [this] with x hx using hg x hx
  simp_rw [h2 (hKc _), h2 hmK, xa_layM_integral hN hN0] at h1
  exact tendsto_nhds_unique h1 ((layer_limit hN hη).mono_left Nat.hyperfilter_le_atTop)

/-- The representing measure is carried by the boundary. -/
private lemma xa_front {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i)) {m : Measure (E d)}
    [IsFiniteMeasure m] (hm : m (closure D.carrier)ᶜ = 0)
    (h : ∀ η : E d → ℝ, ContDiff ℝ 1 η → ∫ x, η x ∂m = ∫ x in D.carrier, divF N η x) :
    m (frontier D.carrier)ᶜ = 0 := by
  have hρ := rho_C1 D
  have h0 : ∫ x, D.ρ x * D.ρ x ∂m = 0 := by
    rw [h _ (hρ.mul hρ), ← integral_div_tangent (D := D) (X := fun i x => D.ρ x * N i x)
      (fun i => hρ.mul (hN i)) (dotρ_cont D hN) (fun x _ => ?_) hρ]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      rw [divF, divF]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_mul hρ hρ, pd_mul hρ (hN i)]; ring
    · rw [dotρ, dotρ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
    (xa_integrable D.isBounded.isCompact_closure hm (hρ.continuous.mul hρ.continuous))] at h0
  have h1 : ∀ᵐ x ∂m, x ∈ closure D.carrier := by rw [ae_iff]; exact hm
  have h2 : ∀ᵐ x ∂m, x ∈ frontier D.carrier := by
    filter_upwards [h0, h1] with x hx hx'
    rw [D.isOpen.frontier_eq]
    refine ⟨hx', fun hx2 => ?_⟩
    rw [D.carrier_eq] at hx2
    exact (ne_of_lt hx2) (mul_self_eq_zero.mp hx)
  rw [ae_iff] at h2
  exact h2

/-- The cutoff `θ (|x - y|² / r² - 3)`: one on the ball of radius `r`, zero off radius `2 r`. -/
private noncomputable def xa_bump (y : E d) (r : ℝ) (x : E d) : ℝ := θ (‖x - y‖ ^ 2 / r ^ 2 - 3)

/-- The cutoff is `C¹`. -/
private lemma xa_bump_C1 (y : E d) (r : ℝ) : ContDiff ℝ 1 (xa_bump y r) :=
  θ_smooth.comp ((((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _).sub contDiff_const)

/-- The cutoff is one on the ball of radius `r`. -/
private lemma xa_bump_one {y : E d} {r : ℝ} (hr : 0 < r) {x : E d} (hx : ‖x - y‖ ≤ r) :
    xa_bump y r x = 1 := by
  refine θ_one ?_
  have : ‖x - y‖ ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; gcongr
  linarith

/-- Off the ball of radius `2 r` the profile argument is larger than `-1`. -/
private lemma xa_far {y : E d} {r : ℝ} (hr : 0 < r) {x : E d} (hx : 2 * r < ‖x - y‖) :
    -1 < ‖x - y‖ ^ 2 / r ^ 2 - 3 := by
  have : 4 < ‖x - y‖ ^ 2 / r ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [norm_nonneg (x - y)]
  linarith

/-- Partial derivatives of the cutoff. -/
private lemma xa_bump_pd (y : E d) (r : ℝ) (i : Fin d) (x : E d) : partialDeriv i (xa_bump y r) x =
    deriv θ (‖x - y‖ ^ 2 / r ^ 2 - 3) * (2 * (x i - y i) / r ^ 2) := by
  have h1 : HasFDerivAt (fun x : E d => ‖x - y‖ ^ 2) (2 • innerSL ℝ (x - y)) x := by
    exact ((hasFDerivAt_id x).sub_const y).norm_sq
  have h2 : HasFDerivAt (fun x : E d => ‖x - y‖ ^ 2 / r ^ 2 - 3)
      ((r ^ 2)⁻¹ • (2 • innerSL ℝ (x - y))) x := by
    simp only [div_eq_inv_mul]
    exact (h1.const_mul (r ^ 2)⁻¹).sub_const 3
  have h3 := ((θ_smooth.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x h2).fderiv
  change fderiv ℝ (θ ∘ fun x => ‖x - y‖ ^ 2 / r ^ 2 - 3) x _ = _
  rw [h3]
  simp only [smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    EuclideanSpace.inner_single_right, PiLp.sub_apply, one_mul, conj_trivial]
  ring

/-- Pointwise bound of the divergence for the cutoff. -/
private lemma xa_div_le {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i)) :
    ∃ A, 0 ≤ A ∧ ∀ y r, 0 < r → r ≤ 1 → ∀ x ∈ D.carrier, divF N (xa_bump y r) x ≤
      (Metric.closedBall y (2 * r)).indicator (fun _ => A / r) x := by
  obtain ⟨C₀, hC₀, hC⟩ := θ'_bound
  have hK := D.isBounded.isCompact_closure
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (f := fun x => ∑ i, |N i x|)
    (continuous_finsetSum _ fun i _ => (hN i).continuous.abs).continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (f := fun x => ∑ i, |partialDeriv i (N i) x|)
    (continuous_finsetSum _ fun i _ => (pd_cont (hN i) i).abs).continuousOn
  refine ⟨4 * C₀ * |B₁| + |B₂|, by positivity, fun y r hr hr1 x hx => ?_⟩
  by_cases hxy : ‖x - y‖ ≤ 2 * r
  · rw [indicator_of_mem (by rwa [mem_closedBall_iff_norm])]
    have hpd (i : Fin d) : |partialDeriv i (xa_bump y r) x| ≤ 4 * C₀ / r := by
      have h1 : |x i - y i| ≤ 2 * r := (PiLp.norm_apply_le (x - y) i).trans hxy
      rw [xa_bump_pd, abs_mul]
      have h2 : |2 * (x i - y i) / r ^ 2| ≤ 4 / r := ?_
      · exact (mul_le_mul (hC _) h2 (abs_nonneg _) hC₀).trans_eq (by ring)
      rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < r ^ 2 by positivity), abs_two,
        div_le_div_iff₀ (by positivity) hr]
      nlinarith
    have h1 := (le_abs_self _).trans ((hB₁ x (subset_closure hx)).trans (le_abs_self _))
    have h2 := (le_abs_self _).trans ((hB₂ x (subset_closure hx)).trans (le_abs_self _))
    have hr' : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
    calc divF N (xa_bump y r) x
        ≤ ∑ i, (4 * C₀ / r * |N i x| + |partialDeriv i (N i) x|) := by
          refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
          · refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hpd i) (abs_nonneg _)
          · refine (le_abs_self _).trans ?_
            rw [abs_mul, xa_bump, abs_of_nonneg (θ_nonneg _)]
            exact mul_le_of_le_one_left (abs_nonneg _) (θ_le_one _)
      _ = 4 * C₀ / r * (∑ i, |N i x|) + ∑ i, |partialDeriv i (N i) x| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 4 * C₀ / r * |B₁| + |B₂| * (1 / r) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (h2.trans (le_mul_of_one_le_right (abs_nonneg _) hr'))
      _ = _ := by ring
  · rw [indicator_of_notMem (by rwa [mem_closedBall_iff_norm])]
    have h1 := xa_far hr (not_le.mp hxy)
    refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
    rw [xa_bump_pd, θ'_eq_zero_of_gt h1, xa_bump, θ_zero h1.le]; ring

/-- The divergence functional of the cutoff has the size of a boundary ball. -/
private lemma xa_ball (hd : 2 ≤ d) {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i)) :
    ∃ C, 0 < C ∧ ∀ y r, 0 < r → r ≤ 1 →
      ∫ x in D.carrier, divF N (xa_bump y r) x ≤ C * r ^ (d - 1) := by
  obtain ⟨A, hA, h⟩ := xa_div_le (D := D) hN
  set v := (volume : Measure (E d)).real (Metric.ball 0 1)
  refine ⟨A * 2 ^ d * v + 1, by positivity, fun y r hr hr1 => ?_⟩
  have hi : Integrable ((Metric.closedBall y (2 * r)).indicator fun _ : E d => A / r) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  calc ∫ x in D.carrier, divF N (xa_bump y r) x
      ≤ ∫ x in D.carrier, (Metric.closedBall y (2 * r)).indicator (fun _ => A / r) x :=
        setIntegral_mono_on ((cont_memLp D (divF_cont hN (xa_bump_C1 y r))).integrable
          (by norm_num)) hi.integrableOn D.isOpen.measurableSet (h y r hr hr1)
    _ ≤ ∫ x, (Metric.closedBall y (2 * r)).indicator (fun _ => A / r) x :=
        setIntegral_le_integral hi
          (.of_forall fun x => indicator_nonneg (fun _ _ => by positivity) x)
    _ = A * 2 ^ (k + 1) * v * r ^ k := by
        rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
          Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
          smul_eq_mul, mul_pow, pow_succ r]
        field_simp
        exact mul_comm _ _
    _ ≤ _ := by
        rw [Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The representing measure is dominated by the Hausdorff measure. -/
private lemma xa_haus (hd : 2 ≤ d) {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    {m : Measure (E d)}
    [IsFiniteMeasure m] (hm : m (closure D.carrier)ᶜ = 0)
    (h : ∀ η : E d → ℝ, ContDiff ℝ 1 η → ∫ x, η x ∂m = ∫ x in D.carrier, divF N η x) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ s, m s ≤ c * Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) s := by
  obtain ⟨C, hC, hb⟩ := xa_ball (D := D) hd hN
  have hfr := xa_front hN hm h
  lift C to ℝ≥0 using hC.le
  have hC' : C ≠ 0 := by rintro rfl; simp at hC
  have hball (y : E d) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      m (Metric.closedBall y r) ≤ ENNReal.ofReal (C * r ^ (d - 1)) := by
    have hη := xa_bump_C1 y r
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hb y r hr hr1))
    rw [← h _ hη, ofReal_integral_eq_lintegral_ofReal
      (xa_integrable D.isBounded.isCompact_closure hm hη.continuous)
      (.of_forall fun _ => θ_nonneg _), ← lintegral_indicator_one
      Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.closedBall y r
    · rw [indicator_of_mem hx, xa_bump_one hr (mem_closedBall_iff_norm.mp hx)]; simp
    · rw [indicator_of_notMem hx]; exact zero_le
  refine ⟨C, hC', fun s => ?_⟩
  have key : (C : ℝ≥0∞)⁻¹ • m ≤ Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) := by
    refine Measure.le_hausdorffMeasure _ _ 1 one_pos fun s hs => ?_
    rw [smul_apply, smul_eq_mul, ENNReal.rpow_natCast,
      ENNReal.inv_mul_le_iff (by simpa using hC') ENNReal.coe_ne_top]
    rcases (s ∩ frontier D.carrier).eq_empty_or_nonempty with h0 | ⟨y, hys, -⟩
    · have h3 : s ⊆ (frontier D.carrier)ᶜ :=
        (disjoint_iff_inter_eq_empty.mpr h0).subset_compl_right
      exact (measure_mono h3).trans (hfr.le.trans zero_le)
    have hst : Metric.ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
    have hd1 : Metric.diam s ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hs)
    have hbd : Bornology.IsBounded s := Metric.isBounded_iff_ediam_ne_top.mpr hst
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * (max (Metric.diam s) ε) ^ (d - 1)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (C * (max (Metric.diam s) 0) ^ (d - 1)))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ((ENNReal.continuous_ofReal.comp ?_).tendsto 0)
      fun_prop
    have h1 : m s ≤ ENNReal.ofReal (C * (max (Metric.diam s) 0) ^ (d - 1)) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with ε hε
      refine le_trans (measure_mono fun x hx => ?_)
        (hball y _ (lt_max_of_lt_right hε.1) (max_le hd1 hε.2))
      exact (Metric.dist_le_diam_of_mem hbd hx hys).trans (le_max_left _ _)
    refine h1.trans_eq ?_
    rw [max_eq_left Metric.diam_nonneg, ENNReal.ofReal_mul (NNReal.coe_nonneg C),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow Metric.diam_nonneg, Metric.diam,
      ENNReal.ofReal_toReal hst]
  have h2 := key s
  rwa [smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff (by simpa using hC')
    ENNReal.coe_ne_top] at h2

/-- The representing measure is dominated by the surface measure. -/
private lemma xa_surface (hd : 2 ≤ d) {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    {m : Measure (E d)} [IsFiniteMeasure m] (hm : m (closure D.carrier)ᶜ = 0)
    (h : ∀ η : E d → ℝ, ContDiff ℝ 1 η → ∫ x, η x ∂m = ∫ x in D.carrier, divF N η x) :
    ∃ c : ℝ≥0, m ≤ c • D.surface := by
  obtain ⟨c, -, hc⟩ := xa_haus hd hN hm h
  have hfr := xa_front hN hm h
  have hw : volume (Metric.ball (0 : E (d - 1)) 1) / 2 ^ (d - 1) ≠ ⊤ :=
    ENNReal.div_ne_top measure_ball_lt_top.ne (by simp)
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ≥0∞) =
      volume (Metric.ball (0 : E (d - 1)) 1) / 2 ^ (d - 1) := ⟨_, ENNReal.coe_toNNReal hw⟩
  have hw0 : w ≠ 0 := by
    rw [← ENNReal.coe_ne_zero, hw]
    exact ENNReal.div_ne_zero.mpr ⟨(Metric.measure_ball_pos _ _ one_pos).ne', by simp⟩
  refine ⟨c * w⁻¹, fun s => ?_⟩
  have h1 : m s ≤ m (s ∩ frontier D.carrier) := by
    refine (measure_le_inter_add_sdiff m s (frontier D.carrier)).trans ?_
    rw [measure_mono_null (fun x (hx : x ∈ s \ _) => hx.2) hfr, add_zero]
  refine h1.trans ((hc _).trans_eq ?_)
  rw [C2Domain.surface, ← hw, smul_apply, smul_apply,
    Measure.restrict_apply' (sm_K_compact D).measurableSet, smul_eq_mul, ENNReal.smul_def,
    smul_eq_mul, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel_right₀ hw0]

/-- The boundary functional is controlled by the surface measure. -/
private lemma xa_ge (hd : 2 ≤ d) [IsFiniteMeasure D.surface] {N : Fin d → E d → ℝ}
    (hN : ∀ i, ContDiff ℝ 1 (N i)) (hN0 : ∀ x ∈ D.carrier, 0 ≤ dotρ D N x) :
    ∃ C, 0 ≤ C ∧ ∀ η : E d → ℝ, ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
      ∫ x in D.carrier, divF N η x ≤ C * ∫ x, η x ∂D.surface := by
  obtain ⟨m, _, hmK, hm⟩ := xa_meas hN hN0
  obtain ⟨c, hc⟩ := xa_surface hd hN hmK hm
  refine ⟨c, c.2, fun η hη hη0 => ?_⟩
  have hs : D.surface (frontier D.carrier)ᶜ = 0 := by
    rw [C2Domain.surface, smul_apply,
      Measure.restrict_apply (sm_K_compact D).isClosed.isOpen_compl.measurableSet]
    simp
  have hi : Integrable η (c • D.surface) :=
    (xa_integrable (sm_K_compact D) hs hη.continuous).smul_measure_nnreal
  rw [← hm η hη]
  refine (integral_mono_measure hc (.of_forall hη0) hi).trans_eq ?_
  rw [integral_smul_nnreal_measure]; rfl

/-- **Existence of a normal field with two-sided boundary comparison.** -/
private lemma exists_NF (D : C2Domain d) (hd : 2 ≤ d) : ∃ N cS, NF D N cS := by
  obtain ⟨N, hN, hN0, hN1, hone⟩ := sg_field D
  obtain ⟨hfin, C, hC0, hC⟩ := surface_le hd hN hN0 hN1
  obtain ⟨C', hC0', hC'⟩ := xa_ge hd hN hN0
  refine ⟨N, max C C', hfin, hN, hN0, hone, hC0.trans (le_max_left _ _), fun η hη h0 => ?_,
    fun η hη h0 => ?_⟩
  · exact (hC η hη h0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_div_nonneg hN hN0 hη fun x _ => h0 x))
  · exact (hC' η hη h0).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (integral_nonneg h0))

end SurfaceUpperPart

/-! ### The embedding of `H¹(Ω)` into `L⁴(Ω)`

An inward cone at every point of `Ω` bounds a function by averages of its gradient, and a
fractional integration estimate bounds these averages in `L⁴`, for `d ≤ 3`. -/

section SobolevFourPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- Cauchy–Schwarz against the constant function, for lower integrals. -/
private lemma xe_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : Measurable f) : (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq μ .two_two hf.aemeasurable
    (aemeasurable_const (b := 1))) 2
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast] at h
  simpa [mul_comm] using h

/-- Translated and scaled average over a set. -/
private lemma xe_avg {f : E d → ℝ≥0∞} (hf : Measurable f) (B : Set (E d)) {s : ℝ} (hs : 0 < s)
    (x : E d) : (∫⁻ w in B, f (x + s • w)) ^ 2 ≤ volume B * ∫⁻ w in B, f (x + s • w) ^ 2 ∧
      ∫⁻ w in B, f (x + s • w) ^ 2 ≤ .ofReal (s ^ d)⁻¹ * ∫⁻ y, f y ^ 2 := by
  refine ⟨by simpa using xe_sq_le (μ := volume.restrict B) (f := fun w => f (x + s • w)) (by
    fun_prop), (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)⟩
  have h := Measure.map_addHaar_smul (volume : Measure (E d)) hs.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h
  rw [← lintegral_add_left_eq_self (f · ^ 2) x, ← smul_eq_mul, ← lintegral_smul_measure, ← h,
    lintegral_map (by fun_prop) (by fun_prop)]

/-- The fractional integration estimate `L² → L⁴` in dimension at most three. -/
private lemma xe_young (hd : d ≤ 3) {f : E d → ℝ≥0∞} (hf : Measurable f) (B : Set (E d)) :
    ∫⁻ x, (∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ w in B, .ofReal (4 * r ^ 3) * f (x + r ^ 4 • w)) ^ 4 ≤
      256 * volume B ^ 3 * (∫⁻ x, f x ^ 2) ^ 2 := by
  set I := ∫⁻ x, f x ^ 2
  have h x : ∀ r ∈ Ioo (0 : ℝ) 1, (∫⁻ w in B, .ofReal (4 * r ^ 3) * f (x + r ^ 4 • w)) ^ 4 ≤
      256 * (volume B ^ 2 * I) * ∫⁻ w in B, f (x + r ^ 4 • w) ^ 2 := fun r ⟨h0, h1⟩ => by
    obtain ⟨a, b⟩ := xe_avg hf B (pow_pos h0 4) x
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    set g := ∫⁻ w in B, f (x + r ^ 4 • w)
    set J := ∫⁻ w in B, f (x + r ^ 4 • w) ^ 2
    calc (.ofReal (4 * r ^ 3) * g) ^ 4 = .ofReal (4 * r ^ 3) ^ 4 * (g ^ 2 * g ^ 2) := by ring
      _ ≤ .ofReal (4 * r ^ 3) ^ 4 *
          (volume B * (.ofReal ((r ^ 4) ^ d)⁻¹ * I) * (volume B * J)) := by
        gcongr; exact a.trans (by gcongr)
      _ = .ofReal (4 * r ^ 3) ^ 4 * .ofReal ((r ^ 4) ^ d)⁻¹ * (volume B ^ 2 * I) * J := by ring
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_le_ofNat, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith [pow_le_pow_of_le_one (by positivity) (pow_le_one₀ h0.le h1.le (n := 4)) hd]
  calc _ ≤ ∫⁻ x, 256 * (volume B ^ 2 * I) * ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ w in B,
        f (x + r ^ 4 • w) ^ 2 := lintegral_mono fun x => by
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo (h x))
          have e {k : ℝ → ℝ≥0∞} (hk : Measurable k) := xe_sq_le (μ := volume.restrict (Ioo 0 1)) hk
          simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
            one_mul] at e
          have m : Measurable fun r : ℝ => ∫⁻ w in B, .ofReal (4 * r ^ 3) * f (x + r ^ 4 • w) := by
            fun_prop
          simpa only [← pow_mul] using (pow_le_pow_left' (e m) 2).trans (e (m.pow_const 2))
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
      have k (r : ℝ) : ∫⁻ x, ∫⁻ w in B, f (x + r ^ 4 • w) ^ 2 = I * volume B := by
        rw [lintegral_lintegral_swap (by fun_prop)]
        simp [lintegral_add_right_eq_self (f · ^ 2), I]
      simp only [k, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one]
      ring

/-- The operator norm of the derivative is the Euclidean norm of the gradient. -/
private lemma xe_fderiv (ψ : E d → ℝ) (y : E d) :
    ‖fderiv ℝ ψ y‖ₑ ^ 2 = ∑ i, ‖partialDeriv i ψ y‖ₑ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq ((InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ ψ y))
  have k i : (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ ψ y) i = partialDeriv i ψ y := by
    rw [partialDeriv, ← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
    simp
  simp only [k, LinearIsometryEquiv.norm_map] at h
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h]
  exact ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _

/-- The fundamental theorem of calculus along a ray inside the domain. -/
private lemma xe_ray {Ω : Set (E d)} {ψ : E d → ℝ} (h1 : ContDiff ℝ 1 ψ) {x w : E d} {L : ℝ}
    (hL : ‖w‖ ≤ L) (hx : ∀ r ∈ Ioc (0 : ℝ) 1, x + r • w ∈ Ω) :
    ‖ψ x‖ₑ ≤ Ω.indicator (‖ψ ·‖ₑ) (x + w) + .ofReal L * ∫⁻ r in Ioo (0 : ℝ) 1,
      .ofReal (4 * r ^ 3) * Ω.indicator (‖fderiv ℝ ψ ·‖ₑ) (x + r ^ 4 • w) := by
  have hc := h1.continuous_fderiv one_ne_zero
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun r : ℝ => ψ (x + r ^ 4 • w))
    (f' := fun r => fderiv ℝ ψ (x + r ^ 4 • w) ((4 * r ^ 3) • w))
    (fun r _ => (h1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
      (by simpa using ((hasDerivAt_pow 4 r).smul_const w).const_add x))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at hF
  have h := hx 1 (by simp)
  simp only [one_pow, one_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
    add_zero] at hF h
  rw [indicator_of_mem h, ← sub_sub_self (ψ _) (ψ x), ← hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_Ioo_eq_restrict_Ioc]
  refine eNorm_sub_le.trans (add_le_add le_rfl ((eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_mono' measurableSet_Ioc fun r hr => ?_)))
  have := hr.1
  rw [indicator_of_mem (hx _ ⟨pow_pos hr.1 4, pow_le_one₀ hr.1.le hr.2⟩), map_smul, eNorm_smul,
    mul_left_comm, Real.eNorm_of_nonneg (by positivity), mul_comm (ENNReal.ofReal L)]
  gcongr
  refine (ContinuousLinearMap.le_opENorm _ w).trans ?_
  rw [← ofReal_norm w]
  gcongr

/-- The cone estimate on a patch. -/
private lemma xe_patch (hd : d ≤ 3) {Ω P : Set (E d)} (hΩ : MeasurableSet Ω) (hP : MeasurableSet P)
    (hv : volume P ≠ ⊤) {a : E d} {c : ℝ} (hc : 0 < c)
    (hx : ∀ x ∈ P, ∀ w ∈ Metric.ball a c, ∀ r ∈ Ioc (0 : ℝ) 1, x + r • w ∈ Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ψ : E d → ℝ, ContDiff ℝ 1 ψ → ∫⁻ x in P, ‖ψ x‖ₑ ^ 4 ≤
      C * ((∫⁻ x in Ω, ‖ψ x‖ₑ ^ 2) + ∫⁻ x in Ω, ‖fderiv ℝ ψ x‖ₑ ^ 2) ^ 2 := by
  set B := Metric.ball a c
  set V := volume B
  have hV : V ≠ 0 := (Metric.measure_ball_pos _ _ hc).ne'
  have hV' : V ≠ ⊤ := measure_ball_lt_top.ne
  set L := ENNReal.ofReal (‖a‖ + c)
  refine ⟨(V ^ 4)⁻¹ * (8 * (V ^ 2 * volume P) + 8 * (L ^ 4 * (256 * V ^ 3))),
    ENNReal.mul_ne_top (by simp [hV]) (by finiteness), fun ψ h1 => ?_⟩
  have hi (h : E d → ℝ≥0∞) : ∫⁻ x in Ω, h x ^ 2 = ∫⁻ x, Ω.indicator h x ^ 2 := by
    rw [← lintegral_indicator hΩ]
    congr with x
    by_cases h : x ∈ Ω <;> simp [h]
  rw [hi, hi]
  have hg : Measurable (Ω.indicator (‖ψ ·‖ₑ)) := h1.continuous.measurable.eNorm.indicator hΩ
  have hf : Measurable (Ω.indicator (‖fderiv ℝ ψ ·‖ₑ)) :=
    (h1.continuous_fderiv one_ne_zero).measurable.eNorm.indicator hΩ
  set g := Ω.indicator (‖ψ ·‖ₑ)
  set f := Ω.indicator (‖fderiv ℝ ψ ·‖ₑ)
  set G := ∫⁻ x, g x ^ 2
  set F := ∫⁻ x, f x ^ 2
  let K (x : E d) := ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ w in B, .ofReal (4 * r ^ 3) * f (x + r ^ 4 • w)
  have hp : ∀ x ∈ P, V ^ 4 * ‖ψ x‖ₑ ^ 4 ≤ 8 * ((V * G) ^ 2 + L ^ 4 * K x ^ 4) := fun x hxP => by
    have e1 : V * ‖ψ x‖ₑ ≤ (∫⁻ w in B, g (x + w)) + L * K x := by
      rw [show K x = _ from lintegral_lintegral_swap (by fun_prop),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (by fun_prop),
        mul_comm, ← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_ball fun w hw =>
        xe_ray h1 (norm_lt_of_mem_ball hw).le (hx x hxP w hw)
    obtain ⟨a, b⟩ := xe_avg hg B one_pos x
    have e2 := pow_le_pow_left' (a.trans (mul_le_mul_right b _)) 2
    have e3 := ENNReal.rpow_add_le_mul_rpow_add_rpow (∫⁻ w in B, g (x + w)) (L * K x) (p := 4)
      (by norm_num)
    norm_num [← pow_mul] at e2 e3
    rw [← mul_pow, ← mul_pow]
    exact (pow_le_pow_left' e1 4).trans (e3.trans (by gcongr))
  rw [mul_assoc, ← ENNReal.mul_le_iff_le_inv (by simp [hV]) (by finiteness),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine (setLIntegral_mono' hP hp).trans ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ (by finiteness)]
  calc _ ≤ 8 * ((V * G) ^ 2 * volume P + L ^ 4 * (256 * V ^ 3 * F ^ 2)) := by
        gcongr; exact (setLIntegral_le_lintegral _ _).trans (xe_young hd hf B)
    _ = 8 * (V ^ 2 * volume P) * G ^ 2 + 8 * (L ^ 4 * (256 * V ^ 3)) * F ^ 2 := by ring
    _ ≤ _ := by rw [add_mul]; gcongr <;> simp

/-- The squared `L²` norm as a lower integral. -/
private lemma xe_n2 {f : E d → ℝ} (hf : MemLp f 2 (om D)) :
    ∫⁻ x in D.carrier, ‖f x‖ₑ ^ 2 = .ofReal (n2 (om D) f ^ 2) := by
  rw [n2_sq hf, ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (.of_forall fun _ => sq_nonneg _)]
  simp [← ofReal_norm, ← ENNReal.ofReal_pow]

/-- The `L⁴` estimate for `C¹` functions, as a lower integral. -/
private lemma xe_smooth (D : C2Domain d) (hd : d ≤ 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ψ : E d → ℝ, ContDiff ℝ 1 ψ → ∫⁻ x in D.carrier, ‖ψ x‖ₑ ^ 4 ≤
      C * ((∫⁻ x in D.carrier, ‖ψ x‖ₑ ^ 2) + ∫⁻ x in D.carrier, ‖fderiv ℝ ψ x‖ₑ ^ 2) ^ 2 := by
  obtain ⟨I, ρ, a, c, hI, h⟩ :=
    MathlibExt.Analysis.PDE.WeakMollification.finite_cone_cover (isBoundedLipschitzDomain_of_C2 D)
  have hO := D.isOpen.measurableSet
  have hp e (he : e ∈ I) := xe_patch hd hO (hO.inter (measurableSet_ball (x := e.1) (ε := ρ e)))
    ((measure_mono inter_subset_left).trans_lt D.isBounded.measure_lt_top).ne (h e he).2.1
    fun x hx => (h e he).2.2 x ⟨subset_closure hx.1, hx.2⟩
  choose! C hC h using hp
  refine ⟨∑ e ∈ I, C e, ENNReal.sum_ne_top.2 hC, fun ψ hψ => ?_⟩
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun e he => h e he ψ hψ)
  refine (lintegral_mono_set (t := ⋃ e : I, D.carrier ∩ Metric.ball e.1.1 (ρ e)) fun x hx =>
    ?_).trans ((lintegral_iUnion_le _ _).trans ?_)
  · obtain ⟨e, he, hb⟩ := mem_iUnion₂.1 (hI (subset_closure hx))
    exact mem_iUnion.2 ⟨⟨e, he⟩, hx, hb⟩
  · rw [tsum_fintype, Finset.sum_coe_sort I fun e =>
      ∫⁻ x in D.carrier ∩ Metric.ball e.1 (ρ e), ‖ψ x‖ₑ ^ 4]

/-- The real form of the `L⁴` estimate for `C¹` functions. -/
private lemma xe_real (D : C2Domain d) (hd : d ≤ 3) : ∃ C, 0 ≤ C ∧ ∀ ψ : E d → ℝ, C1c univ ψ →
    n2 (om D) (fun x => ψ x ^ 2) ≤
      C * (n2 (om D) ψ ^ 2 + ∑ i, n2 (om D) (partialDeriv i ψ) ^ 2) := by
  obtain ⟨C, hC, h⟩ := xe_smooth D hd
  refine ⟨√C.toReal, Real.sqrt_nonneg _, fun ψ hψ => ?_⟩
  have h1 := h ψ hψ.smooth
  have h3 := xe_n2 (f := (ψ · ^ 2)) (cont_memLp D (hψ.smooth.continuous.pow 2))
  simp only [eNorm_pow, ← pow_mul] at h3
  simp only [xe_fderiv] at h1
  rw [lintegral_finsetSum' _ fun i _ => ((hψ.memLp_pd i _).aestronglyMeasurable.eNorm.pow_const 2),
    Finset.sum_congr rfl fun i _ => xe_n2 (hψ.memLp_pd i _),
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, xe_n2 (hψ.memLp _),
    ← ENNReal.ofReal_add (by positivity) (by positivity), h3] at h1
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h2
  exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]) (by positivity)

/-- `H¹(Ω)` embeds into `L⁴(Ω)` in dimensions two and three. -/
private lemma h1_L4 (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C, 0 ≤ C ∧ ∀ u Du, H1 D u Du →
    MemLp (fun x => u x ^ 2) 2 (om D) ∧
      n2 (om D) (fun x => u x ^ 2) ≤ C * (n2 (om D) u ^ 2 + ∑ i, n2 (om D) (Du i) ^ 2) := by
  obtain ⟨C, hC, h⟩ := xe_real D (by omega)
  refine ⟨C, hC, fun u Du hu => ?_⟩
  obtain ⟨η, h1, h2, h3⟩ := hu.approx
  obtain ⟨φ, hφ, hae⟩ := h2.exists_ae
  have hl := (((h2.n2.pow 2).add (tendsto_finsetSum Finset.univ fun i _ =>
    (h3 i).n2.pow 2)).const_mul C).comp hφ.tendsto_atTop
  set A := C * (n2 (om D) u ^ 2 + ∑ i, n2 (om D) (Du i) ^ 2)
  have key (ε : ℝ) (hε : 0 < ε) : MemLp (fun x => u x ^ 2) 2 (om D) ∧
      n2 (om D) (fun x => u x ^ 2) ≤ A + ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually_le_const (lt_add_of_pos_right _ hε))
    exact n2_le_of_ae_tendsto (f := fun k x => η (φ (k + N)) x ^ 2)
      (fun k => cont_memLp D ((h1 _).smooth.continuous.pow 2))
      (fun k => (h _ (h1 _)).trans (hN _ (Nat.le_add_left _ _)))
      (hae.mono fun x hx => ((tendsto_add_atTop_iff_nat N).2 hx).pow 2)
  exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun ε hε => (key ε hε).2⟩

end SobolevFourPart

/-! ### Existence of the displacement

Picard iteration for the velocity with bounded measurable coefficients, and the difference of
two displacements with different coefficients. -/

section DisplacementExistencePart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- arrays of square integrable functions -/
private def xf_M (D : C2Domain d) (T : ℝ) (P : Fin d → Fin d → ℝ → E d → ℝ) : Prop :=
  ∀ α i, MemLp (uncurry (P α i)) 2 (Qm D T)

/-- the bounded coefficients -/
private def xf_B (D : C2Domain d) (T M : ℝ) (b : Fin d → Fin d → Fin d → Fin d → ℝ → E d → ℝ) :
    Prop :=
  ∀ α i k l, AEStronglyMeasurable (uncurry (b α i k l)) (Qm D T) ∧
    ∀ᵐ y ∂Qm D T, |b α i k l y.1 y.2| ≤ M

/-- the primitive -/
private noncomputable def xf_U (V : Fin d → Fin d → E d → ℝ) (P : Fin d → Fin d → ℝ → E d → ℝ)
    (t : ℝ)
    (α i : Fin d) (x : E d) : ℝ := V α i x + ∫ s in Ioc 0 t, P α i s x

/-- one Picard step -/
private def xf_S (D : C2Domain d) (T : ℝ) (a : Fin d → Fin d → Fin d → Fin d → ℝ)
    (b : Fin d → Fin d → Fin d → Fin d → ℝ → E d → ℝ) (f : Fin d → ℝ → E d → ℝ)
    (V : Fin d → Fin d → E d → ℝ) (P : Fin d → Fin d → ℝ → E d → ℝ) (w : Fin d → ℝ → E d → ℝ)
    (Q : Fin d → Fin d → ℝ → E d → ℝ) : Prop :=
  ∀ᵐ t ∂tm T, (∀ α, Approx D D.carrier (w α t) fun i => Q α i t) ∧
    WeakEq D a D.carrier (fun α i => Q α i t) (fun α => f α t) fun α i x =>
      -∑ k, ∑ l, b α i k l t x * xf_U V P t k l x

/-- integrated distance -/
private noncomputable def xf_I (D : C2Domain d) (P P' : Fin d → Fin d → ℝ → E d → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioc 0 t, nA D fun α i x => P α i s x - P' α i s x

/-- the constant of the elliptic estimate -/
private noncomputable def xf_K (d : ℕ) (c₀ Cp : ℝ) : ℝ := d * d / c₀ * (1 + Cp)

variable {a : Fin d → Fin d → Fin d → Fin d → ℝ} {c₀ Cp M : ℝ}
  {b b' : Fin d → Fin d → Fin d → Fin d → ℝ → E d → ℝ} {f w w' : Fin d → ℝ → E d → ℝ}
  {V : Fin d → Fin d → E d → ℝ} {P P' Q Q' : Fin d → Fin d → ℝ → E d → ℝ}

private lemma xf_K0 (h : DirForm D d a D.carrier c₀ Cp) : 0 ≤ xf_K d c₀ Cp := by
  have := h.form.pos
  have := h.Cp_nonneg
  unfold xf_K; positivity

private lemma xf_sub (h : xf_M D T P) (h' : xf_M D T P') :
    xf_M D T fun α i s x => P α i s x - P' α i s x :=
  fun α i => (h α i).sub (h' α i)

private lemma xf_Um (hV : ∀ α i, MemLp (V α i) 2 (om D)) (hP : xf_M D T P) {t : ℝ} (ht : t ≤ T)
    (α i) :
    MemLp (xf_U V P t α i) 2 (om D) := (hV α i).add (n2_integral_le (hP α i) le_rfl ht).1

private lemma xf_Id (hP : xf_M D T P) (hP' : xf_M D T P') {t : ℝ} (ht : t ≤ T) :
    nA D (fun α i x => xf_U V P t α i x - xf_U V P' t α i x) ≤ xf_I D P P' t := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
    n2_congr ?_)) (nA_time_le (xf_sub hP hP') ht)
  have hi {G : ℝ → E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T)) :
      ∀ᵐ x ∂om D, Integrable (fun s => G s x) (volume.restrict (Ioc 0 t)) :=
    ((hG.integrable (by norm_num)).prod_left_ae).mono fun x hx => hx.mono_measure (par_ioc_le ht)
  filter_upwards [hi (hP α i), hi (hP' α i)] with x h1 h2
  rw [integral_sub h1 h2, xf_U, xf_U]; ring

private lemma xf_sl (hM : 0 ≤ M) (hb : xf_B D T M b) : ∀ᵐ t ∂tm T, ∀ P : Fin d → Fin d → E d → ℝ,
    (∀ α i, MemLp (P α i) 2 (om D)) →
    (∀ α i, MemLp (fun x => -∑ k, ∑ l, b α i k l t x * P k l x) 2 (om D)) ∧
      ∀ α i, n2 (om D) (fun x => -∑ k, ∑ l, b α i k l t x * P k l x) ≤ M * nA D P := by
  have h : ∀ᵐ t ∂tm T, ∀ α i k l, AEStronglyMeasurable (b α i k l t) (om D) ∧
      ∀ᵐ x ∂om D, |b α i k l t x| ≤ M := by
    simp only [ae_all_iff]
    exact fun α i k l => (slice_aesm (hb α i k l).1).and (ae_slice (hb α i k l).2)
  exact h.mono fun t h P => stress_bound hM (fun α i k l => (h α i k l).1) fun α i k l =>
    (h α i k l).2

/-- difference of two steps -/
private lemma xf_diff (hF : DirForm D d a D.carrier c₀ Cp) (hM : 0 ≤ M) (hb : xf_B D T M b)
    (hb' : xf_B D T M b') (hf : ∀ α, MemLp (uncurry (f α)) 2 (Qm D T))
    (hV : ∀ α i, MemLp (V α i) 2 (om D)) (hP : xf_M D T P) (hP' : xf_M D T P')
    (h : xf_S D T a b f V P w Q) (h' : xf_S D T a b' f V P' w' Q') {m : ℝ → ℝ}
    (hm : ∀ᵐ t ∂tm T, ∀ α i,
      MemLp (fun x => ∑ k, ∑ l, (b α i k l t x - b' α i k l t x) * xf_U V P' t k l x) 2 (om D) ∧
      n2 (om D) (fun x => ∑ k, ∑ l, (b α i k l t x - b' α i k l t x) * xf_U V P' t k l x) ≤ m t) :
    ∀ᵐ t ∂tm T, nA D (fun α i x => Q α i t x - Q' α i t x) ≤
      xf_K d c₀ Cp * (d * d * (M * xf_I D P P' t + m t)) := by
  filter_upwards [h, h', ae_all_iff.mpr fun α => slice_memLp (hf α), xf_sl hM hb, xf_sl hM hb', hm,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4 h5 h6 ht
  have hU := xf_Um hV hP ht.2.le
  have hU' := xf_Um hV hP' ht.2.le
  have hq := h1.2.sub h2.2 (fun α i => (h1.1 α).h1.memD i) (fun α i => (h2.1 α).h1.memD i) h3 h3
    (h4 _ hU).1 (h5 _ hU').1
  simp only [sub_self] at hq
  refine (hF.bound (fun α => (h1.1 α).sub (h2.1 α)) (fun _ => MemLp.zero')
    (fun α i => ((h4 _ hU).1 α i).sub ((h5 _ hU').1 α i)) hq).trans ?_
  simp only [n2_zero, Finset.sum_const_zero, zero_add]
  refine mul_le_mul_of_nonneg_left (nA_le fun α i => ?_) (xf_K0 hF)
  obtain ⟨s1, s2⟩ := h4 _ fun α i => (hU α i).sub (hU' α i)
  refine le_trans (le_of_eq (congrArg _ (funext fun x => ?_))) ((n2_sub_le (s1 α i)
    (h6 α i).1).trans (add_le_add ((s2 α i).trans (mul_le_mul_of_nonneg_left
      (xf_Id hP hP' ht.2.le) hM)) (h6 α i).2))
  simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]; ring

/-- Grönwall's inequality with a square integrable right-hand side -/
private lemma xf_gron {e m : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (he : Integrable e (tm T))
    (he0 : ∀ t, 0 ≤ e t)
    (hm : Integrable m (tm T)) (hm0 : ∀ t, 0 ≤ m t)
    (h : ∀ᵐ t ∂tm T, e t ≤ C * (m t + ∫ s in Ioc 0 t, e s)) :
    ∀ᵐ t ∂tm T, e t ≤ C * (1 + C * Real.exp (C * T)) * (m t + ∫ s in Ioc 0 t, m s) := by
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t h1 ht
  have hA : IntegrableOn (fun t => ∫ s in Ioc 0 t, e s) (Icc 0 t) :=
    ((intervalIntegral.continuousOn_primitive (by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact he)).mono
        (Icc_subset_Icc_right ht.2.le)).integrableOn_Icc
  have h2 := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral
    (a := C * ∫ s in Ioc 0 t, m s) hC hA (fun r _ => integral_nonneg he0) (fun r hr => by
      have i1 := hm.mono_measure (par_ioc_le (hr.2.trans ht.2.le))
      have i2 := hA.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2))
      rw [intervalIntegral.integral_of_le hr.1]
      refine (integral_mono_ae (he.mono_measure (par_ioc_le (hr.2.trans ht.2.le)))
        ((i1.add i2).const_mul C) (ae_Ioc h (hr.2.trans ht.2.le))).trans ?_
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add i1 i2, mul_add]
      gcongr
      · exact .of_forall hm0
      · exact hm.mono_measure (par_ioc_le ht.2.le)
      · exact hr.2) t ⟨ht.1.le, le_rfl⟩
  have hJ : 0 ≤ ∫ r in Ioc 0 t, m r := integral_nonneg hm0
  have h3 : Real.exp (C * t) ≤ Real.exp (C * T) := by have := ht.2.le; gcongr
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 : 0 ≤ C * C * Real.exp (C * T) * m t := by have := hm0 t; positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 hC, mul_nonneg hC hJ]

/-- difference of two displacements; `m t` bounds the change of stress due to the coefficients -/
private lemma disp_diff {a : Fin d → Fin d → Fin d → Fin d → ℝ} {c₀ Cp : ℝ}
    (hF : DirForm D d a D.carrier c₀ Cp) (hT : 0 < T) {Mb Bf B₀ : ℝ} (hMb : 0 ≤ Mb) :
    ∃ C, 0 ≤ C ∧ ∀ b b' f u₀ Du₀ w w' Dw Dw', Disp D T a Mb Bf B₀ b f u₀ Du₀ w Dw →
      Disp D T a Mb Bf B₀ b' f u₀ Du₀ w' Dw' → ∀ m : ℝ → ℝ, MemLp m 2 (tm T) → (∀ t, 0 ≤ m t) →
      (∀ᵐ t ∂tm T, ∀ α i, MemLp (fun x => ∑ k, ∑ l, (b α i k l t x - b' α i k l t x) *
          (Du₀ k l x + ∫ s in Ioc 0 t, Dw' k l s x)) 2 (om D) ∧
        n2 (om D) (fun x => ∑ k, ∑ l, (b α i k l t x - b' α i k l t x) *
          (Du₀ k l x + ∫ s in Ioc 0 t, Dw' k l s x)) ≤ m t) →
      ∀ᵐ t ∂tm T, (nA D fun α i x => Dw α i t x - Dw' α i t x) ≤
        C * (m t + ∫ s in Ioc 0 t, m s) := by
  have hK := xf_K0 hF
  set C := xf_K d c₀ Cp * (d * d) * (Mb + 1) with e
  have hC : 0 ≤ C := by positivity
  refine ⟨C * (1 + C * Real.exp (C * T)), by have := hT; positivity, ?_⟩
  intro b b' f u₀ Du₀ w w' Dw Dw' h h' m hm hm0 hbd
  refine xf_gron hC ((nA_slice_memLp (xf_sub h.Dw_mem h'.Dw_mem)).integrable (by norm_num))
    (fun t => nA_nonneg _) (hm.integrable (by norm_num)) hm0 ?_
  refine (xf_diff hF hMb (fun α i k l => ⟨h.b_meas α i k l, h.b_bdd α i k l⟩)
    (fun α i k l => ⟨h'.b_meas α i k l, h'.b_bdd α i k l⟩) h.f_mem
    (fun α i => (h.u0_ap α).h1.memD i) h.Dw_mem h'.Dw_mem (h.w_ap.and h.eq) (h'.w_ap.and h'.eq)
    hbd).mono fun t ht => ht.trans ?_
  have hI : 0 ≤ xf_I D Dw Dw' t := integral_nonneg fun s => nA_nonneg _
  rw [← mul_assoc, e, mul_assoc _ (Mb + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change _ ≤ (Mb + 1) * (m t + xf_I D Dw Dw' t)
  nlinarith [mul_nonneg hMb (hm0 t)]

private lemma xf_dist {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : dist (hf.toLp f) (hg.toLp g) = n2 μ fun x => f x - g x := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, ← n2_eq_norm]; rfl

/-- completeness with uniform slice bounds -/
private lemma xf_complete {F : ℕ → ℝ → E d → ℝ} (hF : ∀ n, MemLp (uncurry (F n)) 2 (Qm D T))
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n, ∀ᵐ t ∂tm T, n2 (om D) (fun x => F n t x - F (n + 1) t x) ≤ M / 2 / 2 ^ n) :
    ∃ G : ℝ → E d → ℝ, MemLp (uncurry G) 2 (Qm D T) ∧
      ∀ᵐ t ∂tm T, ∀ n, n2 (om D) (fun x => F n t x - G t x) ≤ M / 2 ^ n := by
  have h1 (n : ℕ) : dist ((hF n).toLp _) ((hF (n + 1)).toLp _) ≤ M * √T / 2 / 2 ^ n := by
    rw [xf_dist]
    refine (n2_le_of_slice_const ((hF n).sub (hF (n + 1))) (by positivity) (h n)).trans
      (le_of_eq ?_)
    ring
  obtain ⟨G', hG'⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two h1)
  let G : ℝ → E d → ℝ := fun t x => G' (t, x)
  have hG : MemLp (uncurry G) 2 (Qm D T) := Lp.memLp G'
  have hGs (n) : MemLp (uncurry fun t x => F n t x - G t x) 2 (Qm D T) := (hF n).sub hG
  have h3 : L2Lim (tm T) (fun n t => n2 (om D) fun x => F n t x - G t x) fun _ => 0 := by
    refine ⟨fun n => n2_slice_memLp (hGs n), MemLp.zero',
      (tendsto_iff_dist_tendsto_zero.mp hG').congr fun n => ?_⟩
    rw [← show hG.toLp _ = G' from Lp.toLp_coeFn _ _, xf_dist]
    simp only [sub_zero]
    exact (n2_slice (hGs n)).symm
  obtain ⟨φ, hφ, h4⟩ := h3.exists_ae
  refine ⟨G, hG, ?_⟩
  filter_upwards [h4, ae_all_iff.mpr fun n => slice_memLp (hF n), slice_memLp hG,
    ae_all_iff.mpr h] with t h5 h6 h7 h8 n
  have h9 (n : ℕ) : dist ((h6 n).toLp _) ((h6 (n + 1)).toLp _) ≤ M / 2 / 2 ^ n := by
    rw [xf_dist]; exact h8 n
  have h12 := dist_le_of_le_geometric_two_of_tendsto h9 (tendsto_nhds_of_cauchySeq_of_subseq
    (cauchySeq_of_le_geometric_two h9) hφ.tendsto_atTop (a := h7.toLp _)
    (tendsto_iff_dist_tendsto_zero.mpr (h5.congr fun n => (xf_dist (h6 _) h7).symm))) n
  rwa [xf_dist] at h12

private lemma xf_int (hP : xf_M D T P) (hP' : xf_M D T P') {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ᵐ t ∂tm T, nA D (fun α i x => P α i t x - P' α i t x) ≤ g t) {t : ℝ} (ht : t ≤ T) :
    xf_I D P P' t ≤ ∫ s in Ioc 0 t, g s :=
  integral_mono_ae (((nA_slice_memLp (xf_sub hP hP')).integrable (by norm_num)).mono_measure
    (par_ioc_le ht)) hg.integrableOn_Ioc (ae_Ioc h ht)

/-- **Existence** of the displacement. -/
private lemma disp_exists {a : Fin d → Fin d → Fin d → Fin d → ℝ} {c₀ Cp : ℝ}
    (hF : DirForm D d a D.carrier c₀ Cp) (hs : ∀ α i β j, a α i β j = a β j α i) (hT : 0 < T)
    {Mb Bf B₀ : ℝ} (hMb : 0 ≤ Mb) {b : Fin d → Fin d → Fin d → Fin d → ℝ → E d → ℝ}
    {f : Fin d → ℝ → E d → ℝ} {u₀ : Fin d → E d → ℝ} {Du₀ : Fin d → Fin d → E d → ℝ}
    (b_meas : ∀ α i k l, AEStronglyMeasurable (uncurry (b α i k l)) (Qm D T))
    (b_bdd : ∀ α i k l, ∀ᵐ y ∂Qm D T, |b α i k l y.1 y.2| ≤ Mb)
    (f_mem : ∀ α, MemLp (uncurry (f α)) 2 (Qm D T))
    (f_bd : ∀ᵐ t ∂tm T, ∑ α, n2 (om D) (f α t) ≤ Bf)
    (u0_ap : ∀ α, Approx D D.carrier (u₀ α) (Du₀ α)) (u0_bd : nA D Du₀ ≤ B₀) :
    ∃ w Dw, Disp D T a Mb Bf B₀ b f u₀ Du₀ w Dw := by
  have hK := xf_K0 hF
  have hV (α i) : MemLp (Du₀ α i) 2 (om D) := (u0_ap α).h1.memD i
  have hb : xf_B D T Mb b := fun α i k l => ⟨b_meas α i k l, b_bdd α i k l⟩
  have hsol (P : Subtype (xf_M D T)) : ∃ w Q, (∀ α, MemLp (uncurry (w α)) 2 (Qm D T)) ∧
      xf_M D T Q ∧ xf_S D T a b f Du₀ P.1 w Q := by
    obtain ⟨V, DV, hV, hVD, hVa, hVe⟩ := hF.exists_sol_time hs f_mem
      (G := fun α i t x => -∑ k, ∑ l, b α i k l t x * xf_U Du₀ P.1 t k l x) fun α i =>
      (memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ =>
        memLp_mul_bdd (b_meas α i k l) (b_bdd α i k l) ((memLp_snd (hV k l)).add
          (memLp_time_integral (P.2 k l)))).neg
    exact ⟨V, DV, hV, fun α i => (sliceDeriv_iff.mp (hVD α i)).2.1, hVa.and hVe⟩
  choose W DW hW hDW hWe using hsol
  let it : ℕ → Subtype (xf_M D T) := fun n =>
    Nat.rec ⟨fun _ _ _ _ => 0, fun _ _ => MemLp.zero'⟩ (fun _ P => ⟨DW P, hDW P⟩) n
  set K : ℝ := xf_K d c₀ Cp * (d * d * Mb) with hKd
  have hK0 : 0 ≤ K := by positivity
  have hstep (P P' : Subtype (xf_M D T)) : ∀ᵐ t ∂tm T,
      nA D (fun α i x => DW P α i t x - DW P' α i t x) ≤ K * xf_I D P.1 P'.1 t :=
    (xf_diff hF hMb hb hb f_mem hV P.2 P'.2 (hWe P) (hWe P') (m := 0) (by simp [n2_zero])).mono
      fun t ht => ht.trans (le_of_eq (by rw [hKd, Pi.zero_apply]; ring))
  set l : ℝ := 2 * (K + 1) with hl
  have hl0 : 0 < l := by have := hT; positivity
  set Y : ℝ := |xf_K d c₀ Cp * (Bf + d * d * (Mb * nA D Du₀))| with hY
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hdec (n : ℕ) : ∀ᵐ t ∂tm T, nA D (fun α i x => (it n).1 α i t x - (it (n + 1)).1 α i t x) ≤
      Y / 2 ^ n * Real.exp (l * t) := by
    induction n with
    | zero =>
      filter_upwards [hWe (it 0), ae_all_iff.mpr fun α => slice_memLp (f_mem α), xf_sl hMb hb,
        f_bd, ae_restrict_mem measurableSet_Ioo] with t h1 h3 h4 h6 ht
      change nA D (fun α i x => 0 - DW (it 0) α i t x) ≤ _
      have e : xf_U Du₀ (it 0).1 t = Du₀ := by
        ext; simp [xf_U, show (it 0).1 = fun _ _ _ _ => 0 from rfl]
      rw [e] at h1
      obtain ⟨s1, s2⟩ := h4 _ hV
      simp only [zero_sub, pow_zero, div_one, nA, n2_neg]
      refine ((hF.bound h1.1 h3 s1 h1.2).trans ((mul_le_mul_of_nonneg_left (add_le_add h6
        (nA_le s2)) hK).trans (le_abs_self _))).trans (le_mul_of_one_le_right hY0
          (Real.one_le_exp (mul_nonneg hl0.le ht.1.le)))
    | succ n ih =>
      filter_upwards [hstep (it n) (it (n + 1)), ae_restrict_mem measurableSet_Ioo] with t h1 ht
      refine h1.trans ((mul_le_mul_of_nonneg_left ((xf_int (it n).2 (it (n + 1)).2 (by fun_prop) ih
        ht.2.le).trans (exp_time_integral (by positivity) hl0 ht.1.le)) hK0).trans ?_)
      have e : K * (Y / 2 ^ n / l * Real.exp (l * t)) =
          K / (K + 1) * (Y / 2 ^ (n + 1) * Real.exp (l * t)) := by
        rw [hl, pow_succ]; field_simp
      rw [e]
      exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  set M : ℝ := 2 * (Y * Real.exp (l * T)) with hM
  have hlim (α i : Fin d) := xf_complete (F := fun n => (it n).1 α i) (fun n => (it n).2 α i)
    (M := M) (by positivity) (fun n => by
      filter_upwards [hdec n, ae_restrict_mem measurableSet_Ioo] with t h1 ht
      refine (n2_le_nA (D := D) (fun α i x => (it n).1 α i t x - (it (n + 1)).1 α i t x)
        α i).trans (h1.trans ?_)
      have e : M / 2 / 2 ^ n = Y / 2 ^ n * Real.exp (l * T) := by rw [hM]; ring
      rw [e]
      have := ht.2.le
      gcongr)
  choose G hG hGl using hlim
  have hGl' : ∀ᵐ t ∂tm T, ∀ n, nA D (fun α i x => (it n).1 α i t x - G α i t x) ≤
      d * d * (M / 2 ^ n) := by
    filter_upwards [ae_all_iff.mpr fun α => ae_all_iff.mpr (hGl α)] with t ht n
    exact nA_le fun α i => ht α i n
  let Q : Subtype (xf_M D T) := ⟨G, hG⟩
  have hm {P} (hP : xf_M D T P) : ∀ᵐ t ∂tm T, ∀ α i, MemLp (P α i t) 2 (om D) :=
    ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => slice_memLp (hP α i)
  have hzero : ∀ᵐ t ∂tm T, nA D (fun α i x => G α i t x - DW Q α i t x) = 0 := by
    filter_upwards [hGl', ae_all_iff.mpr fun n => hstep (it n) Q, hm (hDW Q), hm hG,
      ae_all_iff.mpr fun n => hm (it n).2, ae_restrict_mem measurableSet_Ioo]
      with t h1 h2 h3 h4 h5 ht
    have hb (n : ℕ) : nA D (fun α i x => G α i t x - DW Q α i t x) ≤
        (d * d * M / 2 + K * (t * (d * d * M))) / 2 ^ n := by
      have e1 : (fun (α i : Fin d) (x : E d) => G α i t x - DW Q α i t x) = fun α i x =>
          -((it (n + 1)).1 α i t x - G α i t x) + ((it (n + 1)).1 α i t x - DW Q α i t x) := by
        ext α i x; ring
      rw [e1]
      refine (nA_add_le (fun α i => ((h5 (n + 1) α i).sub (h4 α i)).neg)
        fun α i => (h5 (n + 1) α i).sub (h3 α i)).trans ?_
      have e2 : nA D (fun α i x => -((it (n + 1)).1 α i t x - G α i t x)) ≤
          d * d * (M / 2 ^ (n + 1)) := by
        simpa only [nA, n2_neg] using h1 (n + 1)
      have e3 := xf_int (it n).2 hG continuous_const (hGl'.mono fun s hs => hs n) ht.2.le
      simp only [integral_const, measureReal_restrict_apply_univ, sub_zero,
        Real.volume_real_Ioc_of_le ht.1.le, smul_eq_mul] at e3
      refine (add_le_add e2 ((h2 n).trans (mul_le_mul_of_nonneg_left e3 hK0))).trans (le_of_eq ?_)
      rw [pow_succ]; ring
    exact le_antisymm (ge_of_tendsto' (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))) hb) (nA_nonneg _)
  refine ⟨W Q, DW Q, b_meas, b_bdd, f_mem, f_bd, u0_ap, u0_bd, hW Q, hDW Q,
    (hWe Q).mono fun t h => h.1, ?_⟩
  filter_upwards [hWe Q, ae_restrict_mem measurableSet_Ioo] with t h1 ht η hη
  have h2 := (xf_Id (V := Du₀) hG (hDW Q) ht.2.le).trans_eq
    (integral_eq_zero_of_ae (ae_Ioc hzero ht.2.le))
  have h4 : ∀ᵐ x ∂om D, ∀ α i, xf_U Du₀ G t α i x = xf_U Du₀ (DW Q) t α i x := by
    refine ae_all_iff.mpr fun α => ae_all_iff.mpr fun i => ?_
    exact (ae_eq_zero_of_n2 ((xf_Um hV hG ht.2.le α i).sub (xf_Um hV (hDW Q) ht.2.le α i))
      (le_antisymm ((n2_le_nA _ α i).trans h2) (n2_nonneg _))).mono fun x hx => sub_eq_zero.mp hx
  rw [h1.2 η hη]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [h4] with x hx
  simp only [Q, hx]; rfl

end DisplacementExistencePart

/-! ### Linear parabolic problems with regular data

A projection argument in a Hilbert space solves the problem in a weak form in time. For data
that are primitives in time, the primitive of this solution has a time derivative in `L²(0, T;
H¹)`. -/

section ParabolicRegularPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

section Lions
variable {α ι V : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι] [AddCommGroup V]
  [Module ℝ V]

/-- a linear map into families of `L²` functions -/
private noncomputable def xb_lin (F : V →ₗ[ℝ] (ι → α → ℝ)) (hF : ∀ v q, MemLp (F v q) 2 μ) :
    V →ₗ[ℝ] PiLp 2 fun _ : ι => Lp ℝ 2 μ where
  toFun v := WithLp.toLp 2 fun q => (hF v q).toLp (F v q)
  map_add' v w := PiLp.ext fun q => (MemLp.toLp_congr (hF _ q) ((hF v q).add (hF w q))
    (by simp)).trans (MemLp.toLp_add (hF v q) (hF w q))
  map_smul' c v := PiLp.ext fun q => (MemLp.toLp_congr (hF _ q) ((hF v q).const_smul c)
    (by simp)).trans (MemLp.toLp_const_smul c (hF v q))

private lemma xb_inner {u w : ι → α → ℝ} (hu : ∀ q, MemLp (u q) 2 μ) (hw : ∀ q, MemLp (w q) 2 μ) :
    inner ℝ (WithLp.toLp 2 fun q => (hu q).toLp (u q) : PiLp 2 fun _ : ι => Lp ℝ 2 μ)
      (WithLp.toLp 2 fun q => (hw q).toLp (w q)) = ∫ x, ∑ q, u q x * w q x ∂μ := by
  rw [PiLp.inner_apply, integral_finsetSum _ fun q _ => imul (hu q) (hw q)]
  exact Finset.sum_congr rfl fun q _ => (integral_mul_eq_inner (hu q) (hw q)).symm

/-- Lions' projection lemma in a Hilbert space -/
private lemma xb_lions_abs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (J S : V →ₗ[ℝ] H) (h : ∀ v, inner ℝ (J v) (J v) ≤ inner ℝ (J v) (S v)) (g : H) :
    ∃ u ∈ closure (range J), ∀ v, inner ℝ u (S v) = inner ℝ g (J v) := by
  let K := (LinearMap.range J).topologicalClosure
  have hK : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let R : V →ₗ[ℝ] K := (K.orthogonalProjectionOnto : H →ₗ[ℝ] K) ∘ₗ S
  have hR (u : K) (v : V) : inner ℝ u (R v) = inner ℝ (u : H) (S v) :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u (S v)
  have hb (v : V) : |inner ℝ g (J v)| ≤ ‖g‖ * ‖R v‖ := by
    refine (abs_real_inner_le_norm g (J v)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h1 := h v
    rw [real_inner_self_eq_norm_sq, ← hR ⟨J v, subset_closure ⟨v, rfl⟩⟩ v] at h1
    have h2 := h1.trans (real_inner_le_norm (F := K) _ _)
    change ‖J v‖ ^ 2 ≤ ‖J v‖ * _ at h2
    by_contra! h3
    nlinarith [norm_nonneg (R v)]
  obtain ⟨s, hs⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  have hs' (y) : R (s y) = y := congrArg Subtype.val (LinearMap.congr_fun hs y)
  obtain ⟨f, hf, -⟩ := exists_extension_norm_eq _
    (((innerSL ℝ g : H →ₗ[ℝ] ℝ) ∘ₗ J ∘ₗ s).mkContinuous ‖g‖ fun y =>
      (hb (s y)).trans_eq (by rw [hs']; rfl))
  let u := (InnerProductSpace.toDual ℝ K).symm f
  refine ⟨u, u.2, fun v => ?_⟩
  have h1 := hb (s ⟨R v, v, rfl⟩ - v)
  rw [map_sub, map_sub, hs', sub_self, norm_zero, mul_zero, inner_sub_right] at h1
  rw [← hR, ← sub_eq_zero.mp (abs_nonpos_iff.mp h1)]
  exact InnerProductSpace.toDual_symm_apply.trans (hf ⟨R v, v, rfl⟩)

/-- Lions' projection lemma for families of functions -/
private lemma xb_lions (J S : V →ₗ[ℝ] (ι → α → ℝ)) (hJ : ∀ v q, MemLp (J v q) 2 μ)
    (hS : ∀ v q, MemLp (S v q) 2 μ)
    (h : ∀ v, 0 ≤ ∫ x, ((∑ q, J v q x * S v q x) - ∑ q, J v q x * J v q x) ∂μ)
    {g : ι → α → ℝ} (hg : ∀ q, MemLp (g q) 2 μ) :
    ∃ u : ι → α → ℝ, (∀ q, MemLp (u q) 2 μ) ∧
      (∀ v, ∫ x, ((∑ q, u q x * S v q x) - ∑ q, g q x * J v q x) ∂μ = 0) ∧
      ∃ w : ℕ → V, ∀ q, L2Lim μ (fun k => J (w k) q) (u q) := by
  have hi {a b : ι → α → ℝ} (ha : ∀ q, MemLp (a q) 2 μ) (hb : ∀ q, MemLp (b q) 2 μ) :=
    integrable_finsetSum Finset.univ fun q _ => imul (ha q) (hb q)
  obtain ⟨u, hu, hu'⟩ := xb_lions_abs (xb_lin J hJ) (xb_lin S hS) (fun v => by
    have h1 := h v
    rw [integral_sub (hi (hJ v) (hS v)) (hi (hJ v) (hJ v)), sub_nonneg] at h1
    exact (xb_inner (hJ v) (hJ v)).trans_le (h1.trans_eq (xb_inner (hJ v) (hS v)).symm))
    (WithLp.toLp 2 fun q => (hg q).toLp (g q))
  have hm (q : ι) : MemLp (u q : α → ℝ) 2 μ := Lp.memLp _
  have hue : u = WithLp.toLp 2 fun q => (hm q).toLp (u q) :=
    PiLp.ext fun q => (Lp.toLp_coeFn (u q) (hm q)).symm
  refine ⟨fun q => u q, hm, fun v => ?_, ?_⟩
  · rw [integral_sub (hi hm (hS v)) (hi hg (hJ v)), ← xb_inner hm (hS v), ← xb_inner hg (hJ v),
      ← hue, sub_eq_zero]
    exact hu' v
  · obtain ⟨s, hs, hl⟩ := mem_closure_iff_seq_limit.mp hu
    choose w hw using hs
    refine ⟨w, fun q => ⟨fun k => hJ _ q, hm q, squeeze_zero (fun _ => n2_nonneg _) (fun k => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hl)⟩⟩
    refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le (s k - u) q)
    rw [← hw k]
    exact (n2_eq_norm ((hJ (w k) q).sub (hm q))).trans (congrArg _
      ((MemLp.toLp_sub (hJ (w k) q) (hm q)).trans (congrArg _ (Lp.toLp_coeFn _ _))))
end Lions

/-- the integrated equation from the weak one, in one variable -/
private lemma xb_ode (hT : 0 < T) {f g : ℝ → ℝ} (hf : Integrable f (tm T))
    (hg : Integrable g (tm T))
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → θ T = 0 →
      ∫ t in Ioo 0 T, (g t * θ t - f t * deriv θ t) = 0) :
    ∀ᵐ t ∂tm T, f t + ∫ r in Ioc 0 t, g r = 0 := by
  have hgi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg
  let G (s : ℝ) := ∫ r in (0 : ℝ)..s, g r
  have hGa : AbsolutelyContinuousOnInterval G 0 T :=
    hgi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hGi : Integrable G (tm T) := (hGa.continuousOn.integrableOn_compact isCompact_uIcc).mono_set
    (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self)
  have key : ∀ᵐ t, t ∈ Ioo 0 T → f t + G t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn (hf.add hGi)) fun α hα hc hs => ?_
    have ha := hα.continuous
    let θ (t : ℝ) := ∫ r in T..t, α r
    have hd (t : ℝ) : HasDerivAt θ (α t) t := intervalIntegral.integral_hasDerivAt_right
      (ha.intervalIntegrable _ _) (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
    have hθc := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have hd' : deriv θ = α := funext fun t => (hd t).deriv
    have hθT : θ T = 0 := intervalIntegral.integral_same
    have hθa : AbsolutelyContinuousOnInterval θ 0 T := (ha.intervalIntegrable 0
      T).absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc
    have h1 := hGa.integral_deriv_mul_eq_sub hθa
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, hθT, mul_zero,
      show G 0 = 0 from intervalIntegral.integral_same, zero_mul, sub_zero, hd'] at h1
    have h3 := h θ (contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, hd' ▸ ha⟩) hθT
    rw [hd'] at h3
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous ha
    have i {k : ℝ → ℝ} (hk : Integrable k (tm T)) : Integrable (fun t => k t * α t) (tm T) :=
      hk.mul_bdd (c := C) ha.aestronglyMeasurable (.of_forall hC)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => ht (hs h'), zero_smul]]
    have i1 : Integrable (fun t => g t * θ t - f t * α t) (tm T) := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hθc.continuousOn
      exact (hg.mul_bdd (c := B) hθc.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono
        fun t ht => hB t (Ioo_subset_Icc_self ht))).sub (i hf)
    have h4 : ∫ t in Ioo 0 T, ((f t * α t + G t * α t) + (g t * θ t - f t * α t)) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) h1
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae hgi.ae_hasDerivAt_integral] with s hs hd
      rw [(hd (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self hs) 0 left_mem_uIcc :
        HasDerivAt G (g s) s).deriv]
      ring
    have h5 := (integral_add ((i hf).add (i hGi)) i1).symm.trans h4
    rw [h3, add_zero] at h5
    exact (integral_congr_ae (.of_forall fun t => by
      simp only [smul_eq_mul, Pi.add_apply]; ring)).trans h5
  rw [tm, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [key] with t ht hm
  rw [← intervalIntegral.integral_of_le hm.1.le]
  exact ht hm

private lemma xb_pF {F₀ η : E d → ℝ} {F₁ Dη : Fin d → E d → ℝ} (h0 : MemLp F₀ 2 (om D))
    (h1 : ∀ i, MemLp (F₁ i) 2 (om D)) (hη : MemLp η 2 (om D)) (hD : ∀ i, MemLp (Dη i) 2 (om D)) :
    pF D F₀ F₁ η Dη =
      (∫ x in D.carrier, F₀ x * η x) + ∑ i, ∫ x in D.carrier, F₁ i x * Dη i x := by
  rw [pF, integral_add (imul h0 hη) (integrable_finsetSum _ fun i _ => imul (h1 i) (hD i)),
    integral_finsetSum _ fun i _ => imul (h1 i) (hD i)]

/-- a countable family of test functions that decides functionals on `H¹` -/
private lemma xb_dense (D : C2Domain d) : ∃ e : ℕ → E d → ℝ, (∀ n, C1c univ (e n)) ∧
    ∀ F₀ F₁, MemLp F₀ 2 (om D) → (∀ i, MemLp (F₁ i) 2 (om D)) →
      (∀ n, pF D F₀ F₁ (e n) (fun i => partialDeriv i (e n)) = 0) →
      ∀ η Dη, H1 D η Dη → pF D F₀ F₁ η Dη = 0 := by
  let W := {η : E d → ℝ // C1c univ η}
  let Φ (η : W) : Lp ℝ 2 (om D) × (Fin d → Lp ℝ 2 (om D)) :=
    ((η.2.memLp _).toLp _, fun i => (η.2.memLp_pd i _).toLp _)
  have : Nonempty (range Φ) := ⟨⟨_, ⟨⟨fun _ => 0, contDiff_const, HasCompactSupport.zero,
    subset_univ _⟩, rfl⟩⟩⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 2 (om D)) := inferInstance
  choose e he using fun n => (TopologicalSpace.denseSeq (range Φ) n).2
  refine ⟨fun n => (e n).1, fun n => (e n).2, fun F₀ F₁ h0 h1 hz η Dη hη => ?_⟩
  let L (p : Lp ℝ 2 (om D) × (Fin d → Lp ℝ 2 (om D))) : ℝ :=
    inner ℝ (h0.toLp F₀) p.1 + ∑ i, inner ℝ ((h1 i).toLp (F₁ i)) (p.2 i)
  have hLe (ξ : W) : L (Φ ξ) = pF D F₀ F₁ ξ.1 fun i => partialDeriv i ξ.1 := by
    simp only [xb_pF h0 h1 (ξ.2.memLp _) fun i => ξ.2.memLp_pd i _, L, Φ,
      integral_mul_eq_inner h0 (ξ.2.memLp _),
      fun i => integral_mul_eq_inner (h1 i) (ξ.2.memLp_pd i _)]
  have hall : (fun p : range Φ => L p) = fun _ => 0 :=
    (TopologicalSpace.denseRange_denseSeq _).equalizer (by fun_prop) continuous_const
      (funext fun n => by simp only [Function.comp, ← he n, hLe, hz n])
  obtain ⟨ξ, hξ, l0, l1⟩ := hη.approx
  rw [xb_pF h0 h1 hη.mem hη.memD]
  refine tendsto_nhds_unique (((L2Lim.const h0).integral_mul l0).add (tendsto_finsetSum _
    fun i _ => (L2Lim.const (h1 i)).integral_mul (l1 i))) (tendsto_const_nhds.congr fun k => ?_)
  rw [← congrFun hall ⟨Φ ⟨ξ k, hξ k⟩, _, rfl⟩, hLe,
    xb_pF h0 h1 ((hξ k).memLp _) fun i => (hξ k).memLp_pd i _]

/-- zeroth-order coefficient of the form -/
private noncomputable def xb_c0 (κ : ℝ) (N : Fin d → E d → ℝ) (u : ℝ) (Du : Fin d → ℝ) (x : E d) :
    ℝ :=
  u + κ * ∑ i, (N i x * Du i + u * partialDeriv i (N i) x)

/-- first-order coefficients of the form -/
private def xb_c1 (κ : ℝ) (N : Fin d → E d → ℝ) (u : ℝ) (Du : Fin d → ℝ) (i : Fin d) (x : E d) :
    ℝ :=
  Du i + κ * (N i x * u)

private lemma xb_c_eq (κ : ℝ) (N : Fin d → E d → ℝ) (u v : E d → ℝ) (Du Dv : Fin d → E d → ℝ)
    (x : E d) :
    xb_c0 κ N (u x) (fun i => Du i x) x * v x +
        ∑ i, xb_c1 κ N (u x) (fun i => Du i x) i x * Dv i x =
      (∑ i, Du i x * Dv i x) + u x * v x + κ * bI N u Du v Dv x := by
  simp only [xb_c0, xb_c1, bI, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
    mul_add]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring

section Mem
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → E d} {κ : ℝ}
  {N : Fin d → E d → ℝ} {u : α → ℝ} {Du : Fin d → α → ℝ}

/-- composition with `X` maps continuous functions to bounded measurable ones -/
private def xb_Bd (μ : Measure α) (X : α → E d) : Prop := ∀ f : E d → ℝ, Continuous f →
  AEStronglyMeasurable (fun y => f (X y)) μ ∧ ∃ C, ∀ᵐ y ∂μ, |f (X y)| ≤ C

private lemma xb_c0_mem (hX : xb_Bd μ X) (hN : ∀ i, ContDiff ℝ 1 (N i)) (hu : MemLp u 2 μ)
    (hD : ∀ i, MemLp (Du i) 2 μ) :
    MemLp (fun y => xb_c0 κ N (u y) (fun i => Du i y) (X y)) 2 μ := by
  have h (i : Fin d) : MemLp (fun y =>
      N i (X y) * Du i y + u y * partialDeriv i (N i) (X y)) 2 μ := by
    refine MemLp.add ?_ ?_
    · obtain ⟨h1, C, h2⟩ := hX _ (hN i).continuous
      exact memLp_mul_bdd h1 h2 (hD i)
    · obtain ⟨h1, C, h2⟩ := hX _ (pd_cont (hN i) i)
      exact (memLp_mul_bdd h1 h2 hu).ae_eq (.of_forall fun y => mul_comm _ _)
  exact hu.add ((memLp_finsetSum Finset.univ fun i _ => h i).const_mul κ)

private lemma xb_c1_mem (hX : xb_Bd μ X) (hN : ∀ i, ContDiff ℝ 1 (N i)) (hu : MemLp u 2 μ)
    (hD : ∀ i, MemLp (Du i) 2 μ) (i : Fin d) :
    MemLp (fun y => xb_c1 κ N (u y) (fun i => Du i y) i (X y)) 2 μ := by
  obtain ⟨h1, C, h2⟩ := hX _ (hN i).continuous
  exact (hD i).add ((memLp_mul_bdd h1 h2 hu).const_mul κ)
end Mem

private lemma xb_Bd_Q (D : C2Domain d) (T : ℝ) : xb_Bd (Qm D T) fun y => y.2 := fun f hf => by
  obtain ⟨C, _, h⟩ := cont_bdd D hf
  exact ⟨(hf.comp continuous_snd).aestronglyMeasurable, C,
    Measure.quasiMeasurePreserving_snd.ae h⟩

/-- coefficient matrix of the form -/
private noncomputable def xb_M (κ : ℝ) (N : Fin d → E d → ℝ) (x : E d) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℝ
  | none, none => 1 + κ * ∑ i, partialDeriv i (N i) x
  | none, some i => κ * N i x
  | some i, none => κ * N i x
  | some i, some j => if i = j then 1 else 0

private lemma xb_symm (κ : ℝ) (N : Fin d → E d → ℝ) (x : E d) (a b : Option (Fin d) → ℝ) :
    ∑ q, a q * (xb_M κ N x).mulVec b q = ∑ q, (xb_M κ N x).mulVec a q * b q := by
  have h : (xb_M κ N x).transpose = xb_M κ N x := by
    ext q r; cases q <;> cases r <;> simp [xb_M, eq_comm]
  refine (Matrix.dotProduct_mulVec a _ b).trans ?_
  rw [← Matrix.mulVec_transpose, h]; rfl

private lemma xb_eq (κ : ℝ) (N : Fin d → E d → ℝ) (u v : E d → ℝ) (Du Dv : Fin d → E d → ℝ)
    (x : E d) :
    ∑ q, (xb_M κ N x).mulVec (fun q => q.elim (u x) fun i => Du i x) q *
      q.elim (v x) (fun i => Dv i x) =
      (∑ i, Du i x * Dv i x) + u x * v x + κ * bI N u Du v Dv x := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, xb_M, bI, Option.elim, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_mul, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_add_distrib, mul_add]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring

private lemma xb_M_cont (κ : ℝ) {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i)) (q r) :
    Continuous fun x => xb_M κ N x q r := by
  have h (i : Fin d) := (hN i).continuous
  have h' (i : Fin d) := pd_cont (hN i) i
  cases q <;> cases r <;> simp only [xb_M] <;> fun_prop

/-- `C¹` tests on space-time vanishing at the final time -/
private def xb_Ts (d : ℕ) (T : ℝ) : Submodule ℝ (ℝ × E d → ℝ) where
  carrier := {ψ | ContDiff ℝ 1 ψ ∧ ∀ x, ψ (T, x) = 0}
  add_mem' h h' := ⟨h.1.add h'.1, fun x => by simp [h.2 x, h'.2 x]⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl⟩
  smul_mem' c _ h := ⟨contDiff_const.mul h.1, fun x => by simp [h.2 x]⟩

private lemma xb_sx {ψ : ℝ × E d → ℝ} (h : ContDiff ℝ 1 ψ) (t : ℝ) : ContDiff ℝ 1 fun x => ψ
    (t, x) :=
  h.comp (contDiff_const.prodMk contDiff_id)

private lemma xb_pd {ψ : ℝ × E d → ℝ} (h : ContDiff ℝ 1 ψ) (i : Fin d) (t : ℝ) (x : E d) :
    partialDeriv i (fun x => ψ (t, x)) x = fderiv ℝ ψ (t, x) (0, EuclideanSpace.single i 1) :=
  congrArg (fun L => L (EuclideanSpace.single i 1)) ((h.differentiable one_ne_zero
    (t, x)).hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv

private lemma xb_dt {ψ : ℝ × E d → ℝ} (h : ContDiff ℝ 1 ψ) (t : ℝ) (x : E d) :
    HasDerivAt (fun s => ψ (s, x)) (fderiv ℝ ψ (t, x) (1, 0)) t :=
  (h.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma xb_bdd (D : C2Domain d) (T : ℝ) {F : ℝ × E d → ℝ} (hF : Continuous F) :
    ∃ C, ∀ᵐ y ∂Qm D T, ‖F y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod D.isBounded.isCompact_closure).exists_bound_of_continuousOn
    (hF.continuousOn (s := Icc 0 T ×ˢ closure D.carrier))
  refine ⟨C, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem D.isOpen.measurableSet)] with y h1 h2
  exact hC y ⟨Ioo_subset_Icc_self h1, subset_closure h2⟩

private lemma xb_mem (D : C2Domain d) (T : ℝ) {F : ℝ × E d → ℝ} (hF : Continuous F) :
    MemLp F 2 (Qm D T) :=
  (xb_bdd D T hF).elim fun C h => MemLp.of_bound hF.aestronglyMeasurable C h

/-- values and gradient of a test -/
private noncomputable def xb_J (d : ℕ) (T : ℝ) : xb_Ts d T →ₗ[ℝ]
    (Option (Fin d) → ℝ × E d → ℝ) where
  toFun ψ q y := q.elim (ψ.1 y) fun i => fderiv ℝ ψ.1 y (0, EuclideanSpace.single i 1)
  map_add' ψ ξ := by
    funext q y
    rcases q with _ | i
    · rfl
    · exact congrArg (fun L => L (0, EuclideanSpace.single i 1)) (fderiv_add
        (ψ.2.1.differentiable one_ne_zero y) (ξ.2.1.differentiable one_ne_zero y))
  map_smul' c ψ := by
    funext q y
    rcases q with _ | i
    · rfl
    · exact congrArg (fun L => L (0, EuclideanSpace.single i 1)) (fderiv_const_smul
        (ψ.2.1.differentiable one_ne_zero y) c)

/-- the adjoint operator applied to a test -/
private noncomputable def xb_S (κ : ℝ) (N : Fin d → E d → ℝ) (T : ℝ) :
    xb_Ts d T →ₗ[ℝ] (Option (Fin d) → ℝ × E d → ℝ) where
  toFun ψ q y := (xb_M κ N y.2).mulVec (fun r => xb_J d T ψ r y) q -
    q.elim (fderiv ℝ ψ.1 y (1, 0)) fun _ => 0
  map_add' ψ ξ := by
    funext q y
    have h : (fun r => xb_J d T (ψ + ξ) r y) =
      (fun r => xb_J d T ψ r y) + fun r => xb_J d T ξ r y := by rw [map_add]; rfl
    have h' := fderiv_add (ψ.2.1.differentiable one_ne_zero y)
      (ξ.2.1.differentiable one_ne_zero y)
    simp only [h, Matrix.mulVec_add]
    cases q <;> simp [h']; ring
  map_smul' c ψ := by
    funext q y
    have h : (fun r => xb_J d T (c • ψ) r y) = c • fun r => xb_J d T ψ r y := by rw [map_smul]; rfl
    have h' := fderiv_const_smul (ψ.2.1.differentiable one_ne_zero y) c
    simp only [h, Matrix.mulVec_smul]
    cases q <;> simp [h']; ring

private lemma xb_J_cont (ψ : xb_Ts d T) (q) : Continuous (xb_J d T ψ q) := by
  cases q
  exacts [ψ.2.1.continuous, (ψ.2.1.continuous_fderiv one_ne_zero).clm_apply continuous_const]

private lemma xb_S_cont (κ : ℝ) {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i))
    (ψ : xb_Ts d T) (q) :
    Continuous (xb_S κ N T ψ q) := by
  refine Continuous.sub (f := fun y => ∑ r, xb_M κ N y.2 q r * xb_J d T ψ r y)
    (continuous_finsetSum _ fun r _ => ((xb_M_cont κ hN q r).comp continuous_snd).mul
      (xb_J_cont ψ r)) ?_
  cases q
  exacts [(ψ.2.1.continuous_fderiv one_ne_zero).clm_apply continuous_const, continuous_const]

/-- coercivity of the adjoint operator -/
private lemma xb_coercive {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hκ : 0 ≤ κ)
    (hT : 0 < T)
    (ψ : xb_Ts d T) : 0 ≤ ∫ y, ((∑ q, xb_J d T ψ q y * xb_S κ N T ψ q y) -
      ∑ q, xb_J d T ψ q y * xb_J d T ψ q y) ∂Qm D T := by
  have hψ := ψ.2.1
  let A (y : ℝ × E d) : ℝ := -(ψ.1 y * fderiv ℝ ψ.1 y (1, 0))
  let B (y : ℝ × E d) : ℝ := κ * divF N (fun x => ψ.1 (y.1, x) * ψ.1 (y.1, x)) y.2
  have hA : Continuous A :=
    (hψ.continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).neg
  have e : (fun y => (∑ q, xb_J d T ψ q y * xb_S κ N T ψ q y) -
      ∑ q, xb_J d T ψ q y * xb_J d T ψ q y) = fun y => A y + B y := by
    funext y
    let u (x : E d) := ψ.1 (y.1, x)
    have hu : ContDiff ℝ 1 u := xb_sx hψ y.1
    have h := xb_eq κ N u u (fun i => partialDeriv i u) (fun i => partialDeriv i u) y.2
    have h1 : bI N u (fun i => partialDeriv i u) u (fun i => partialDeriv i u) y.2 =
        divF N (fun x => u x * u x) y.2 := by
      simp only [divF, bI, pd_mul hu hu]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 := xb_symm κ N y.2 (fun q => xb_J d T ψ q y) fun q => xb_J d T ψ q y
    have h3 (q) : xb_J d T ψ q y = q.elim (u y.2) fun i => partialDeriv i u y.2 := by
      cases q
      exacts [rfl, (xb_pd hψ _ _ _).symm]
    simp only [xb_S, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, Finset.sum_sub_distrib, h2]
    simp only [h3, h, h1]
    simp only [Fintype.sum_option, Option.elim, mul_zero, Finset.sum_const_zero, A, B, u]
    ring
  have iA := (xb_mem D T hA).integrable one_le_two
  have hB : Continuous fun y => A y + B y := by
    rw [← e]
    exact (continuous_finsetSum _ fun q _ => (xb_J_cont ψ q).mul (xb_S_cont κ hN.c1 ψ q)).sub
      (continuous_finsetSum _ fun q _ => (xb_J_cont ψ q).mul (xb_J_cont ψ q))
  have iB : Integrable B (Qm D T) := (((xb_mem D T hB).integrable one_le_two).sub iA).congr
    (.of_forall fun y => add_sub_cancel_left _ _)
  rw [e, integral_add iA iB, integral_prod_symm _ iA, integral_prod _ iB]
  refine add_nonneg (integral_nonneg fun x => ?_) (integral_nonneg fun t => ?_)
  · have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ =>
      (((xb_dt hψ t x).pow 2).div_const 2).neg.congr_deriv
      (show _ = A (t, x) by simp only [Nat.cast_ofNat, A]; ring))
      (Continuous.intervalIntegrable (hA.comp (by fun_prop)) _ _)
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at h2
    change 0 ≤ ∫ t in Ioo 0 T, A (t, x)
    rw [h2]
    simp only [Pi.neg_apply, Pi.pow_apply, ψ.2.2 x]
    nlinarith [sq_nonneg (ψ.1 (0, x))]
  · refine (mul_nonneg hκ (integral_div_nonneg hN.c1 hN.nn ((xb_sx hψ t).mul (xb_sx hψ t))
      fun x _ => mul_self_nonneg _)).trans_eq (integral_const_mul _ _).symm

/-- slices converge along a subsequence -/
private lemma xb_slices {ι : Type*} [Finite ι] {F : ι → ℕ → ℝ × E d → ℝ} {u : ι → ℝ × E d → ℝ}
    (h : ∀ q, L2Lim (Qm D T) (F q) (u q)) : ∃ φ : ℕ → ℕ, ∀ᵐ t ∂tm T, ∀ q,
      L2Lim (om D) (fun k x => F q (φ k) (t, x)) fun x => u q (t, x) := by
  have hs (q : ι) (k : ℕ) : MemLp (uncurry fun t x => F q k (t, x) - u q (t, x)) 2
    (Qm D T) := ((h q).mem k).sub (h q).mem_lim
  obtain ⟨φ, -, hl⟩ := L2Lim.exists_ae_fin (g := fun _ _ => 0) fun q =>
    ⟨fun k => n2_slice_memLp (hs q k), MemLp.zero', (h q).lim.congr fun k => by
      simp only [sub_zero]; exact (n2_slice (hs q k)).symm⟩
  refine ⟨φ, ?_⟩
  filter_upwards [hl,
    ae_all_iff.mpr fun q => slice_memLp (F := fun t x => u q (t, x)) (h q).mem_lim,
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun k =>
      slice_memLp (F := fun t x => F q k (t, x)) ((h q).mem k)] with t a b c q
  exact ⟨fun k => c q _, b q, a q⟩

private lemma xb_pF_time {h₀ : ℝ → E d → ℝ} {h₁ : Fin d → ℝ → E d → ℝ}
    (m0 : MemLp (uncurry h₀) 2 (Qm D T))
    (m1 : ∀ i, MemLp (uncurry (h₁ i)) 2 (Qm D T)) {η : E d → ℝ} {Dη : Fin d → E d → ℝ}
    (hη : MemLp η 2 (om D)) (hD : ∀ i, MemLp (Dη i) 2 (om D)) {t : ℝ} (ht : t ≤ T) :
    ∫ r in Ioc 0 t, pF D (h₀ r) (fun i => h₁ i r) η Dη =
      pF D (fun x => ∫ r in Ioc 0 t, h₀ r x) (fun i x => ∫ r in Ioc 0 t, h₁ i r x) η Dη := by
  have hle := ta_restrict_le (T := T) le_rfl ht
  rw [xb_pF (ta_integral m0 le_rfl ht).1 (fun i => (ta_integral (m1 i) le_rfl ht).1) hη hD,
    ta_swap m0 hη le_rfl ht]
  simp only [fun i => ta_swap (m1 i) (hD i) le_rfl ht]
  have i1 (i : Fin d) := (integrable_slice_mul (m1 i) (memLp_snd (hD i))).mono_measure hle
  rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_add ((integrable_slice_mul m0
    (memLp_snd hη)).mono_measure hle) (integrable_finsetSum _ fun i _ => i1 i)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono hle (slice_memLp m0),
    ae_mono hle (ae_all_iff.mpr fun i => slice_memLp (m1 i))] with r a b
  exact xb_pF a b hη hD

private lemma lin_regular {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hκ : 0 ≤ κ)
    (hT : 0 < T)
    {G₀ : ℝ → E d → ℝ} {G₁ : Fin d → ℝ → E d → ℝ} (hG₀ : MemLp (uncurry G₀) 2 (Qm D T))
    (hG₁ : ∀ i, MemLp (uncurry (G₁ i)) 2 (Qm D T)) :
    ∃ (v : ℝ → E d → ℝ) (Dv : Fin d → ℝ → E d → ℝ), MemLp (uncurry v) 2 (Qm D T) ∧
      (∀ i, MemLp (uncurry (Dv i)) 2 (Qm D T)) ∧ (∀ᵐ t ∂tm T, H1 D (v t) fun i => Dv i t) ∧
      ∀ᵐ t ∂tm T, ∀ η Dη, H1 D η Dη → (∫ x in D.carrier, v t x * η x) +
        aF D κ N (fun x => ∫ r in Ioc 0 t, v r x) (fun i x => ∫ r in Ioc 0 t, Dv i r x) η Dη =
        pF D (fun x => ∫ r in Ioc 0 t, G₀ r x) (fun i x => ∫ r in Ioc 0 t, G₁ i r x) η Dη := by
  let G (q : Option (Fin d)) : ℝ → E d → ℝ := q.elim G₀ G₁
  have hG (q) : MemLp (uncurry (G q)) 2 (Qm D T) := by
    cases q
    exacts [hG₀, hG₁ _]
  obtain ⟨u, hu, hE, w, hw⟩ := xb_lions (xb_J d T) (xb_S κ N T)
    (fun ψ q => xb_mem D T (xb_J_cont ψ q)) (fun ψ q => xb_mem D T (xb_S_cont κ hN.c1 ψ q))
    (xb_coercive hN hκ hT) hG
  obtain ⟨φ, hs⟩ := xb_slices hw
  let c (q : Option (Fin d)) (t : ℝ) (x : E d) := (xb_M κ N x).mulVec (fun r => u r (t, x)) q
  have hc (q) : MemLp (uncurry (c q)) 2 (Qm D T) := memLp_finsetSum Finset.univ
    (f := fun r (y : ℝ × E d) => xb_M κ N y.2 q r * u r y) fun r _ => by
    have h := (xb_M_cont κ hN.c1 q r).comp (continuous_snd (X := ℝ))
    obtain ⟨C, hC⟩ := xb_bdd D T h
    exact memLp_mul_bdd h.aestronglyMeasurable hC (hu r)
  let h (q : Option (Fin d)) (t : ℝ) (x : E d) := c q t x - G q t x
  have hh (q) : MemLp (uncurry (h q)) 2 (Qm D T) := (hc q).sub (hG q)
  refine ⟨fun t x => u none (t, x), fun i t x => u (some i) (t, x), hu none, fun i => hu (some i),
    hs.mono fun t ht => H1.of_lim (fun k => H1.of_smooth (xb_sx (w (φ k)).2.1 t)) (ht none)
      fun i => (ht (some i)).congr (fun k => .of_forall fun x => (xb_pd (w (φ k)).2.1 i t x).symm)
        .rfl, ?_⟩
  obtain ⟨e, he, hd⟩ := xb_dense D
  have hn (n : ℕ) : ∀ᵐ t ∂tm T, (∫ x in D.carrier, u none (t, x) * e n x) + ∫ r in Ioc 0 t,
      pF D (h none r) (fun i => h (some i) r) (e n) (fun i => partialDeriv i (e n)) = 0 := by
    have hη := (he n).memLp (om D)
    have I1 := (imul (hh none) (memLp_snd hη)).add (integrable_finsetSum Finset.univ fun i _ =>
      imul (hh (some i)) (memLp_snd ((he n).memLp_pd i (om D))))
    have I2 := imul (hu none) (memLp_snd (T := T) hη)
    refine xb_ode hT I2.integral_prod_left I1.integral_prod_left fun θ hθ hθT => ?_
    have hf {k : ℝ → ℝ} (hk : Continuous k) {F} (hF : Integrable F (Qm D T)) :
        Integrable (fun y => k y.1 * F y) (Qm D T) := by
      have hk' := hk.comp (continuous_fst (Y := E d))
      obtain ⟨C, hC⟩ := xb_bdd D T hk'
      exact hF.bdd_mul (c := C) hk'.aestronglyMeasurable hC
    let ψ : xb_Ts d T := ⟨fun y => θ y.1 * e n y.2, (hθ.comp contDiff_fst).mul
      ((he n).smooth.comp contDiff_snd), fun x => by simp [hθT]⟩
    refine Eq.trans ?_ ((integral_prod _ ((hf hθ.continuous I1).sub
      (hf (hθ.continuous_deriv le_rfl) I2))).symm.trans (Eq.trans (integral_congr_ae
        (.of_forall fun y => ?_)) (hE ψ)))
    · refine integral_congr_ae ?_
      filter_upwards [I1.prod_right_ae, I2.prod_right_ae] with t a b
      refine Eq.trans ?_ (integral_sub (a.const_mul (θ t)) (b.const_mul (deriv θ t))).symm
      rw [integral_const_mul, integral_const_mul]
      exact congrArg₂ _ (mul_comm _ _) (mul_comm _ _)
    · have e1 (q) : xb_J d T ψ q y =
          θ y.1 * q.elim (e n y.2) fun i => partialDeriv i (e n) y.2 := by
        cases q
        exacts [rfl, (xb_pd ψ.2.1 _ _ _).symm.trans (pd_const_mul (he n).smooth (θ y.1) _ y.2)]
      have e2 : fderiv ℝ ψ.1 y (1, 0) = deriv θ y.1 * e n y.2 := (xb_dt ψ.2.1 y.1 y.2).unique
        ((hθ.differentiable one_ne_zero y.1).hasDerivAt.mul_const (e n y.2))
      have e3 := xb_symm κ N y.2 (fun q => u q y) fun q => xb_J d T ψ q y
      simp only [xb_S, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, Finset.sum_sub_distrib, e3, e2]
      simp only [e1, Fintype.sum_option, Option.elim, Pi.sub_apply, Pi.add_apply, h, c, G, sub_mul,
        mul_add, Finset.mul_sum, mul_zero, Finset.sum_const_zero, Finset.sum_sub_distrib, mul_sub,
        uncurry, mul_left_comm (θ y.1)]
      ring
  filter_upwards [ae_all_iff.mpr hn, slice_memLp (F := fun t x => u none (t, x)) (hu none),
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht η Dη hη
  have ht' := ht.2.le
  have p (q) := (ta_integral (hh q) le_rfl ht').1
  have pc (q) := (ta_integral (hc q) le_rfl ht').1
  have pG (q) := (ta_integral (hG q) le_rfl ht').1
  have k0 {ξ Dξ} (h3 : MemLp ξ 2 (om D)) (h4 : ∀ i, MemLp (Dξ i) 2 (om D)) :
      pF D (fun x => u none (t, x) + ∫ r in Ioc 0 t, h none r x)
        (fun i x => ∫ r in Ioc 0 t, h (some i) r x) ξ Dξ = (∫ x in D.carrier, u none (t, x) * ξ x) +
      pF D (fun x => ∫ r in Ioc 0 t, h none r x)
        (fun i x => ∫ r in Ioc 0 t, h (some i) r x) ξ Dξ := by
    refine (xb_pF (h2.add (p none)) (fun i => p (some i)) h3 h4).trans ?_
    rw [xb_pF (p none) (fun i => p (some i)) h3 h4, ← add_assoc,
      ← integral_add (imul h2 h3) (imul (p none) h3)]
    exact congrArg (· + _) (integral_congr_ae (.of_forall fun x => add_mul _ _ _))
  have h3 := hd _ _ (h2.add (p none)) (fun i => p (some i)) (fun n => by
    refine (k0 ((he n).memLp _) fun i => (he n).memLp_pd i _).trans (Eq.trans ?_ (h1 n))
    rw [xb_pF_time (hh none) (fun i => hh (some i)) ((he n).memLp _) (fun i =>
      (he n).memLp_pd i _) ht']) η Dη hη
  have hi {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :=
    (ta_int hF).mono fun x a => a.mono_set (Ioc_subset_Ioc_right ht')
  have k (q) {ξ : E d → ℝ} (hξ : MemLp ξ 2 (om D)) :
      ∫ x in D.carrier, (∫ r in Ioc 0 t, h q r x) * ξ x =
        (∫ x in D.carrier, (∫ r in Ioc 0 t, c q r x) * ξ x) -
          ∫ x in D.carrier, (∫ r in Ioc 0 t, G q r x) * ξ x := by
    rw [← integral_sub (imul (pc q) hξ) (imul (pG q) hξ)]
    refine integral_congr_ae ?_
    filter_upwards [hi (hc q), hi (hG q)] with x a b
    rw [← sub_mul, ← integral_sub a b]
  have kA : aF D κ N (fun x => ∫ r in Ioc 0 t, u none (r, x))
      (fun i x => ∫ r in Ioc 0 t, u (some i) (r, x)) η Dη =
      pF D (fun x => ∫ r in Ioc 0 t, c none r x)
        (fun i x => ∫ r in Ioc 0 t, c (some i) r x) η Dη := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun q => hi (F := fun t x => u q (t, x)) (hu q)] with x a
    have e (q) : ∫ r in Ioc 0 t, c q r x = (xb_M κ N x).mulVec (fun q => q.elim
        (∫ r in Ioc 0 t, u none (r, x)) fun i => ∫ r in Ioc 0 t, u (some i) (r, x)) q := by
      simp only [c, Matrix.mulVec, dotProduct]
      rw [integral_finsetSum _ fun r _ => (a r).const_mul (xb_M κ N x q r)]
      exact Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; cases r <;> rfl
    simp only [e]
    exact ((Fintype.sum_option _).symm.trans (xb_eq κ N (fun x => ∫ r in Ioc 0 t, u none (r, x)) η
      (fun i x => ∫ r in Ioc 0 t, u (some i) (r, x)) Dη x)).symm
  have h4 := (k0 hη.mem hη.memD).symm.trans h3
  have hx {F : Option (Fin d) → E d → ℝ} (hF : ∀ q, MemLp (F q) 2 (om D)) :=
    xb_pF (hF none) (fun i => hF (some i)) hη.mem hη.memD
  rw [hx p] at h4
  simp only [k _ hη.mem, fun i => k (some i) (hη.memD i), Finset.sum_sub_distrib] at h4
  rw [kA, hx pc]
  refine Eq.trans ?_ (hx pG).symm
  linarith

end ParabolicRegularPart

/-! ### Tests for linear parabolic problems

The boundary form is nonnegative for a function and a function of it with the same sign, test
functions are enough to test the equation, and the form is coercive. -/

section ParabolicTestsPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- zeroth-order coefficient of the boundary form -/
private noncomputable def xcb_B0 (N : Fin d → E d → ℝ) (u : E d → ℝ) (Du : Fin d → E d → ℝ)
    (x : E d) : ℝ :=
  ∑ i, (N i x * Du i x + partialDeriv i (N i) x * u x)

private lemma xcb_bF_eq (N : Fin d → E d → ℝ) (u : E d → ℝ) (Du : Fin d → E d → ℝ) (v : E d → ℝ)
    (Dv : Fin d → E d → ℝ) :
    bF D N u Du v Dv = pF D (xcb_B0 N u Du) (fun i x => N i x * u x) v Dv := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [bI, xcb_B0]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma xcb_aF_eq (κ : ℝ) (N : Fin d → E d → ℝ) (u : E d → ℝ) (Du : Fin d → E d → ℝ)
    (v : E d → ℝ)
    (Dv : Fin d → E d → ℝ) : aF D κ N u Du v Dv =
      pF D (fun x => xb_c0 κ N (u x) (fun i => Du i x) x) (fun i x =>
        xb_c1 κ N (u x) (fun i => Du i x) i x) v Dv :=
  integral_congr_ae (.of_forall fun x => (xb_c_eq κ N u v Du Dv x).symm)

private lemma xcb_pF_lim {F₀ v : E d → ℝ} {F₁ Dv : Fin d → E d → ℝ} {G₀ w : ℕ → E d → ℝ}
    {G₁ Dw : Fin d → ℕ → E d → ℝ} (h0 : L2Lim (om D) G₀ F₀) (h1 : ∀ i, L2Lim (om D) (G₁ i) (F₁ i))
    (hv : L2Lim (om D) w v) (hD : ∀ i, L2Lim (om D) (Dw i) (Dv i)) :
    Tendsto (fun k => pF D (G₀ k) (fun i => G₁ i k) (w k) fun i => Dw i k) atTop
      (𝓝 (pF D F₀ F₁ v Dv)) := by
  rw [xb_pF h0.mem_lim (fun i => (h1 i).mem_lim) hv.mem_lim fun i => (hD i).mem_lim]
  exact ((h0.integral_mul hv).add (tendsto_finsetSum _ fun i _ => (h1 i).integral_mul (hD i))).congr
    fun k => (xb_pF (h0.mem k) (fun i => (h1 i).mem k) (hv.mem k) fun i => (hD i).mem k).symm

private lemma xcb_comp_lim {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {K : ℝ} (hK : ∀ r, |deriv G r| ≤ K)
    {u : E d → ℝ} {η : ℕ → E d → ℝ} (h : L2Lim (om D) η u) :
    L2Lim (om D) (fun k x => G (η k x)) fun x => G (u x) := by
  have hL (a b) : |G a - G b| ≤ K * |a - b| :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => hG.differentiable one_ne_zero x)
      (fun x _ => hK x) (mem_univ b) (mem_univ a)
  have hm {v : E d → ℝ} (hv : MemLp v 2 (om D)) : MemLp (fun x => G (v x)) 2 (om D) := by
    have h1 : MemLp (fun x => G (v x) - G 0) 2 (om D) := hv.of_le_mul (c := K)
      (hG.continuous.sub continuous_const |>.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (.of_forall fun x => by simpa using hL (v x) 0)
    exact (h1.add (memLp_const (G 0))).ae_eq (.of_forall fun x => by simp)
  refine ⟨fun k => hm (h.mem k), hm h.mem_lim, squeeze_zero (fun _ => n2_nonneg _) (fun k => ?_)
    (by simpa using h.lim.const_mul K)⟩
  have h2 := n2_const_mul (μ := om D) K fun x => η k x - u x
  rw [abs_of_nonneg ((abs_nonneg _).trans (hK 0))] at h2
  rw [← h2]
  refine n2_le_of_ae (((h.mem k).sub h.mem_lim).const_mul K) (.of_forall fun x => ?_)
  rw [abs_mul]
  exact (hL _ _).trans (by gcongr; exact le_abs_self K)

private lemma bF_comp_nonneg {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {G : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) {K : ℝ} (hK : ∀ r, |deriv G r| ≤ K) (h0 : ∀ r, 0 ≤ r * G r) {u : E d → ℝ}
    {Du : Fin d → E d → ℝ} (hu : H1 D u Du) :
    0 ≤ bF D N u Du (fun x => G (u x)) fun i x => deriv G (u x) * Du i x := by
  obtain ⟨η, hη, hl, hld⟩ := hu.approx
  obtain ⟨φ, hφ, hae⟩ := hl.exists_ae
  replace hl := hl.comp hφ.tendsto_atTop
  replace hld := fun i => (hld i).comp hφ.tendsto_atTop
  have hc := hG.continuous_deriv le_rfl
  rw [xcb_bF_eq]
  refine ge_of_tendsto' (xcb_pF_lim (L2Lim.sum Finset.univ fun i _ => (L2Lim.mul_C
    (hN.c1 i).continuous (hld i)).add (L2Lim.mul_C (pd_cont (hN.c1 i) i) hl))
    (fun i => L2Lim.mul_C (hN.c1 i).continuous hl) (xcb_comp_lim hG hK hl) fun i => L2Lim.mul_bdd
      (fun k => (hc.comp (hη (φ k)).smooth.continuous).aestronglyMeasurable)
      (fun k => .of_forall fun x => hK _) (hae.mono fun x hx => (hc.tendsto _).comp hx) (hld i))
    fun k => ?_
  have hs := (hη (φ k)).smooth
  have h1 := integral_div_nonneg hN.c1 hN.nn (hs.mul (hG.comp hs)) fun x _ => h0 (η (φ k) x)
  refine (h1.trans_eq (integral_congr_ae (.of_forall fun x => ?_))).trans_eq (xcb_bF_eq _ _ _ _ _)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : partialDeriv i (G ∘ η (φ k)) x = deriv G (η (φ k) x) * partialDeriv i (η (φ k)) x := by
    simp only [partialDeriv]
    rw [((hG.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
      (hs.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp
  rw [pd_mul hs (hG.comp hs), h2]
  simp only [Function.comp]
  ring

/-- test functions are dense in `H¹(Ω)` -/
private lemma xcb_test_dense {u : E d → ℝ} {Du : Fin d → E d → ℝ} (hu : H1 D u Du) :
    ∃ w : ℕ → E d → ℝ, (∀ k, IsTestFunctionOn univ (w k)) ∧ L2Lim (om D) w u ∧
      ∀ i, L2Lim (om D) (fun k => partialDeriv i (w k)) (Du i) := by
  obtain ⟨η, hη, hl, hld⟩ := hu.approx
  have h (k : ℕ) := ((hη k).exists_smooth isOpen_univ).imp fun w h =>
    (h.2 (1 / ((k : ℝ) + 1)) (by positivity)).exists.imp fun m hm => And.intro (h.1 m) hm
  choose w m hw hc using h
  have key {f g : ℕ → E d → ℝ} {v} (hf : ∀ k, MemLp (f k) 2 (om D)) (hg : L2Lim (om D) g v)
      (h : ∀ k x, |f k x - g k x| ≤ 1 / ((k : ℝ) + 1)) : L2Lim (om D) f v := by
    have h1 : L2Lim (om D) (fun k x => f k x - g k x) fun _ => 0 :=
      L2Lim.of_unif (fun k => (hf k).sub (hg.mem k)) MemLp.zero fun ε hε =>
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).mono fun k hk x => by
          simpa using (h k x).trans hk.le
    simpa using h1.add hg
  have hw' (k) := C1c.of_test (hw k)
  exact ⟨_, hw, key (fun k => (hw' k).memLp _) hl fun k x => (hc k x).1,
    fun i => key (fun k => (hw' k).memLp_pd i _) (hld i) fun k x => (hc k x).2 i⟩

private lemma xcb_mem {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {y : ℝ → E d → ℝ}
    {Dy : Fin d → ℝ → E d → ℝ} (h : MemLp (uncurry y) 2 (Qm D T))
    (hD : ∀ i, MemLp (uncurry (Dy i)) 2 (Qm D T)) :
    MemLp (uncurry fun r x => xb_c0 κ N (y r x) (fun i => Dy i r x) x) 2 (Qm D T) ∧
    ∀ i, MemLp (uncurry fun r x => xb_c1 κ N (y r x) (fun i => Dy i r x) i x) 2 (Qm D T) :=
  ⟨xb_c0_mem (xb_Bd_Q D T) hN.c1 h hD, xb_c1_mem (xb_Bd_Q D T) hN.c1 h hD⟩

private lemma PSol.of_test {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {y₀ : E d → ℝ}
    (hy₀ : MemLp y₀ 2 (om D)) {F₀ y : ℝ → E d → ℝ} {F₁ Dy : Fin d → ℝ → E d → ℝ}
    (hF₀ : MemLp (uncurry F₀) 2 (Qm D T))
    (hF₁ : ∀ i, MemLp (uncurry (F₁ i)) 2 (Qm D T))
    (mem : MemLp (uncurry y) 2 (Qm D T))
    (memD : ∀ i, MemLp (uncurry (Dy i)) 2 (Qm D T))
    (h1 : ∀ᵐ t ∂tm T, H1 D (y t) fun i => Dy i t) (slice : ∀ t ∈ Icc 0 T, MemLp (y t) 2 (om D))
    (eq : ∀ t ∈ Icc 0 T, ∀ η, IsTestFunctionOn univ η →
      (∫ x in D.carrier, y t x * η x) - (∫ x in D.carrier, y₀ x * η x) +
        ∫ r in Ioc 0 t, aF D κ N (y r) (fun i => Dy i r) η (fun i => partialDeriv i η) =
        ∫ r in Ioc 0 t, pF D (F₀ r) (fun i => F₁ i r) η fun i => partialDeriv i η) :
    PSol D T κ N y₀ F₀ F₁ y Dy := by
  refine ⟨mem, memD, h1, slice, fun t ht η Dη hη => ?_⟩
  obtain ⟨w, hw, hv, hD⟩ := xcb_test_dense hη
  have hL {G : ℝ → E d → ℝ} {G₁ : Fin d → ℝ → E d → ℝ} (a : MemLp (uncurry G) 2 (Qm D T))
      (b : ∀ i, MemLp (uncurry (G₁ i)) 2 (Qm D T)) :
      Tendsto (fun k => ∫ r in Ioc 0 t, pF D (G r) (fun i => G₁ i r) (w k)
        fun i => partialDeriv i (w k)) atTop
        (𝓝 (∫ r in Ioc 0 t, pF D (G r) (fun i => G₁ i r) η Dη)) := by
    rw [xb_pF_time a b hη.mem hη.memD ht.2]
    exact (xcb_pF_lim (.const (ta_integral a le_rfl ht.2).1)
      (fun i => .const (ta_integral (b i) le_rfl ht.2).1) hv hD).congr fun k =>
        (xb_pF_time a b (hv.mem k) (fun i => (hD i).mem k) ht.2).symm
  simp only [xcb_aF_eq] at eq ⊢
  have hQ := xcb_mem (κ := κ) hN mem memD
  exact tendsto_nhds_unique (((((L2Lim.const (slice t ht)).integral_mul hv).sub ((L2Lim.const
    hy₀).integral_mul hv)).add (hL hQ.1 hQ.2)).congr fun k => eq t ht _ (hw k)) (hL hF₀ hF₁)

/-- integration by parts with the weight `exp (-lt)` -/
private lemma xcb_weight {l : ℝ} (hT : 0 ≤ T) {g h : ℝ → ℝ} (hh : Integrable h (tm T))
    (hg : ∀ t ∈ Icc 0 T, g t = ∫ s in Ioc 0 t, h s) :
    ∫ t in Ioo 0 T, Real.exp (-(l * t)) * h t =
      Real.exp (-(l * T)) * g T + l * ∫ t in Ioo 0 T, Real.exp (-(l * t)) * g t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hh
  have hed (t : ℝ) : HasDerivAt (fun t => Real.exp (-(l * t))) (-l * Real.exp (-(l * t))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul l).neg).exp
  have h1 := (ContDiffOn.absolutelyContinuousOnInterval (f := fun t => Real.exp (-(l * t)))
    (a := 0) (b := T) (by fun_prop)).integral_mul_deriv_eq_deriv_mul
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  rw [intervalIntegral.integral_congr_ae (g := fun t => Real.exp (-(l * t)) * h t)
      (hi.ae_hasDerivAt_integral.mono fun t ht hu => by
        rw [(ht (uIoc_subset_uIcc hu) 0 (by simp)).deriv]),
    intervalIntegral.integral_congr (f := fun t => deriv (fun t => Real.exp (-(l * t))) t * _)
      (g := fun t => -l * (Real.exp (-(l * t)) * g t)) fun t ht => by
      rw [uIcc_of_le hT] at ht
      simp only [(hed t).deriv, hg t ht, intervalIntegral.integral_of_le ht.1, mul_assoc],
    intervalIntegral.integral_same, intervalIntegral.integral_const_mul] at h1
  simp only [intervalIntegral.integral_of_le hT, ← hg T ⟨hT, le_rfl⟩,
    integral_Ioc_eq_integral_Ioo] at h1
  rw [h1]; ring

/-- coercivity -/
private lemma xcb_coer {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hκ : 0 ≤ κ) {u : E d → ℝ}
    {Du : Fin d → E d → ℝ} (hu : H1 D u Du) :
    n2 (om D) u ^ 2 + ∑ i, n2 (om D) (Du i) ^ 2 ≤ aF D κ N u Du u Du := by
  have hm {c f : E d → ℝ} (hc : Continuous c) (hf : MemLp f 2 (om D)) :=
    ((L2Lim.const hf).mul_C hc).mem_lim
  have h1 := bF_comp_nonneg hN contDiff_id (K := 1) (by simp) (fun r => mul_self_nonneg r) hu
  simp only [deriv_id, one_mul, id] at h1
  have h2 (i) := imul (hu.memD i) (hu.memD i)
  have h3 : Integrable (fun x => bI N u Du u Du x) (om D) := integrable_finsetSum _ fun i _ =>
    (((imul (hm (hN.c1 i).continuous (hu.memD i)) hu.mem).const_mul 2).add
      (imul (hm (pd_cont (hN.c1 i) i) hu.mem) hu.mem)).congr
        (.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have h4 := integrable_finsetSum Finset.univ fun i _ => h2 i
  have h5 := imul hu.mem hu.mem
  have h6 : Integrable (fun x => ∑ i, Du i x * Du i x + u x * u x) (om D) := h4.add h5
  rw [aF, integral_add h6 (h3.const_mul κ), integral_add h4 h5, integral_const_mul,
    integral_finsetSum _ fun i _ => h2 i, n2_sq hu.mem]
  simp only [n2_sq (hu.memD _), pow_two]
  linarith [mul_nonneg hκ (show 0 ≤ ∫ x in D.carrier, bI N u Du u Du x from h1)]

end ParabolicTestsPart

/-! ### Linear parabolic problems with general data

The chain rule for a function of a solution, by averages in time, and the existence of a
solution, by approximation of the initial value. -/

section ParabolicGeneralPart

variable {d : ℕ} {D : C2Domain d} {T S t : ℝ}

/-- square integrable pairs -/
private abbrev xcM (D : C2Domain d) (T : ℝ) (f : ℝ → E d → ℝ) (g : Fin d → ℝ → E d → ℝ) : Prop :=
  MemLp (uncurry f) 2 (Qm D T) ∧ ∀ i, MemLp (uncurry (g i)) 2 (Qm D T)

/-- convergence of pairs -/
private abbrev xcL (D : C2Domain d) (T : ℝ) (f : ℕ → ℝ → E d → ℝ) (g : ℕ → Fin d → ℝ → E d → ℝ)
    (f' : ℝ → E d → ℝ) (g' : Fin d → ℝ → E d → ℝ) : Prop :=
  L2Lim (Qm D T) (fun k => uncurry (f k)) (uncurry f') ∧
    ∀ i, L2Lim (Qm D T) (fun k => uncurry (g k i)) (uncurry (g' i))

/-- time integral of the pairing -/
private noncomputable abbrev xcI (D : C2Domain d) (t : ℝ) (f : ℝ → E d → ℝ)
    (g : Fin d → ℝ → E d → ℝ)
    (v : ℝ → E d → ℝ) (w : Fin d → ℝ → E d → ℝ) : ℝ :=
  ∫ r in Ioc 0 t, pF D (f r) (fun i => g i r) (v r) fun i => w i r

/-- weak form of the evolution at one time -/
private abbrev xcW (D : C2Domain d) (t : ℝ) (y₀ y : E d → ℝ) (f : ℝ → E d → ℝ)
    (g : Fin d → ℝ → E d → ℝ) : Prop := ∀ η Dη, H1 D η Dη → (∫ x in D.carrier, y x * η x) +
  xcI D t f g (fun _ => η) (fun i _ => Dη i) = ∫ x in D.carrier, y₀ x * η x

section pairs
variable {f f' v : ℝ → E d → ℝ} {g g' w : Fin d → ℝ → E d → ℝ} {η : E d → ℝ} {Dη : Fin d → E d → ℝ}

private lemma xc_cst (h : H1 D η Dη) : xcM D T (fun _ => η) fun i _ => Dη i :=
  ⟨memLp_snd h.mem, fun i => memLp_snd (h.memD i)⟩

private lemma xcM.mono (h : xcM D T f g) (hS : S ≤ T) : xcM D S f g :=
  ⟨h.1.mono_measure (ta_Qm_le hS), fun i => (h.2 i).mono_measure (ta_Qm_le hS)⟩

private lemma xcM.sub (h : xcM D T f g) (h' : xcM D T f' g') :
    xcM D T (fun t x => f t x - f' t x) fun i t x => g i t x - g' i t x :=
  ⟨h.1.sub h'.1, fun i => (h.2 i).sub (h'.2 i)⟩

private lemma xcM.ae (h : xcM D T f g) : ∀ᵐ t ∂tm T, MemLp (f t) 2 (om D) ∧
    ∀ i, MemLp (g i t) 2 (om D) :=
  (slice_memLp h.1).and (ae_all_iff.mpr fun i => slice_memLp (h.2 i))

private lemma xc_pF_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}
    {A B : Fin d → α → ℝ}
    (h : MemLp a 2 μ ∧ ∀ i, MemLp (A i) 2 μ) (hb : MemLp b 2 μ ∧ ∀ i, MemLp (B i) 2 μ) :
    Integrable (fun x => a x * b x + ∑ i, A i x * B i x) μ :=
  (imul h.1 hb.1).add (integrable_finsetSum _ fun i _ => imul (h.2 i) (hb.2 i))

private lemma xc_int (h : xcM D T f g) (hv : xcM D T v w) : IntegrableOn
    (fun r => pF D (f r) (fun i => g i r) (v r) fun i => w i r) (Ioc 0 T) :=
  (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (xc_pF_int h hv).integral_prod_left

private lemma xc_time (h : xcM D T f g) (hv : xcM D T v w) (ht : t ≤ T) : xcI D t f g v w =
    (∫ q, uncurry f q * uncurry v q ∂Qm D t) +
      ∑ i, ∫ q, uncurry (g i) q * uncurry (w i) q ∂Qm D t := by
  have h := h.mono ht
  have hv := hv.mono ht
  rw [xcI, integral_Ioc_eq_integral_Ioo, ← integral_finsetSum _ fun i _ => imul (h.2 i) (hv.2 i),
    ← integral_add (imul h.1 hv.1) (integrable_finsetSum _ fun i _ => imul (h.2 i) (hv.2 i))]
  exact (integral_prod _ (xc_pF_int h hv)).symm

private lemma xc_mono {F : ℕ → ℝ × E d → ℝ} {G : ℝ × E d → ℝ} (h : L2Lim (Qm D T) F G)
    (ht : t ≤ T) :
    L2Lim (Qm D t) F G :=
  ⟨fun k => (h.mem k).mono_measure (ta_Qm_le ht), h.mem_lim.mono_measure (ta_Qm_le ht),
    squeeze_zero (fun _ => n2_nonneg _)
      (fun k => ta_n2_mono (ta_Qm_le ht) ((h.mem k).sub h.mem_lim)) h.lim⟩

private lemma xc_pair_lim {F V : ℕ → ℝ → E d → ℝ} {G W : ℕ → Fin d → ℝ → E d → ℝ}
    (h : xcL D T F G f g)
    (hv : xcL D T V W v w) (ht : t ≤ T) :
    Tendsto (fun k => xcI D t (F k) (G k) (V k) (W k)) atTop (𝓝 (xcI D t f g v w)) := by
  rw [xc_time ⟨h.1.mem_lim, fun i => (h.2 i).mem_lim⟩ ⟨hv.1.mem_lim, fun i => (hv.2 i).mem_lim⟩ ht]
  refine Tendsto.congr (fun k => (xc_time ⟨h.1.mem k, fun i => (h.2 i).mem k⟩
    ⟨hv.1.mem k, fun i => (hv.2 i).mem k⟩ ht).symm) ?_
  exact ((xc_mono h.1 ht).integral_mul (xc_mono hv.1 ht)).add (tendsto_finsetSum _ fun i _ =>
    (xc_mono (h.2 i) ht).integral_mul (xc_mono (hv.2 i) ht))

private lemma xc_pair_le (h : xcM D T f g) (hv : xcM D T v w) (ht : t ≤ T) : |xcI D t f g v w| ≤
    n2 (Qm D T) (uncurry f) * n2 (Qm D T) (uncurry v) +
      ∑ i, n2 (Qm D T) (uncurry (g i)) * n2 (Qm D T) (uncurry (w i)) := by
  have hl : Qm D t ≤ Qm D T := ta_Qm_le ht
  have key {a b : ℝ × E d → ℝ} (ha : MemLp a 2 (Qm D T)) (hb : MemLp b 2 (Qm D T)) :
      |∫ q, a q * b q ∂Qm D t| ≤ n2 (Qm D T) a * n2 (Qm D T) b :=
    (abs_integral_mul_le (ha.mono_measure hl) (hb.mono_measure hl)).trans
      (mul_le_mul (ta_n2_mono hl ha) (ta_n2_mono hl hb) (n2_nonneg _) (n2_nonneg _))
  rw [xc_time h hv ht]
  exact (abs_add_le _ _).trans (add_le_add (key h.1 hv.1) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => key (h.2 i) (hv.2 i))))

private lemma xc_pF_sub {a a' b : E d → ℝ} {A A' B : Fin d → E d → ℝ}
    (h : MemLp a 2 (om D) ∧ ∀ i, MemLp (A i) 2 (om D))
    (h' : MemLp a' 2 (om D) ∧ ∀ i, MemLp (A' i) 2 (om D))
    (hb : MemLp b 2 (om D) ∧ ∀ i, MemLp (B i) 2 (om D)) :
    pF D (fun x => a x - a' x) (fun i x => A i x - A' i x) b B = pF D a A b B - pF D a' A' b B := by
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans
    (integral_sub (xc_pF_int h hb) (xc_pF_int h' hb))
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- time integrals of differences -/
private lemma xc_int_sub (h : xcM D T f g) (h' : xcM D T f' g') (hv : xcM D T v w) (ht : t ≤ T) :
    xcI D t (fun r x => f r x - f' r x) (fun i r x => g i r x - g' i r x) v w =
      xcI D t f g v w - xcI D t f' g' v w := by
  have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  rw [xcI, xcI, xcI, ← integral_sub ((xc_int h hv).mono_set hs) ((xc_int h' hv).mono_set hs)]
  refine integral_congr_ae (ae_mono (ta_restrict_le le_rfl ht) ?_)
  filter_upwards [h.ae, h'.ae, hv.ae] with r h2 h3 h4
  exact xc_pF_sub h2 h3 h4
end pairs

private lemma xc_lip {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {K : ℝ} (hK : ∀ r, |deriv G r| ≤ K)
    (a b : ℝ) :
    |G a - G b| ≤ K * |a - b| :=
  Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
    (fun x _ => (hG.differentiable (by norm_num)) x) (fun x _ => hK x) convex_univ
    (mem_univ b) (mem_univ a)

private lemma xc_pd_comp {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {η : E d → ℝ} (hη : ContDiff ℝ 1 η)
    (i : Fin d) (x : E d) :
    partialDeriv i (fun y => G (η y)) x = deriv G (η x) * partialDeriv i η x := by
  have h1 := (hG.differentiable (by norm_num) (η x)).hasDerivAt
  have h2 := (hη.differentiable (by norm_num) x).hasFDerivAt
  have h3 := h1.comp_hasFDerivAt x h2
  simp only [partialDeriv]
  change fderiv ℝ (G ∘ η) x _ = _
  rw [h3.fderiv]; simp

section entropy
variable {G J : ℝ → ℝ} {K : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `J' = G` with `G` a `C¹` function with bounded derivative -/
private structure xcG (G J : ℝ → ℝ) (K : ℝ) : Prop where
  c : ContDiff ℝ 1 G
  z : G 0 = 0
  b : ∀ r, |deriv G r| ≤ K
  d : ∀ r, HasDerivAt J (G r) r
  j : J 0 = 0

private lemma xcG.K0 (h : xcG G J K) : 0 ≤ K := (abs_nonneg _).trans (h.b 0)

private lemma xcG.le (h : xcG G J K) (a : ℝ) : |G a| ≤ K * |a| := by
  simpa [h.z] using xc_lip h.c h.b a 0

private lemma xcG.J_le (h : xcG G J K) (a b : ℝ) : |J a - J b| ≤ K * (|a| + |b|) * |a - b| := by
  refine (convex_uIcc b a).norm_image_sub_le_of_norm_hasDerivWithin_le (f := J) (f' := G)
    (fun x _ => (h.d x).hasDerivWithinAt) (fun x hx => (h.le x).trans
      (mul_le_mul_of_nonneg_left ?_ h.K0)) left_mem_uIcc right_mem_uIcc
  rcases mem_uIcc.mp hx with hx | hx <;> refine abs_le.mpr ⟨?_, ?_⟩ <;>
    linarith [neg_abs_le a, neg_abs_le b, le_abs_self a, le_abs_self b, abs_nonneg a, abs_nonneg b]

/-- fundamental theorem for compositions with absolutely continuous functions -/
private lemma xcG.ftc (h : xcG G J K) {g : ℝ → ℝ} {c : ℝ} (ht : 0 ≤ t)
    (hg : IntegrableOn g (Ioc 0 t)) :
    J (c + ∫ r in Ioc 0 t, g r) =
      J c + ∫ s in Ioc 0 t, G (c + ∫ r in Ioc 0 s, g r) * g s := by
  have hg' : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hg
  let v (s : ℝ) := c + ∫ r in (0 : ℝ)..s, g r
  have hv : AbsolutelyContinuousOnInterval v 0 t :=
    (isometry_add_left c).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hg'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    h.c.continuous.continuousOn
  have hl : LipschitzOnWith C.toNNReal J (Icc (-M) M) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ => (h.d x).hasDerivWithinAt) fun x hx =>
        NNReal.coe_le_coe.mp ((hC x hx).trans (Real.le_coe_toNNReal C))
  have hi := (hl.comp_absolutelyContinuousOnInterval
    (fun s hs => abs_le.mp (hM s hs)) hv).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at hi
  have h2 : ∫ s in Ioc 0 t, deriv (J ∘ v) s =
      ∫ s in Ioc 0 t, G (c + ∫ r in Ioc 0 s, g r) * g s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hg'.ae_hasDerivAt_integral] with s hs hd
    have hsu : s ∈ uIcc 0 t := by
      rw [uIcc_of_le ht]
      exact ⟨hs.1.le, hs.2⟩
    rw [((h.d (v s)).comp s ((hd hsu 0 left_mem_uIcc).const_add c)).deriv,
      ← intervalIntegral.integral_of_le hs.1.le]
  simp only [h2, Function.comp_apply, v, intervalIntegral.integral_same, add_zero,
    intervalIntegral.integral_of_le ht] at hi
  linarith

private lemma xcG.mem (h : xcG G J K) {f : α → ℝ} (hf : MemLp f 2 μ) : MemLp
    (fun x => G (f x)) 2 μ :=
  hf.of_le_mul (h.c.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun x => h.le (f x))

private lemma xcG.int (h : xcG G J K) {f : α → ℝ} (hf : MemLp f 2 μ) : Integrable
    (fun x => J (f x)) μ := by
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun x => (h.d x).continuousAt
  refine (hf.integrable_sq.const_mul K).mono' (hc.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  simpa [h.j, mul_assoc, ← sq] using h.J_le (f x) 0

private lemma xcG.lim (h : xcG G J K) {f : ℕ → α → ℝ} {g : α → ℝ} (hl : L2Lim μ f g) :
    L2Lim μ (fun k x => G (f k x)) fun x => G (g x) := by
  refine ⟨fun k => h.mem (hl.mem k), h.mem hl.mem_lim, squeeze_zero (fun _ => n2_nonneg _)
    (fun k => ?_) (by simpa using hl.lim.const_mul K)⟩
  rw [← abs_of_nonneg h.K0, ← n2_const_mul]
  refine n2_le_of_ae (((hl.mem k).sub hl.mem_lim).const_mul K) (.of_forall fun x => ?_)
  rw [abs_mul, abs_of_nonneg h.K0]
  exact xc_lip h.c h.b _ _

private lemma xcG.J_lim (h : xcG G J K) {f : ℕ → α → ℝ} {g : α → ℝ} (hl : L2Lim μ f g) :
    Tendsto (fun k => ∫ x, J (f k x) ∂μ) atTop (𝓝 (∫ x, J (g x) ∂μ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun k => K * ((n2 μ (f k) + n2 μ g) * n2 μ fun x => f k x - g x)) atTop
      (𝓝 0) := by simpa using ((hl.n2.add_const (n2 μ g)).mul hl.lim).const_mul K
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h0
  have hn {e : α → ℝ} (he : MemLp e 2 μ) : n2 μ (fun x => |e x|) = n2 μ e :=
    congrArg ENNReal.toReal (eLpNorm_norm e he.aestronglyMeasurable)
  have ha : MemLp (fun x => |f k x|) 2 μ := (hl.mem k).abs
  have hb : MemLp (fun x => |g x|) 2 μ := hl.mem_lim.abs
  have hd : MemLp (fun x => f k x - g x) 2 μ := (hl.mem k).sub hl.mem_lim
  have hd' : MemLp (fun x => |f k x - g x|) 2 μ := hd.abs
  rw [Real.dist_eq, ← integral_sub (h.int (hl.mem k)) (h.int hl.mem_lim)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) ((imul (ha.add hb) hd').const_mul K)
    (.of_forall fun x => ?_)).trans ?_)
  · exact (h.J_le (f k x) (g x)).trans (mul_assoc _ _ _).le
  rw [integral_const_mul]
  have h3 := n2_add_le ha hb
  rw [hn (hl.mem k), hn hl.mem_lim] at h3
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_integral_mul_le (ha.add hb)
    hd').trans (mul_le_mul h3 (hn hd).le (n2_nonneg _) (add_nonneg (n2_nonneg _)
      (n2_nonneg _))))) h.K0

/-- compositions with `C¹` functions in `H¹(Ω)` -/
private lemma xcG.H1 (h : xcG G J K) {u : E d → ℝ} {Du : Fin d → E d → ℝ} (hu : H1 D u Du) :
    H1 D (fun x => G (u x)) fun i x => deriv G (u x) * Du i x := by
  obtain ⟨η, hη, h0, h1⟩ := hu.approx
  obtain ⟨φ, hφ, hae⟩ := h0.exists_ae
  have hc : Continuous (deriv G) := h.c.continuous_deriv le_rfl
  refine H1.of_lim (fun k => H1.of_smooth (h.c.comp (hη (φ k)).smooth))
    ((h.lim h0).comp hφ.tendsto_atTop) fun i => ?_
  refine (L2Lim.mul_bdd (fun k => hc.comp_aestronglyMeasurable (h0.mem (φ k)).aestronglyMeasurable)
    (fun k => .of_forall fun x => h.b _) (hae.mono fun x hx => (hc.tendsto _).comp hx)
    ((h1 i).comp hφ.tendsto_atTop)).congr (fun k => .of_forall fun x => ?_) .rfl
  exact (xc_pd_comp h.c (hη (φ k)).smooth i x).symm

private lemma xcG.pair (h : xcG G J K) {y : ℝ → E d → ℝ} {w : Fin d → ℝ → E d → ℝ}
    (hy : xcM D T y w) :
    xcM D T (fun r x => G (y r x)) fun i r x => deriv G (y r x) * w i r x :=
  ⟨h.mem hy.1, fun i => memLp_mul_bdd ((h.c.continuous_deriv le_rfl).comp_aestronglyMeasurable
    hy.1.aestronglyMeasurable) (.of_forall fun _ => h.b _) (hy.2 i)⟩

/-- chain rule in time for primitives -/
private lemma xcG.chain (h : xcG G J K) {f₀ : E d → ℝ} {g f : ℝ → E d → ℝ}
    (hp : D.IsTimePrimitive T f₀ g f) (hf₀ : MemLp f₀ 2 (om D))
    (hf : MemLp (uncurry f) 2 (Qm D T)) (ht : t ∈ Icc 0 T) :
    ∫ x in D.carrier, J (f t x) = (∫ x in D.carrier, J (f₀ x)) +
      ∫ s in Ioc 0 t, ∫ x in D.carrier, G (f s x) * g s x := by
  have hg := hp.1
  rw [cyl_eq] at hg
  have hV : uncurry f =ᵐ[Qm D T]
      uncurry fun s x => f₀ x + ∫ r in Ioc 0 s, g r x := by
    refine ta_ae_of_slice hf.aestronglyMeasurable (hf₀.aestronglyMeasurable.comp_snd.add
      (ta_meas hg measurable_const measurable_id fun s hs => ⟨le_rfl, hs.2.le⟩)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hp.2 s ⟨hs.1.le, hs.2.le⟩
  have hV' : ∀ᵐ x ∂om D, ∀ᵐ s ∂tm T, f s x = f₀ x + ∫ r in Ioc 0 s, g r x :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hV)
  have hfg : Integrable (uncurry fun s x => G (f s x) * g s x)
      ((volume.restrict (Ioc 0 t)).prod (om D)) :=
    (imul (h.mem hf) hg).mono_measure (Measure.prod_mono (ta_restrict_le le_rfl ht.2) le_rfl)
  have hi : Integrable (fun x => ∫ s in Ioc 0 t, G (f s x) * g s x) (om D) :=
    hfg.integral_prod_right
  rw [integral_integral_swap hfg, ← integral_add (h.int hf₀) hi]
  refine integral_congr_ae ?_
  filter_upwards [hp.2 t ht, hV', ta_int hg] with x h1 h2 h3
  rw [h1, h.ftc ht.1 (h3.mono_set (Ioc_subset_Ioc_right ht.2))]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [ae_mono (ta_restrict_le le_rfl ht.2) h2] with s hs
  rw [hs]

end entropy

/-- a path in `H¹(Ω)` whose time derivative `g` is square integrable and given by a functional -/
private structure xcB (D : C2Domain d) (S : ℝ) (z g : ℝ → E d → ℝ) (Dz : Fin d → ℝ → E d → ℝ)
    (Q₀ : ℝ → E d → ℝ) (Q₁ : Fin d → ℝ → E d → ℝ) : Prop where
  prim : D.IsTimePrimitive S (z 0) g z
  z0 : MemLp (z 0) 2 (om D)
  m : xcM D S z Dz
  mQ : xcM D S Q₀ Q₁
  eq : ∀ᵐ t ∂tm S, H1 D (z t) (fun i => Dz i t) ∧ ∀ η Dη, H1 D η Dη →
    (∫ x in D.carrier, g t x * η x) + pF D (Q₀ t) (fun i => Q₁ i t) η Dη = 0

section regular
variable {z g z' g' : ℝ → E d → ℝ} {Dz Dz' : Fin d → ℝ → E d → ℝ} {Q₀ Q₀' : ℝ → E d → ℝ}
  {Q₁ Q₁' : Fin d → ℝ → E d → ℝ}

private lemma xcB.gm (h : xcB D S z g Dz Q₀ Q₁) : MemLp (uncurry g) 2 (Qm D S) := by
  simpa only [cyl_eq] using h.prim.1

private lemma xcB.mono (h : xcB D T z g Dz Q₀ Q₁) (hS : S ≤ T) : xcB D S z g Dz Q₀ Q₁ :=
  ⟨⟨by simpa only [cyl_eq] using h.gm.mono_measure (ta_Qm_le hS),
    fun t ht => h.prim.2 t ⟨ht.1, ht.2.trans hS⟩⟩,
    h.z0, h.m.mono hS, h.mQ.mono hS,
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hS) le_rfl) h.eq⟩

private lemma xcB.weak (h : xcB D S z g Dz Q₀ Q₁) (ht : t ∈ Icc 0 S) : xcW D t (z 0) (z t) Q₀ Q₁ :=
  by
  intro η Dη hη
  have h1 : ∫ x in D.carrier, z t x * η x = (∫ x in D.carrier, z 0 x * η x) +
      ∫ x in D.carrier, (∫ r in Ioc 0 t, g r x) * η x := by
    rw [← integral_add (imul h.z0 hη.mem) (imul (ta_integral h.gm le_rfl ht.2).1 hη.mem)]
    refine integral_congr_ae ((h.prim.2 t ht).mono fun x hx => ?_)
    simp only [hx, add_mul]
  have h2 : xcI D t Q₀ Q₁ (fun _ => η) (fun i _ => Dη i) =
      ∫ r in Ioc 0 t, -∫ x in D.carrier, g r x * η x :=
    integral_congr_ae (ae_mono (ta_restrict_le le_rfl ht.2) (h.eq.mono fun r hr => by
      linarith [hr.2 η Dη hη]))
  rw [h1, h2, ta_swap h.gm hη.mem le_rfl ht.2, integral_neg]
  ring

private lemma xcB.ent (h : xcB D S z g Dz Q₀ Q₁) {G J : ℝ → ℝ} {K : ℝ} (hG : xcG G J K)
    (ht : t ∈ Icc 0 S) : (∫ x in D.carrier, J (z t x)) + xcI D t Q₀ Q₁
      (fun r x => G (z r x)) (fun i r x => deriv G (z r x) * Dz i r x) =
      ∫ x in D.carrier, J (z 0 x) := by
  have h2 : xcI D t Q₀ Q₁ (fun r x => G (z r x)) (fun i r x => deriv G (z r x) * Dz i r x) =
      ∫ r in Ioc 0 t, -∫ x in D.carrier, G (z r x) * g r x := by
    refine integral_congr_ae (ae_mono (ta_restrict_le le_rfl ht.2) (h.eq.mono fun r hr => ?_))
    simp only [mul_comm (G _) (g _ _)]
    linarith [hr.2 _ _ (hG.H1 hr.1)]
  rw [hG.chain h.prim h.z0 h.m.1 ht, h2, integral_neg]
  ring

private lemma xc_id : xcG (fun r => r) (fun r => r ^ 2 / 2) 1 :=
  ⟨contDiff_id, rfl, fun r => by simp, fun r => by simpa using (hasDerivAt_pow 2 r).div_const 2,
    by simp⟩

private lemma xcB.energy (h : xcB D S z g Dz Q₀ Q₁) (ht : t ∈ Icc 0 S) :
    n2 (om D) (z t) ^ 2 + 2 * xcI D t Q₀ Q₁ z Dz = n2 (om D) (z 0) ^ 2 := by
  have := h.ent xc_id ht
  simp only [deriv_id'', one_mul, integral_div, ← n2_sq h.z0,
    ← n2_sq (prim_memLp h.prim h.z0 ht)] at this
  linarith

private lemma xcB.sub (h : xcB D S z g Dz Q₀ Q₁) (h' : xcB D S z' g' Dz' Q₀' Q₁') :
    xcB D S (fun t x => z t x - z' t x) (fun t x => g t x - g' t x)
      (fun i t x => Dz i t x - Dz' i t x) (fun t x => Q₀ t x - Q₀' t x)
      fun i t x => Q₁ i t x - Q₁' i t x := by
  refine ⟨⟨by rw [cyl_eq]; exact h.gm.sub h'.gm, fun t ht => ?_⟩, h.z0.sub h'.z0,
    h.m.sub h'.m, h.mQ.sub h'.mQ, ?_⟩
  · filter_upwards [h.prim.2 t ht, h'.prim.2 t ht, ta_int h.gm, ta_int h'.gm] with x h1 h2 h3 h4
    have hs : Ioc 0 t ⊆ Ioc 0 S := Ioc_subset_Ioc_right ht.2
    rw [h1, h2, integral_sub (h3.mono_set hs) (h4.mono_set hs)]
    ring
  · filter_upwards [h.eq, h'.eq, slice_memLp h.gm, slice_memLp h'.gm, h.mQ.ae, h'.mQ.ae]
      with t h1 h2 h3 h4 h5 h6
    refine ⟨h1.1.sub h2.1, fun η Dη hη => ?_⟩
    rw [xc_pF_sub h5 h6 ⟨hη.mem, hη.memD⟩]
    simp only [sub_mul]
    rw [integral_sub (imul h3 hη.mem) (imul h4 hη.mem)]
    linarith [h1.2 η Dη hη, h2.2 η Dη hη]

end regular

/-- a path in `H¹(Ω)` whose time derivative is a functional, integrated in time -/
private structure xcP (D : C2Domain d) (T : ℝ) (y₀ : E d → ℝ) (y : ℝ → E d → ℝ)
    (Dy : Fin d → ℝ → E d → ℝ)
    (P₀ : ℝ → E d → ℝ) (P₁ : Fin d → ℝ → E d → ℝ) : Prop where
  i0 : MemLp y₀ 2 (om D)
  m : xcM D T y Dy
  mP : xcM D T P₀ P₁
  h1 : ∀ᵐ t ∂tm T, H1 D (y t) fun i => Dy i t
  eq : ∀ᵐ t ∂tm T, xcW D t y₀ (y t) P₀ P₁

private lemma xc_ae_shift {p : ℝ → Prop} (h : ∀ᵐ t ∂tm T, p t) {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ t ∂tm (T - k), p (t + k) := by
  have h2 := (measurePreserving_add_right volume k).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioo).mp h)
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (h2.mono fun t ht hT =>
    ht ⟨by linarith [hT.1], by linarith [hT.2]⟩)

section path
variable {y₀ : E d → ℝ} {y : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ} {P₀ : ℝ → E d → ℝ}
  {P₁ : Fin d → ℝ → E d → ℝ}

/-- time averages of a path are regular -/
private lemma xcP.averaged (h : xcP D T y₀ y Dy P₀ P₁) {k : ℝ} (hk : 0 < k) (hkT : k < T) :
    xcB D (T - k) (avg k y) (fun t x => k⁻¹ * (y (t + k) x - y t x)) (fun i => avg k (Dy i))
      (avg k P₀) fun i => avg k (P₁ i) := by
  have hle : tm (T - k) ≤ tm T := Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith)) le_rfl
  have hM {f : ℝ → E d → ℝ} {g : Fin d → ℝ → E d → ℝ} (h : xcM D T f g) :
      xcM D (T - k) (avg k f) fun i => avg k (g i) :=
    ⟨(avg_memLp h.1 hk hkT).1, fun i => (avg_memLp (h.2 i) hk hkT).1⟩
  refine ⟨avg_prim h.m.1 hk hkT, (avg_slice h.m.1 hk le_rfl (by linarith)).1, hM h.m, hM h.mP, ?_⟩
  filter_upwards [ae_mono hle h.eq, xc_ae_shift h.eq hk.le, ae_mono hle (slice_memLp h.m.1),
    xc_ae_shift (slice_memLp h.m.1) hk.le, ae_restrict_mem measurableSet_Ioo,
    slice_H1 (fun i => avg_sliceDeriv (sliceDeriv_iff.mpr ⟨h.m.1, h.m.2 i, h.h1.mono fun t ht =>
      ht.weak i⟩) hk hkT) (hM h.m).1] with t h1 h2 h3 h4 ht h0
  refine ⟨h0, fun η Dη hη => ?_⟩
  have htT : t + k ≤ T := by linarith [ht.2]
  have h5 : ∫ x in D.carrier, k⁻¹ * (y (t + k) x - y t x) * η x =
      k⁻¹ * ((∫ x in D.carrier, y (t + k) x * η x) - ∫ x in D.carrier, y t x * η x) := by
    simp only [mul_assoc, sub_mul]
    rw [integral_const_mul, integral_sub (imul h4 hη.mem) (imul h3 hη.mem)]
  have h7 := ta_split (xc_int h.mP (xc_cst hη)) le_rfl ht.1.le (by linarith : t ≤ t + k) htT
  have ha {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) := xb_pF_time h.mP.1 h.mP.2 hη.mem hη.memD hrT
  have h8 := (ae_all_iff.mpr fun i => ta_int (h.mP.2 i))
  have h6 : pF D (avg k P₀ t) (fun i => avg k (P₁ i) t) η Dη = k⁻¹ *
      (xcI D (t + k) P₀ P₁ (fun _ => η) (fun i _ => Dη i) -
        xcI D t P₀ P₁ (fun _ => η) fun i _ => Dη i) := by
    rw [xcI, xcI, ha (ht.1.le.trans (by linarith)) htT, ha ht.1.le (by linarith), ← xc_pF_sub
      ⟨(ta_integral h.mP.1 le_rfl htT).1, fun i => (ta_integral (h.mP.2 i) le_rfl htT).1⟩
      ⟨(ta_integral h.mP.1 le_rfl (by linarith)).1, fun i => (ta_integral (h.mP.2 i) le_rfl
        (by linarith)).1⟩ ⟨hη.mem, hη.memD⟩, pF, pF, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ta_int h.mP.1, h8] with x h9 h10
    simp only [avg, ta_split h9 le_rfl ht.1.le (by linarith : t ≤ t + k) htT,
      fun i => ta_split (h10 i) le_rfl ht.1.le (by linarith : t ≤ t + k) htT, add_sub_cancel_left,
      mul_add, Finset.mul_sum, mul_assoc]
  rw [h5, h6, ← mul_add]
  exact mul_eq_zero_of_right _ (by linarith [h1 η Dη hη, h2 η Dη hη])
end path

section complete
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}

private lemma xc_pair_zero {g : α → ℝ} (h : L2Lim μ f g) :
    Tendsto (fun p : ℕ × ℕ => n2 μ fun x => f p.1 x - f p.2 x) atTop (𝓝 0) := by
  have hl : Tendsto (fun p : ℕ × ℕ => n2 μ (fun x => f p.1 x - g x) + n2 μ fun x => f p.2 x - g x)
      atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa using (h.lim.comp tendsto_fst).add (h.lim.comp tendsto_snd)
  refine squeeze_zero (fun _ => n2_nonneg _) (fun p => ?_) hl
  refine le_trans (le_of_eq ?_) (n2_sub_le ((h.mem p.1).sub h.mem_lim) ((h.mem p.2).sub h.mem_lim))
  exact congrArg _ (funext fun x => by simp)

/-- completeness of `L²` -/
private lemma xc_complete (hf : ∀ k, MemLp (f k) 2 μ)
    (h : Tendsto (fun p : ℕ × ℕ => n2 μ fun x => f p.1 x - f p.2 x) atTop (𝓝 0)) :
    ∃ g, L2Lim μ f g := by
  have hd {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      dist (ha.toLp a) (hb.toLp b) = n2 μ fun x => a x - b x := by
    rw [dist_eq_norm, ← MemLp.toLp_sub]
    exact (n2_eq_norm (ha.sub hb)).symm
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (u := fun k => (hf k).toLp (f k))
    (cauchySeq_iff_tendsto_dist_atTop_0.mpr
    (h.congr fun p => (hd (hf p.1) (hf p.2)).symm))
  refine ⟨g, hf, Lp.memLp g, (tendsto_iff_dist_tendsto_zero.mp hg).congr fun k => ?_⟩
  rw [← hd (hf k) (Lp.memLp g), Lp.toLp_coeFn]
end complete

/-- almost all slices converge along a common subsequence -/
private lemma xc_slices {ι : Type*} [Finite ι] {z : ι → ℕ → ℝ → E d → ℝ} {y : ι → ℝ → E d → ℝ}
    (h : ∀ i, L2Lim (Qm D S) (fun k => uncurry (z i k)) (uncurry (y i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ t ∂tm S, ∀ i, L2Lim (om D) (fun k => z i (φ k) t) (y i t) := by
  have hm (i : ι) (k : ℕ) : MemLp (uncurry fun t x => z i k t x - y i t x) 2 (Qm D S) :=
    ((h i).mem k).sub (h i).mem_lim
  obtain ⟨φ, hφ, hφ'⟩ := L2Lim.exists_ae_fin (μ := tm S) (g := fun _ _ => 0)
    (f := fun i k t => n2 (om D) fun x => z i k t x - y i t x)
    fun i => ⟨fun k => n2_slice_memLp (hm i k), MemLp.zero', (h i).lim.congr fun k => by
      simp only [sub_zero]
      exact (n2_slice (hm i k)).symm⟩
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hφ', ae_all_iff.mpr fun i => slice_memLp (h i).mem_lim,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => slice_memLp ((h i).mem k)] with t h2 h3 h4 i
  exact ⟨fun k => h4 i (φ k), h3 i, h2 i⟩

section path
variable {y₀ : E d → ℝ} {y : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ} {P₀ : ℝ → E d → ℝ}
  {P₁ : Fin d → ℝ → E d → ℝ}

/-- regular approximation of a path, with convergence of every slice -/
private lemma xc_reg (h : xcP D T y₀ y Dy P₀ P₁) (hS : 0 < S) (hST : S < T) :
    ∃ (z g : ℕ → ℝ → E d → ℝ) (Dz : ℕ → Fin d → ℝ → E d → ℝ) (Q₀ : ℕ → ℝ → E d → ℝ)
      (Q₁ : ℕ → Fin d → ℝ → E d → ℝ) (L : ℝ → E d → ℝ),
      (∀ k, xcB D S (z k) (g k) (Dz k) (Q₀ k) (Q₁ k)) ∧ xcL D S z Dz y Dy ∧ xcL D S Q₀ Q₁ P₀ P₁ ∧
      (∀ᵐ q ∂Qm D S, Tendsto (fun k => uncurry (z k) q) atTop
        (𝓝 (uncurry y q))) ∧ ∀ t ∈ Icc 0 S, L2Lim (om D) (fun k => z k t) (L t) ∧
          xcW D t y₀ (L t) P₀ P₁ := by
  obtain ⟨u, hu, hu', -⟩ := ta_seq hST (hS.trans hST) (p := fun _ => True) (.of_forall fun _ => ⟨⟩)
  obtain ⟨φ, hφ, hsl⟩ := xc_slices (ι := Unit) (z := fun _ k => avg (u k) y) (y := fun _ => y)
    fun _ => ta_avg_L2Lim h.m.1 hST hu hu'
  obtain ⟨ψ, hψ, hae⟩ := ((ta_avg_L2Lim h.m.1 hST hu hu').comp hφ.tendsto_atTop).exists_ae
  have hv' (k : ℕ) := hu' (φ (ψ k))
  have hl {f : ℝ → E d → ℝ} (hf : MemLp (uncurry f) 2 (Qm D T)) := ta_avg_L2Lim hf hST
    (hu.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)) hv'
  set v := fun k => u (φ (ψ k))
  have hreg (k : ℕ) := (h.averaged (hv' k).1 (hv' k).2.1).mono (hv' k).2.2
  have lz : xcL D S (fun k => avg (v k) y) (fun k i => avg (v k) (Dy i)) y Dy :=
    ⟨hl h.m.1, fun i => hl (h.m.2 i)⟩
  have lP : xcL D S (fun k => avg (v k) P₀) (fun k i => avg (v k) (P₁ i)) P₀ P₁ :=
    ⟨hl h.mP.1, fun i => hl (h.mP.2 i)⟩
  have hne : (MeasureTheory.ae (tm S)).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simpa using hS
  have heq : ∀ᵐ t ∂tm S, xcW D t y₀ (y t) P₀ P₁ :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hST.le) le_rfl) h.eq
  have hIoo : ∀ᵐ t ∂tm S, t ∈ Ioo 0 S := ae_restrict_mem measurableSet_Ioo
  obtain ⟨s, hs1, hs2, hs⟩ := (hsl.and (heq.and hIoo)).exists
  have hs' : s ∈ Icc 0 S := ⟨hs.1.le, hs.2.le⟩
  have hsv : L2Lim (om D) (fun k => avg (v k) y s) (y s) := (hs1 ⟨⟩).comp hψ.tendsto_atTop
  have hC (t : ℝ) (ht : t ∈ Icc 0 S) : ∃ L, L2Lim (om D) (fun k => avg (v k) y t) L := by
    refine xc_complete (fun k => prim_memLp (hreg k).prim (hreg k).z0 ht) ?_
    have hl := ((xc_pair_zero hsv).pow 2).add ((((xc_pair_zero lP.1).mul (xc_pair_zero lz.1)).add
      (tendsto_finsetSum Finset.univ fun i _ => (xc_pair_zero (lP.2 i)).mul
        (xc_pair_zero (lz.2 i)))).const_mul 4)
    have hq : Tendsto (fun p : ℕ × ℕ => (n2 (om D) fun x => avg (v p.1) y t x -
        avg (v p.2) y t x) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun p => ?_) (by simpa using hl)
      have hd := (hreg p.1).sub (hreg p.2)
      have b1 := (abs_le.mp (xc_pair_le hd.mQ hd.m ht.2)).1
      have b2 := (abs_le.mp (xc_pair_le hd.mQ hd.m hs'.2)).2
      have e1 := hd.energy ht
      have e2 := hd.energy hs'
      simp only [Function.uncurry_def] at b1 b2 ⊢
      linarith
    simpa only [Real.sqrt_sq (n2_nonneg _), Real.sqrt_zero] using hq.sqrt
  choose! L hL using hC
  refine ⟨_, _, _, _, _, L, hreg, lz, lP, hae, fun t ht => ⟨hL t ht, fun η Dη hη => ?_⟩⟩
  have hw {t : ℝ} (ht : t ∈ Icc 0 S) {l : E d → ℝ}
      (hl : L2Lim (om D) (fun k => avg (v k) y t) l) :=
    ((hl.integral_mul (L2Lim.const hη.mem)).add (xc_pair_lim lP (V := fun _ _ => η)
      (W := fun _ i _ => Dη i) ⟨L2Lim.const (xc_cst hη).1, fun i => L2Lim.const ((xc_cst hη).2 i)⟩
      ht.2)).congr fun k => (hreg k).weak ht η Dη hη
  exact (tendsto_nhds_unique (hw ht (hL t ht)) (hw hs' hsv)).trans (hs2 η Dη hη)

private lemma xcW.uniq {a b : E d → ℝ} (h : xcW D t y₀ a P₀ P₁) (h' : xcW D t y₀ b P₀ P₁)
    (ha : MemLp a 2 (om D)) (hb : MemLp b 2 (om D)) : a =ᵐ[om D] b :=
  ae_eq_of_test ha hb fun ψ hψ => by
    have hη := H1.of_smooth (D := D) (C1c.of_test hψ).smooth
    linarith [h _ _ hη, h' _ _ hη]

private lemma xcW.zero {a : E d → ℝ} (h : xcW D 0 y₀ a P₀ P₁) (ha : MemLp a 2 (om D))
    (hy : MemLp y₀ 2 (om D)) : a =ᵐ[om D] y₀ :=
  h.uniq (fun η Dη _ => by simp) ha hy

variable {G J : ℝ → ℝ} {K : ℝ}

/-- the chain rule at one time -/
private def xcE (D : C2Domain d) (t : ℝ) (y₀ : E d → ℝ) (y : ℝ → E d → ℝ) (Dy : Fin d → ℝ → E d → ℝ)
    (P₀ : ℝ → E d → ℝ) (P₁ : Fin d → ℝ → E d → ℝ) (G J : ℝ → ℝ) : Prop :=
  (∫ x in D.carrier, J (y t x)) + xcI D t P₀ P₁ (fun r x => G (y r x))
    (fun i r x => deriv G (y r x) * Dy i r x) = ∫ x in D.carrier, J (y₀ x)

/-- chain rule for paths before the final time -/
private lemma xc_ent0 (h : xcP D T y₀ y Dy P₀ P₁) (hG : xcG G J K) (hS : 0 < S) (hST : S < T)
    (hm : MemLp (y S) 2 (om D)) (heq : xcW D S y₀ (y S) P₀ P₁) : xcE D S y₀ y Dy P₀ P₁ G J := by
  obtain ⟨z, g, Dz, Q₀, Q₁, L, hR, lz, lQ, ae, lL⟩ := xc_reg h hS hST
  obtain ⟨a1, a2⟩ := lL S ⟨hS.le, le_rfl⟩
  obtain ⟨b1, b2⟩ := lL 0 ⟨le_rfl, hS.le⟩
  have hc : Continuous (deriv G) := hG.c.continuous_deriv le_rfl
  have l1 := (hG.J_lim a1).add (xc_pair_lim lQ (V := fun k r x => G (z k r x))
    (W := fun k i r x => deriv G (z k r x) * Dz k i r x) (v := fun r x => G (y r x))
    (w := fun i r x => deriv G (y r x) * Dy i r x) ⟨hG.lim lz.1, fun i => L2Lim.mul_bdd
      (fun k => hc.comp_aestronglyMeasurable (lz.1.mem k).aestronglyMeasurable)
      (fun k => .of_forall fun q => hG.b _) (ae.mono fun q hq => (hc.tendsto _).comp hq) (lz.2 i)⟩
    (le_refl S))
  have := tendsto_nhds_unique (l1.congr fun k => (hR k).ent hG ⟨hS.le, le_rfl⟩) (hG.J_lim b1)
  have e1 : ∫ x in D.carrier, J (L S x) = ∫ x in D.carrier, J (y S x) :=
    integral_congr_ae ((a2.uniq heq a1.mem_lim hm).fun_comp J)
  have e2 : ∫ x in D.carrier, J (L 0 x) = ∫ x in D.carrier, J (y₀ x) :=
    integral_congr_ae ((b2.zero b1.mem_lim h.i0).fun_comp J)
  rwa [e1, e2] at this

/-! #### Reversal of time -/
private lemma xc_rev_mp (T : ℝ) : MeasurePreserving (fun t : ℝ => T - t) (tm T) (tm T) := by
  have h := (Measure.measurePreserving_sub_left volume T).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := T))
  rwa [show (fun t : ℝ => T - t) ⁻¹' Ioo 0 T = Ioo 0 T by simp] at h

private lemma xc_rev_mem {f : ℝ → E d → ℝ} (hf : MemLp (uncurry f) 2 (Qm D T)) :
    MemLp (uncurry fun t => f (T - t)) 2 (Qm D T) :=
  hf.comp_measurePreserving ((xc_rev_mp T).prod (MeasurePreserving.id (om D)))

private lemma xc_rev_int {v : ℝ → E d → ℝ} {w : Fin d → ℝ → E d → ℝ} (h : xcM D T P₀ P₁)
    (hv : xcM D T v w) (ht : t ∈ Icc 0 T) :
    xcI D t (fun r x => -P₀ (T - r) x) (fun i r x => -P₁ i (T - r) x) (fun r => v (T - r))
      (fun i r => w i (T - r)) = xcI D (T - t) P₀ P₁ v w - xcI D T P₀ P₁ v w := by
  have h1 (r : ℝ) : pF D (fun x => -P₀ r x) (fun i x => -P₁ i r x) (v r) (fun i => w i r) =
      -pF D (P₀ r) (fun i => P₁ i r) (v r) fun i => w i r := by
    rw [pF, pF, ← integral_neg]
    simp only [neg_mul, Finset.sum_neg_distrib, neg_add]
  rw [xcI, xcI, xcI, ta_split (xc_int h hv) le_rfl (by linarith [ht.2]) (by linarith [ht.1] :
    T - t ≤ T) le_rfl]
  simp only [h1, integral_neg]
  rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_comp_sub_left (fun r =>
    pF D (P₀ r) (fun i => P₁ i r) (v r) fun i => w i r) T, sub_zero,
    intervalIntegral.integral_of_le (by linarith [ht.1])]
  ring

/-- chain rule for paths, for every time -/
private lemma xc_ent (h : xcP D T y₀ y Dy P₀ P₁) (hG : xcG G J K)
    (hm : ∀ t ∈ Icc 0 T, MemLp (y t) 2 (om D)) (heq : ∀ t ∈ Icc 0 T, xcW D t y₀ (y t) P₀ P₁)
    (ht : t ∈ Icc 0 T) : xcE D t y₀ y Dy P₀ P₁ G J := by
  rcases ht.1.eq_or_lt with rfl | h0
  · have e1 : ∫ x in D.carrier, J (y 0 x) = ∫ x in D.carrier, J (y₀ x) :=
      integral_congr_ae (((heq 0 ht).zero (hm 0 ht) h.i0).fun_comp J)
    simp [xcE, e1]
  rcases ht.2.lt_or_eq with h1 | rfl
  · exact xc_ent0 h hG h0 h1 (hm t ht) (heq t ht)
  have hS : t / 2 ∈ Icc 0 t := ⟨by linarith, by linarith⟩
  have hsub (s : ℝ) (hs : s ∈ Icc 0 t) : t - s ∈ Icc 0 t :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev (s : ℝ) (hs : s ∈ Icc 0 t) : xcW D s (y t) (y (t - s)) (fun r x => -P₀ (t - r) x)
      fun i r x => -P₁ i (t - r) x := fun η Dη hη => by
    have := xc_rev_int h.mP (xc_cst hη) hs
    linarith [heq t ht η Dη hη, heq (t - s) (hsub s hs) η Dη hη]
  have hP : xcP D t (y t) (fun s => y (t - s)) (fun i s => Dy i (t - s))
      (fun s x => -P₀ (t - s) x) (fun i s x => -P₁ i (t - s) x) :=
    ⟨hm t ht, ⟨xc_rev_mem h.m.1, fun i => xc_rev_mem (h.m.2 i)⟩, ⟨(xc_rev_mem h.mP.1).neg,
      fun i => (xc_rev_mem (h.mP.2 i)).neg⟩, (xc_rev_mp t).quasiMeasurePreserving.ae h.h1,
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs => hrev s ⟨hs.1.le, hs.2.le⟩⟩
  have e1 := xc_ent0 h hG (by linarith) (by linarith) (hm _ hS) (heq _ hS)
  have e2 := xc_ent0 hP hG (S := t / 2) (by linarith) (by linarith) (hm _ (hsub _ hS)) (hrev _ hS)
  have e3 := xc_rev_int h.mP (hG.pair h.m) hS
  simp only [xcE, sub_half] at e1 e2 e3 ⊢
  linarith
end path

/-! #### Solutions of the parabolic problem as paths -/
section psol
variable {κ cS : ℝ} {N : Fin d → E d → ℝ} {y₀ : E d → ℝ} {F₀ y v : ℝ → E d → ℝ}
  {F₁ Dy w : Fin d → ℝ → E d → ℝ}

/-- zeroth-order part of the residual -/
private noncomputable abbrev xcR (κ : ℝ) (N : Fin d → E d → ℝ) (F₀ y : ℝ → E d → ℝ)
    (Dy : Fin d → ℝ → E d → ℝ) (r : ℝ) (x : E d) : ℝ :=
  xb_c0 κ N (y r x) (fun i => Dy i r x) x - F₀ r x

/-- first-order part of the residual -/
private abbrev xcS (κ : ℝ) (N : Fin d → E d → ℝ) (F₁ : Fin d → ℝ → E d → ℝ) (y : ℝ → E d → ℝ)
    (Dy : Fin d → ℝ → E d → ℝ) (i : Fin d) (r : ℝ) (x : E d) : ℝ :=
  xb_c1 κ N (y r x) (fun i => Dy i r x) i x - F₁ i r x

private lemma xc_c_symm (κ : ℝ) (N : Fin d → E d → ℝ) (u v : ℝ) (Du Dv : Fin d → ℝ) (x : E d) :
    u * xb_c0 κ N v Dv x + ∑ i, Du i * xb_c1 κ N v Dv i x =
      xb_c0 κ N u Du x * v + ∑ i, xb_c1 κ N u Du i x * Dv i := by
  simp only [xb_c0, xb_c1, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
    mul_add]
  have h1 : ∑ i, κ * (N i x * Du i) * v = ∑ i, Du i * (κ * (N i x * v)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ i, κ * (u * partialDeriv i (N i) x) * v =
      ∑ i, u * (κ * (v * partialDeriv i (N i) x)) := Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ i, κ * (N i x * u) * Dv i = ∑ i, u * (κ * (N i x * Dv i)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3]
  ring

private lemma xc_c0_int {μ : Measure ℝ} {κ : ℝ} {N : Fin d → E d → ℝ} {f : ℝ → ℝ}
    {Df : Fin d → ℝ → ℝ}
    (hf : Integrable f μ) (hD : ∀ i, Integrable (Df i) μ) (x : E d) :
    Integrable (fun r => xb_c0 κ N (f r) (fun i => Df i r) x) μ ∧
    ∫ r, xb_c0 κ N (f r) (fun i => Df i r) x ∂μ =
      xb_c0 κ N (∫ r, f r ∂μ) (fun i => ∫ r, Df i r ∂μ) x := by
  have h1 (i : Fin d) := ((hD i).const_mul (N i x)).add (hf.mul_const (partialDeriv i (N i) x))
  have h2 := integrable_finsetSum Finset.univ fun i _ => h1 i
  refine ⟨hf.add (h2.const_mul κ), ?_⟩
  refine (integral_add hf (h2.const_mul κ)).trans ?_
  rw [integral_const_mul, xb_c0]
  refine congrArg (fun s => _ + κ * s) ?_
  refine (integral_finsetSum _ fun i _ => h1 i).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (integral_add ((hD i).const_mul (N i x)) (hf.mul_const _)).trans ?_
  rw [integral_const_mul, integral_mul_const]

private lemma xc_c1_int {μ : Measure ℝ} {κ : ℝ} {N : Fin d → E d → ℝ} {f : ℝ → ℝ}
    {Df : Fin d → ℝ → ℝ}
    (hf : Integrable f μ) (hD : ∀ i, Integrable (Df i) μ) (i : Fin d) (x : E d) :
    Integrable (fun r => xb_c1 κ N (f r) (fun i => Df i r) i x) μ ∧
    ∫ r, xb_c1 κ N (f r) (fun i => Df i r) i x ∂μ =
      xb_c1 κ N (∫ r, f r ∂μ) (fun i => ∫ r, Df i r ∂μ) i x := by
  have h1 := (hf.const_mul (N i x)).const_mul κ
  refine ⟨(hD i).add h1, ?_⟩
  refine (integral_add (hD i) h1).trans ?_
  rw [integral_const_mul, integral_const_mul, xb_c1]

private lemma xc_c (hN : NF D N cS) (h : xcM D T y Dy) : xcM D T
    (fun r x => xb_c0 κ N (y r x) (fun i => Dy i r x) x)
    fun i r x => xb_c1 κ N (y r x) (fun i => Dy i r x) i x :=
  xcb_mem hN h.1 h.2

private lemma xc_aF (u v : E d → ℝ) (Du Dv : Fin d → E d → ℝ) : aF D κ N u Du v Dv =
    pF D (fun x => xb_c0 κ N (u x) (fun i => Du i x) x)
      (fun i x => xb_c1 κ N (u x) (fun i => Du i x) i x) v Dv :=
  congrArg _ (funext fun x => (xb_c_eq κ N u v Du Dv x).symm)

/-- the equation in terms of the residual -/
private lemma xc_conv (hN : NF D N cS) (hF : xcM D T F₀ F₁) (h : xcM D T y Dy) (hv : xcM D T v w)
    (ht : t ≤ T) : xcI D t (xcR κ N F₀ y Dy) (xcS κ N F₁ y Dy) v w =
      (∫ r in Ioc 0 t, aF D κ N (y r) (fun i => Dy i r) (v r) fun i => w i r) -
        xcI D t F₀ F₁ v w := by
  simp only [xc_aF]
  exact xc_int_sub (xc_c hN h) hF hv ht

private lemma xc_eq (hN : NF D N cS) (hF : xcM D T F₀ F₁) (h : PSol D T κ N y₀ F₀ F₁ y Dy)
    (ht : t ∈ Icc 0 T) : xcW D t y₀ (y t) (xcR κ N F₀ y Dy) (xcS κ N F₁ y Dy) := fun η Dη hη => by
  rw [xc_conv hN hF ⟨h.mem, h.memD⟩ (xc_cst hη) ht.2]
  linarith [h.eq t ht η Dη hη]

private lemma xc_path (hN : NF D N cS) (hy₀ : MemLp y₀ 2 (om D)) (hF : xcM D T F₀ F₁)
    (h : PSol D T κ N y₀ F₀ F₁ y Dy) : xcP D T y₀ y Dy (xcR κ N F₀ y Dy) (xcS κ N F₁ y Dy) :=
  ⟨hy₀, ⟨h.mem, h.memD⟩, (xc_c hN ⟨h.mem, h.memD⟩).sub hF, h.h1,
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => xc_eq hN hF h ⟨ht.1.le, ht.2.le⟩⟩

private lemma xc_c_sub (u u' : ℝ) (p p' : Fin d → ℝ) (x : E d) :
    xb_c0 κ N (u - u') (fun i => p i - p' i) x = xb_c0 κ N u p x - xb_c0 κ N u' p' x ∧
    ∀ i, xb_c1 κ N (u - u') (fun i => p i - p' i) i x =
      xb_c1 κ N u p i x - xb_c1 κ N u' p' i x := by
  refine ⟨?_, fun i => by simp only [xb_c1]; ring⟩
  simp only [xb_c0, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring
end psol

private lemma PSol.sub {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {y₀ y₀' : E d → ℝ}
    (hy₀ : MemLp y₀ 2 (om D)) (hy₀' : MemLp y₀' 2 (om D)) {F₀ F₀' y y' : ℝ → E d → ℝ}
    {F₁ F₁' Dy Dy' : Fin d → ℝ → E d → ℝ} (hF₀ : MemLp (uncurry F₀) 2 (Qm D T))
    (hF₀' : MemLp (uncurry F₀') 2 (Qm D T))
    (hF₁ : ∀ i, MemLp (uncurry (F₁ i)) 2 (Qm D T))
    (hF₁' : ∀ i, MemLp (uncurry (F₁' i)) 2 (Qm D T))
    (h : PSol D T κ N y₀ F₀ F₁ y Dy) (h' : PSol D T κ N y₀' F₀' F₁' y' Dy') :
    PSol D T κ N (fun x => y₀ x - y₀' x) (fun t x => F₀ t x - F₀' t x)
      (fun i t x => F₁ i t x - F₁' i t x) (fun t x => y t x - y' t x)
      fun i t x => Dy i t x - Dy' i t x := by
  have hm : xcM D T y Dy := ⟨h.mem, h.memD⟩
  have hm' : xcM D T y' Dy' := ⟨h'.mem, h'.memD⟩
  refine ⟨(hm.sub hm').1, (hm.sub hm').2, ?_, fun t ht => (h.slice t ht).sub (h'.slice t ht),
    fun t ht η Dη hη => ?_⟩
  · filter_upwards [h.h1, h'.h1] with t h1 h2
    exact h1.sub h2
  have e1 := xc_int_sub ⟨hF₀, hF₁⟩ ⟨hF₀', hF₁'⟩ (xc_cst hη) ht.2
  have e2 := xc_int_sub (xc_c (κ := κ) hN hm) (xc_c (κ := κ) hN hm') (xc_cst hη) ht.2
  have h1 := h.eq t ht η Dη hη
  have h2 := h'.eq t ht η Dη hη
  simp only [xc_aF, (xc_c_sub _ _ _ _ _).1, (xc_c_sub _ _ _ _ _).2, sub_mul, xcI] at e1 e2 h1 h2 ⊢
  rw [integral_sub (imul (h.slice t ht) hη.mem) (imul (h'.slice t ht) hη.mem),
    integral_sub (imul hy₀ hη.mem) (imul hy₀' hη.mem), e1, e2]
  linarith

/-- chain rule: `J' = G` with `G` a `C¹` function with bounded derivative -/
private lemma psol_entropy {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hκ : 0 ≤ κ)
    (hT : 0 < T)
    {y₀ : E d → ℝ} (hy₀ : MemLp y₀ 2 (om D)) {F₀ y : ℝ → E d → ℝ} {F₁ Dy : Fin d → ℝ → E d → ℝ}
    (hF₀ : MemLp (uncurry F₀) 2 (Qm D T))
    (hF₁ : ∀ i, MemLp (uncurry (F₁ i)) 2 (Qm D T))
    (h : PSol D T κ N y₀ F₀ F₁ y Dy) {G J : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0) {K : ℝ}
    (hK : ∀ r, |deriv G r| ≤ K) (hJ : ∀ r, HasDerivAt J (G r) r) (hJ0 : J 0 = 0) :
    ∀ t ∈ Icc 0 T, (∫ x in D.carrier, J (y t x)) - (∫ x in D.carrier, J (y₀ x)) +
      ∫ r in Ioc 0 t, aF D κ N (y r) (fun i => Dy i r) (fun x => G (y r x))
        (fun i x => deriv G (y r x) * Dy i r x) =
      ∫ r in Ioc 0 t, pF D (F₀ r) (fun i => F₁ i r) (fun x => G (y r x))
        fun i x => deriv G (y r x) * Dy i r x := by
  intro t ht
  have _ := hκ
  have _ := hT
  have hG : xcG G J K := ⟨hG, hG0, hK, hJ, hJ0⟩
  have h1 := xc_ent (xc_path hN hy₀ ⟨hF₀, hF₁⟩ h) hG h.slice
    (fun t ht => xc_eq hN ⟨hF₀, hF₁⟩ h ht) ht
  rw [xcE, xc_conv hN ⟨hF₀, hF₁⟩ ⟨h.mem, h.memD⟩ (hG.pair ⟨h.mem, h.memD⟩) ht.2] at h1
  linarith

/-! #### Existence -/
section existence
variable {κ cS : ℝ} {N : Fin d → E d → ℝ} {y₀ : E d → ℝ} {F₀ y : ℝ → E d → ℝ}
  {F₁ Dy : Fin d → ℝ → E d → ℝ}

/-- a path solves the problem on shorter intervals, after a change on a null set of times -/
private lemma xc_psol_of (hN : NF D N cS) (hF : xcM D T F₀ F₁)
    (h : xcP D T y₀ y Dy (xcR κ N F₀ y Dy) (xcS κ N F₁ y Dy)) (hS : 0 < S) (hST : S < T) :
    ∃ y', PSol D S κ N y₀ F₀ F₁ y' Dy := by
  classical
  obtain ⟨_, _, _, _, _, L, _, _, _, _, hL⟩ := xc_reg h hS hST
  have hle : tm S ≤ tm T := Measure.restrict_mono (Ioo_subset_Ioo_right hST.le) le_rfl
  have hm := h.m.mono hST.le
  let y' (t : ℝ) : E d → ℝ := if y t =ᵐ[om D] L t then y t else L t
  have h1 (t : ℝ) : y' t =ᵐ[om D] L t := by
    unfold y'
    split_ifs with hc
    exacts [hc, .rfl]
  have h2 : ∀ᵐ t ∂tm S, y' t = y t := by
    filter_upwards [ae_mono hle h.eq, slice_memLp hm.1, ae_restrict_mem measurableSet_Ioo]
      with t h3 h4 h5
    obtain ⟨a, b⟩ := hL t ⟨h5.1.le, h5.2.le⟩
    exact ite_eq_left (h3.uniq b h4 a.mem_lim)
  refine ⟨y', hm.1.ae_eq ((Measure.quasiMeasurePreserving_fst.ae h2).mono fun q hq =>
    (congrFun hq q.2).symm), hm.2, ?_, fun t ht => (hL t ht).1.mem_lim.ae_eq (h1 t).symm,
    fun t ht η Dη hη => ?_⟩
  · filter_upwards [h2, ae_mono hle h.h1] with t h4 h5
    rwa [h4]
  have e1 : ∫ x in D.carrier, y' t x * η x = ∫ x in D.carrier, L t x * η x :=
    integral_congr_ae ((h1 t).mono fun x hx => by simp only [hx])
  have e2 : ∫ r in Ioc 0 t, aF D κ N (y' r) (fun i => Dy i r) η Dη =
      ∫ r in Ioc 0 t, aF D κ N (y r) (fun i => Dy i r) η Dη :=
    integral_congr_ae (ae_mono (ta_restrict_le le_rfl ht.2) (h2.mono fun r hr => by simp only [hr]))
  have e3 := (hL t ht).2 η Dη hη
  rw [xc_conv hN hF h.m (xc_cst hη) (ht.2.trans hST.le)] at e3
  rw [e1, e2]
  linarith

/-- extension of the data by zero -/
private lemma xc_ext (hTS : T ≤ S) (hF : xcM D T F₀ F₁) :
    xcM D S ((Iio T).indicator F₀) fun i => (Iio T).indicator (F₁ i) := by
  have key {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
      MemLp (uncurry ((Iio T).indicator F)) 2 (Qm D S) := by
    have h1 : uncurry ((Iio T).indicator F) =
        (Iio T ×ˢ (univ : Set (E d))).indicator (uncurry F) := by
      ext ⟨t, x⟩
      by_cases h : t < T <;> simp [uncurry, indicator, h]
    rw [h1, memLp_indicator_iff_restrict
      (measurableSet_Iio.prod MeasurableSet.univ).nullMeasurableSet, Qm, ← Measure.prod_restrict,
      Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iio, inter_comm,
      Ioo_inter_Iio, min_eq_right hTS]
    exact hF
  exact ⟨key hF.1, fun i => key (hF.2 i)⟩

/-- a solution for extended data is a solution -/
private lemma xc_unext
    (h : PSol D T κ N y₀ ((Iio T).indicator F₀) (fun i => (Iio T).indicator (F₁ i))
    y Dy) : PSol D T κ N y₀ F₀ F₁ y Dy := by
  refine ⟨h.mem, h.memD, h.h1, h.slice, fun t ht η Dη hη => (h.eq t ht η Dη hη).trans ?_⟩
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [indicator_of_mem (show r ∈ Iio T from hr.2.trans_le ht.2)]

/-- existence for smooth initial values -/
private lemma xc_exists_smooth (hN : NF D N cS) (hκ : 0 ≤ κ) (hT : 0 < T) (hη₀ : C1c univ y₀)
    (hF : xcM D T F₀ F₁) : ∃ y Dy, PSol D T κ N y₀ F₀ F₁ y Dy := by
  have hT' : T < T + 1 := by linarith
  have hE := xc_ext hT'.le hF
  set E₀ := (Iio T).indicator F₀
  set E₁ := fun i => (Iio T).indicator (F₁ i)
  have hs : H1 D y₀ fun i => partialDeriv i y₀ := H1.of_smooth hη₀.smooth
  have g0 := hE.sub (xc_c (κ := κ) hN (xc_cst (T := T + 1) hs))
  obtain ⟨v, Dv, hv, hDv, hv1, hve⟩ := lin_regular hN hκ (by linarith : 0 < T + 1) g0.1 g0.2
  have hy : xcM D (T + 1) (fun t x => y₀ x + v t x) fun i t x => partialDeriv i y₀ x + Dv i t x :=
    ⟨(xc_cst hs).1.add hv, fun i => ((xc_cst hs).2 i).add (hDv i)⟩
  have hc := xc_c (κ := κ) hN ⟨hv, hDv⟩
  obtain ⟨y', hy'⟩ := xc_psol_of (κ := κ) hN hE (y₀ := y₀) ⟨hs.mem, hy, (xc_c hN hy).sub hE,
    hv1.mono fun t ht => hs.add ht, by
    filter_upwards [hve, slice_memLp hv, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 η Dη hη
    have hsub : Ioc 0 t ⊆ Ioc 0 (T + 1) := Ioc_subset_Ioc_right h3.2.le
    have e1 := h1 η Dη hη
    have e2 : aF D κ N (fun x => ∫ r in Ioc 0 t, v r x) (fun i x => ∫ r in Ioc 0 t, Dv i r x) η
        Dη = xcI D t (fun r x => xb_c0 κ N (v r x) (fun i => Dv i r x) x)
          (fun i r x => xb_c1 κ N (v r x) (fun i => Dv i r x) i x) (fun _ => η)
          fun i _ => Dη i := by
      rw [xcI, xb_pF_time hc.1 hc.2 hη.mem hη.memD h3.2.le, xc_aF]
      refine integral_congr_ae ?_
      filter_upwards [ta_int hv, ae_all_iff.mpr fun i => ta_int (hDv i)] with x h4 h5
      have h6 := h4.mono_set hsub
      have h7 := fun i => (h5 i).mono_set hsub
      simp only [(xc_c0_int h6 h7 x).2, fun i => (xc_c1_int (κ := κ) (N := N) h6 h7 i x).2]
    have e3 := xb_pF_time g0.1 g0.2 hη.mem hη.memD h3.2.le
    have e4 := xc_int_sub hc g0 (xc_cst hη) h3.2.le
    have e6 (r : ℝ) (x : E d) := xc_c_sub (κ := κ) (N := N) (y₀ x + v r x) (y₀ x)
      (fun i => partialDeriv i y₀ x + Dv i r x) (fun i => partialDeriv i y₀ x) x
    simp only [add_sub_cancel_left] at e6
    simp only [fun r x => (e6 r x).1, fun r x => (e6 r x).2, sub_sub_sub_cancel_right] at e2 e4
    simp only [add_mul]
    rw [integral_add (imul hs.mem hη.mem) (imul h2 hη.mem)]
    linarith⟩ hT hT'
  exact ⟨y', _, xc_unext hy'⟩

/-- energy bound for solutions without source -/
private lemma xc_energy0 (hN : NF D N cS) (hκ : 0 ≤ κ) (hT : 0 < T) (hy₀ : MemLp y₀ 2 (om D))
    (h : PSol D T κ N y₀ (fun _ _ => 0) (fun _ _ _ => 0) y Dy) :
    n2 (Qm D T) (uncurry y) ≤ n2 (om D) y₀ ∧
      ∀ i, n2 (Qm D T) (uncurry (Dy i)) ≤ n2 (om D) y₀ := by
  have hz : MemLp (uncurry fun (_ : ℝ) (_ : E d) => (0 : ℝ)) 2 (Qm D T) := MemLp.zero'
  have h1 := psol_entropy hN hκ hT hy₀ hz (fun _ => hz) h xc_id.c xc_id.z xc_id.b xc_id.d xc_id.j T
    ⟨hT.le, le_rfl⟩
  simp only [deriv_id'', one_mul, pF, zero_mul, Finset.sum_const_zero, add_zero,
    integral_zero, integral_div, ← n2_sq hy₀, ← n2_sq (h.slice T ⟨hT.le, le_rfl⟩)] at h1
  have hm : xcM D T y Dy := ⟨h.mem, h.memD⟩
  have hi := xc_int (xc_c (κ := κ) hN hm) hm
  simp only [← xc_aF] at hi
  have hj := (n2_sq_integrable h.mem).add (integrable_finsetSum Finset.univ
    fun i _ => n2_sq_integrable (h.memD i))
  have h2 : n2 (Qm D T) (uncurry y) ^ 2 +
      ∑ i, n2 (Qm D T) (uncurry (Dy i)) ^ 2 ≤ n2 (om D) y₀ ^ 2 := by
    simp only [n2_sq_int h.mem, fun i => n2_sq_int (h.memD i)]
    rw [← integral_finsetSum _ fun i _ => n2_sq_integrable (h.memD i),
      ← integral_add (n2_sq_integrable h.mem) (integrable_finsetSum _
        fun i _ => n2_sq_integrable (h.memD i))]
    have := integral_mono_ae hj ((integrableOn_Ioc_iff_integrableOn_Ioo).mp hi)
      (h.h1.mono fun r hr => xcb_coer hN hκ hr)
    rw [← integral_Ioc_eq_integral_Ioo (f := fun r => aF D κ N (y r) _ _ _)] at this
    refine this.trans ?_
    nlinarith [sq_nonneg (n2 (om D) (y T)), sq_nonneg (n2 (om D) y₀)]
  have h4 (i : Fin d) : 0 ≤ n2 (Qm D T) (uncurry (Dy i)) ^ 2 := sq_nonneg _
  refine ⟨le_of_sq_le_sq (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h4 i])
    (n2_nonneg _), fun i => le_of_sq_le_sq ?_ (n2_nonneg _)⟩
  linarith [Finset.single_le_sum (fun i _ => h4 i) (Finset.mem_univ i),
    sq_nonneg (n2 (Qm D T) (uncurry y))]

end existence

private lemma psol_exists {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hκ : 0 ≤ κ)
    (hT : 0 < T)
    {y₀ : E d → ℝ} (hy₀ : MemLp y₀ 2 (om D)) {F₀ : ℝ → E d → ℝ} {F₁ : Fin d → ℝ → E d → ℝ}
    (hF₀ : MemLp (uncurry F₀) 2 (Qm D T))
    (hF₁ : ∀ i, MemLp (uncurry (F₁ i)) 2 (Qm D T)) :
    ∃ y Dy, PSol D T κ N y₀ F₀ F₁ y Dy := by
  have hT' : T < T + 1 := by linarith
  have hT1 : 0 < T + 1 := by linarith
  have hE := xc_ext hT'.le ⟨hF₀, hF₁⟩
  obtain ⟨η₀, hη₀, hl⟩ := tf_dense hy₀
  choose y Dy hy using fun k => xc_exists_smooth hN hκ hT1 (hη₀ k) hE
  have hb (p : ℕ × ℕ) := xc_energy0 (y₀ := fun x => η₀ p.1 x - η₀ p.2 x) hN hκ hT1
    ((hl.mem p.1).sub (hl.mem p.2)) (by
    simpa only [sub_self] using
      PSol.sub hN (hl.mem p.1) (hl.mem p.2) hE.1 hE.1 hE.2 hE.2 (hy p.1) (hy p.2))
  obtain ⟨Y, hY⟩ := xc_complete (fun k => (hy k).mem)
    (squeeze_zero (fun _ => n2_nonneg _) (fun p => (hb p).1) (xc_pair_zero hl))
  choose DY hDY using fun i => xc_complete (fun k => (hy k).memD i)
    (squeeze_zero (fun _ => n2_nonneg _) (fun p => (hb p).2 i) (xc_pair_zero hl))
  obtain ⟨φ, hφ, hsl⟩ := xc_slices (ι := Option (Fin d)) (S := T + 1)
    (z := fun o k => o.elim (y k) (Dy k))
    (y := fun o => o.elim (fun t x => Y (t, x)) fun i t x => DY i (t, x))
    fun o => by cases o with
      | none => exact hY
      | some i => exact hDY i
  have hm : xcM D (T + 1) (fun t x => Y (t, x)) fun i t x => DY i (t, x) :=
    ⟨hY.mem_lim, fun i => (hDY i).mem_lim⟩
  obtain ⟨y', hy'⟩ := xc_psol_of (κ := κ) hN hE (y₀ := y₀) ⟨hy₀, hm, (xc_c hN hm).sub hE, by
    filter_upwards [hsl, ae_all_iff.mpr fun k => (hy k).h1] with t h1 h2
    exact H1.of_lim (fun k => h2 (φ k)) (h1 none) fun i => h1 (some i), by
    filter_upwards [hsl, ae_restrict_mem measurableSet_Ioo] with t h1 h2 η Dη hη
    have hq := xc_c (κ := κ) hN (xc_cst (T := T + 1) hη)
    have hsym {u : ℝ → E d → ℝ} {Du : Fin d → ℝ → E d → ℝ} :
        ∫ r in Ioc 0 t, aF D κ N (u r) (fun i => Du i r) η Dη = xcI D t u Du
          (fun _ x => xb_c0 κ N (η x) (fun i => Dη i x) x)
          fun i _ x => xb_c1 κ N (η x) (fun i => Dη i x) i x := by
      simp only [xc_aF, xcI, pF, xc_c_symm]
    have h3 := ((h1 none).integral_mul (L2Lim.const hη.mem)).add ((xc_pair_lim (F := y) (G := Dy)
      (f := fun t x => Y (t, x)) (g := fun i t x => DY i (t, x)) ⟨hY, hDY⟩
      (V := fun _ _ x => xb_c0 κ N (η x) (fun i => Dη i x) x)
      (W := fun _ i _ x => xb_c1 κ N (η x) (fun i => Dη i x) i x) ⟨L2Lim.const hq.1, fun i =>
      L2Lim.const (hq.2 i)⟩ h2.2.le).comp hφ.tendsto_atTop)
    have h4 := ((hl.integral_mul (L2Lim.const hη.mem)).comp hφ.tendsto_atTop).add_const
      (xcI D t ((Iio T).indicator F₀) (fun i => (Iio T).indicator (F₁ i)) (fun _ => η)
        fun i _ => Dη i)
    rw [xc_conv hN hE hm (xc_cst hη) h2.2.le, hsym]
    have := tendsto_nhds_unique (h3.congr fun k => ?_) h4
    · simp only [Option.elim] at this
      linarith
    · have := (hy (φ k)).eq t ⟨h2.1.le, h2.2.le⟩ η Dη hη
      rw [hsym] at this
      simp only [Option.elim, Function.comp_apply]
      linarith⟩ hT hT'
  exact ⟨y', _, xc_unext hy'⟩

end ParabolicGeneralPart

/-! ### Energy bounds for linear parabolic problems

The energy identity, and a bound in `L²(0, T; H¹)` with an exponential weight in time. -/

section ParabolicEnergyPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

private lemma psol_energy {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hκ : 0 ≤ κ)
    (hT : 0 < T)
    {y₀ : E d → ℝ} (hy₀ : MemLp y₀ 2 (om D)) {F₀ y : ℝ → E d → ℝ} {F₁ Dy : Fin d → ℝ → E d → ℝ}
    (hF₀ : MemLp (uncurry F₀) 2 (Qm D T))
    (hF₁ : ∀ i, MemLp (uncurry (F₁ i)) 2 (Qm D T))
    (h : PSol D T κ N y₀ F₀ F₁ y Dy) : ∀ t ∈ Icc 0 T,
    n2 (om D) (y t) ^ 2 +
        2 * ∫ r in Ioc 0 t, aF D κ N (y r) (fun i => Dy i r) (y r) (fun i => Dy i r) =
      n2 (om D) y₀ ^ 2 +
        2 * ∫ r in Ioc 0 t, pF D (F₀ r) (fun i => F₁ i r) (y r) fun i => Dy i r := by
  intro t ht
  have h1 := psol_entropy hN hκ hT hy₀ hF₀ hF₁ h (G := fun r => r) (J := fun r => r ^ 2 / 2)
    contDiff_id rfl (K := 1) (by simp) (fun r => by simpa using (hasDerivAt_pow 2 r).div_const 2)
    (by norm_num) t ht
  simp only [deriv_id'', one_mul, integral_div] at h1
  rw [n2_sq (h.slice t ht), n2_sq hy₀]
  linarith

private lemma psol_weighted {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hκ : 0 ≤ κ)
    (hT : 0 < T)
    {F₀ y : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ} (hF₀ : MemLp (uncurry F₀) 2 (Qm D T))
    (h : PSol D T κ N (fun _ => 0) F₀ (fun _ _ _ => 0) y Dy) {l : ℝ} (hl : 0 < l) :
    ∫ t in Ioo 0 T, Real.exp (-(l * t)) * (n2 (om D) (y t) ^ 2 + ∑ i, n2 (om D) (Dy i t) ^ 2) ≤
      1 / l * ∫ t in Ioo 0 T, Real.exp (-(l * t)) * n2 (om D) (F₀ t) ^ 2 := by
  have hen := psol_energy (y₀ := fun _ => 0) hN hκ hT MemLp.zero hF₀ (fun _ => MemLp.zero) h
  simp only [pF, zero_mul, Finset.sum_const_zero, add_zero, n2_zero] at hen
  let A (r : ℝ) : ℝ := aF D κ N (y r) (fun i => Dy i r) (y r) fun i => Dy i r
  let S (r : ℝ) : ℝ := n2 (om D) (y r) ^ 2 + ∑ i, n2 (om D) (Dy i r) ^ 2
  have iA : Integrable A (tm T) := by
    obtain ⟨m0, m1⟩ := xcb_mem (κ := κ) hN h.mem h.memD
    refine ((integrable_slice_mul m0 h.mem).add (integrable_finsetSum Finset.univ fun i _ =>
      integrable_slice_mul (m1 i) (h.memD i))).congr ?_
    filter_upwards [slice_memLp m0, ae_all_iff.mpr fun i => slice_memLp (m1 i), h.h1] with r a b c
    exact ((xcb_aF_eq κ N _ _ _ _).trans (xb_pF a b c.mem c.memD)).symm
  replace iA := iA.const_mul 2
  have iB := (integrable_slice_mul hF₀ h.mem).const_mul 2
  have iy := n2_sq_integrable h.mem
  have ie {f : ℝ → ℝ} (hf : Integrable f (tm T)) :
      Integrable (fun t => Real.exp (-(l * t)) * f t) (tm T) := by
    refine hf.bdd_mul (c := 1) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa using (mul_pos hl ht.1).le
  have hw := xcb_weight (l := l) hT.le (g := fun t => n2 (om D) (y t) ^ 2) (iB.sub iA)
    fun t ht => by
      have hs := sg_Ioc_le le_rfl ht.2
      simp only [Pi.sub_apply]
      rw [integral_sub (iB.mono_measure hs) (iA.mono_measure hs), integral_const_mul,
        integral_const_mul]
      linarith [show _ + 2 * ∫ r in Ioc 0 t, A r = _ from hen t ht]
  have j1 := (ie (n2_sq_integrable hF₀)).const_mul (1 / l)
  have j2 := (ie iy).const_mul l
  have iS : Integrable S (tm T) :=
    iy.add (integrable_finsetSum _ fun i _ => n2_sq_integrable (h.memD i))
  have j3 := (ie iS).const_mul 2
  have hle := integral_mono_ae (ie (iB.sub iA)) ((j1.add j2).sub j3) (by
    filter_upwards [h.h1, slice_memLp hF₀] with t h1 h2
    have a1 : S t ≤ A t := xcb_coer hN hκ h1
    have a2 := (le_abs_self _).trans (abs_integral_mul_le h2 h1.mem)
    have a3 : 2 * (n2 (om D) (F₀ t) * n2 (om D) (y t)) ≤
        1 / l * n2 (om D) (F₀ t) ^ 2 + l * n2 (om D) (y t) ^ 2 := by
      have : 0 ≤ 1 / l * (n2 (om D) (F₀ t) - l * n2 (om D) (y t)) ^ 2 := by positivity
      field_simp at this ⊢
      linarith
    refine (mul_le_mul_of_nonneg_left (show _ ≤ 1 / l * n2 (om D) (F₀ t) ^ 2 +
      l * n2 (om D) (y t) ^ 2 - 2 * S t by simp only [Pi.sub_apply]; linarith)
      (Real.exp_pos (-(l * t))).le).trans_eq ?_
    simp only [Pi.add_apply, Pi.sub_apply, S]
    ring)
  rw [hw, integral_sub' (j1.add j2) j3, integral_add' j1 j2, integral_const_mul,
    integral_const_mul, integral_const_mul] at hle
  have b1 : 0 ≤ Real.exp (-(l * T)) * n2 (om D) (y T) ^ 2 := by positivity
  have b2 : 0 ≤ ∫ t in Ioo 0 T, Real.exp (-(l * t)) * S t :=
    integral_nonneg fun t => by positivity
  change ∫ t in Ioo 0 T, Real.exp (-(l * t)) * S t ≤ _
  change _ ≤ _ - 2 * ∫ t in Ioo 0 T, Real.exp (-(l * t)) * S t at hle
  linarith

end ParabolicEnergyPart

/-! ### Strong solutions of the Neumann problem

For initial data in `W` and a source in `L²(Q)` there is one solution, and its time derivative
is in `L²(Q)`. Comparison with constants follows from the chain rule. -/

section NeumannStrongPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-! #### Forms without boundary part -/

/-- the form with `κ = 0` -/
private lemma xd_aF {N : Fin d → E d → ℝ} {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ}
    (hu : MemLp u 2 (om D)) (hDu : ∀ i, MemLp (Du i) 2 (om D)) (hv : MemLp v 2 (om D))
    (hDv : ∀ i, MemLp (Dv i) 2 (om D)) : aF D 0 N u Du v Dv =
      (∑ i, ∫ x in D.carrier, Du i x * Dv i x) + ∫ x in D.carrier, u x * v x := by
  simp only [aF, zero_mul, add_zero]
  rw [integral_add (integrable_finsetSum _ fun i _ => imul (hDu i) (hDv i)) (imul hu hv),
    integral_finsetSum _ fun i _ => imul (hDu i) (hDv i)]

/-- the functional without gradient part -/
private lemma xd_pF (F₀ v : E d → ℝ) (Dv : Fin d → E d → ℝ) :
    pF D F₀ (fun _ _ => 0) v Dv = ∫ x in D.carrier, F₀ x * v x := by
  simp only [pF, zero_mul, Finset.sum_const_zero, add_zero]

/-- additivity of the `L²(Ω)` pairing -/
private lemma xd_ip_add {f g k : E d → ℝ} (hf : MemLp f 2 (om D)) (hg : MemLp g 2 (om D))
    (hk : MemLp k 2 (om D)) : ∫ x in D.carrier, (f x + g x) * k x =
      (∫ x in D.carrier, f x * k x) + ∫ x in D.carrier, g x * k x := by
  simp only [add_mul]
  exact integral_add (imul hf hk) (imul hg hk)

/-- constants are in `H¹` -/
private lemma xd_const_H1 (D : C2Domain d) (k : ℝ) : H1 D (fun _ => k) fun _ _ => 0 := by
  have h := H1.of_smooth (D := D) (η := fun _ => k) contDiff_const
  have h0 : (fun i => partialDeriv i fun _ : E d => k) = fun _ _ => 0 := by
    ext i x; simp [partialDeriv]
  rwa [h0] at h

/-- the time derivative of a strong solution is in `L²(Q)` -/
private lemma xd_yt_mem {y₀ : E d → ℝ} {F y yt : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (h : SSol D T y₀ F y yt Dy) : MemLp (uncurry yt) 2 (Qm D T) := by
  have := h.prim.1
  rwa [cyl_eq] at this

private lemma SSol.psol {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {y₀ : E d → ℝ}
    (hy₀ : MemLp y₀ 2 (om D)) {F y yt : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) (h : SSol D T y₀ F y yt Dy) :
    PSol D T 0 N y₀ F (fun _ _ _ => 0) y Dy := by
  have _ := hN
  have hyt := xd_yt_mem h
  have hH := slice_H1 h.der h.mem
  refine ⟨h.mem, fun i => (sliceDeriv_iff.mp (h.der i)).2.1, hH,
    fun t ht => prim_memLp h.prim hy₀ ht, fun t ht η Dη hη => ?_⟩
  have hη' : MemLp (uncurry fun (_ : ℝ) x => η x) 2 (Qm D T) := memLp_snd hη.mem
  have h1 : ∫ r in Ioc 0 t, ∫ x in D.carrier, yt r x * η x =
      (∫ x in D.carrier, y t x * η x) - ∫ x in D.carrier, y₀ x * η x := by
    rw [← ta_swap hyt hη.mem le_rfl ht.2, ← par_ip_sub (prim_memLp h.prim hy₀ ht) hy₀ hη.mem]
    refine integral_congr_ae ?_
    filter_upwards [h.prim.2 t ht] with x hx
    rw [hx]; ring
  have h2 : ∀ᵐ r ∂tm T, aF D 0 N (y r) (fun i => Dy i r) η Dη =
      pF D (F r) (fun _ _ => 0) η Dη - ∫ x in D.carrier, yt r x * η x := by
    filter_upwards [h.eq, hH, slice_memLp hF, slice_memLp hyt] with r e1 e2 e3 e4
    have e5 := e1.par_test (par_sub_mem (par_sub_mem e3 e2.mem) e4) e2.memD hη
    rw [xd_aF e2.mem e2.memD hη.mem hη.memD, xd_pF, e5,
      par_ip_sub (par_sub_mem e3 e2.mem) e4 hη.mem, par_ip_sub e3 e2.mem hη.mem]
    ring
  have hle := ta_restrict_le (le_refl (0 : ℝ)) ht.2
  rw [integral_congr_ae (ae_mono hle h2), integral_sub, h1]
  · ring
  · simp only [xd_pF]
    exact (integrable_slice_mul hF hη').mono_measure hle
  · exact (integrable_slice_mul hyt hη').mono_measure hle

/-! #### Affine changes of the unknown -/

/-- affine changes preserve square integrability -/
private lemma xd_affine_mem {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : MemLp f 2 μ) (c k : ℝ) : MemLp (fun x => c * f x + k) 2 μ :=
  (hf.const_mul c).add (memLp_const k)

/-- `c y + k` is a strong solution -/
private lemma xd_affine {y₀ : E d → ℝ} {F y yt : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) (h : SSol D T y₀ F y yt Dy) (c k : ℝ) :
    SSol D T (fun x => c * y₀ x + k) (fun t x => c * F t x + k) (fun t x => c * y t x + k)
      (fun t x => c * yt t x) fun i t x => c * Dy i t x := by
  have hyt := xd_yt_mem h
  have hH := slice_H1 h.der h.mem
  have hm : MemLp (uncurry fun t x => c * y t x + k) 2 (Qm D T) :=
    (h.mem.const_mul c).add (memLp_const k)
  refine ⟨⟨by rw [cyl_eq]; exact hyt.const_mul c, fun t ht => ?_⟩, hm, fun i => ?_, ?_⟩
  · filter_upwards [h.prim.2 t ht] with x hx
    rw [hx, integral_const_mul]; ring
  · refine sliceDeriv_iff.mpr ⟨hm, (sliceDeriv_iff.mp (h.der i)).2.1.const_mul c, ?_⟩
    filter_upwards [hH] with t e
    simpa using ((e.const_mul c).add (xd_const_H1 D k)).weak i
  · filter_upwards [h.eq, hH, slice_memLp hF, slice_memLp hyt] with t e1 e2 e3 e4 η hη
    have e5 := e1 η hη
    simp only [zero_mul, Finset.sum_const_zero, integral_zero, add_zero] at e5 ⊢
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [integral_const_mul, e5, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring

/-! #### Comparison -/

/-- the test nonlinearity -/
private noncomputable def xdG (r : ℝ) : ℝ := max r 0 ^ 2 / (1 + max r 0 ^ 2)

/-- the primitive of the test nonlinearity -/
private noncomputable def xdJ (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, xdG s

private lemma xdG_C1 : ContDiff ℝ 1 xdG :=
  sg_C1.div (contDiff_const.add sg_C1) fun r => by positivity

private lemma xdG_deriv (r : ℝ) : deriv xdG r = 2 * max r 0 / (1 + max r 0 ^ 2) ^ 2 := by
  have h := (sg_hasDeriv r).div ((hasDerivAt_const r (1 : ℝ)).add (sg_hasDeriv r))
    (by simp only [Pi.add_apply]; positivity)
  refine h.deriv.trans ?_
  simp only [Pi.add_apply]
  congr 1
  ring

private lemma xdG_deriv_nonneg (r : ℝ) : 0 ≤ deriv xdG r := by
  rw [xdG_deriv]; have := le_max_right r 0; positivity

private lemma xdG_deriv_le (r : ℝ) : |deriv xdG r| ≤ 2 := by
  rw [abs_of_nonneg (xdG_deriv_nonneg r), xdG_deriv, div_le_iff₀ (by positivity)]
  have := le_max_right r 0
  nlinarith [sq_nonneg (max r 0 - 1), sq_nonneg (max r 0), sq_nonneg (max r 0 ^ 2)]

private lemma xdG_nonneg (r : ℝ) : 0 ≤ xdG r := by rw [xdG]; positivity

private lemma xdG_le (r : ℝ) : |xdG r| ≤ 1 := by
  rw [abs_of_nonneg (xdG_nonneg r), xdG, div_le_one (by positivity)]; linarith

private lemma xdG_zero {r : ℝ} (hr : r ≤ 0) : xdG r = 0 := by simp [xdG, max_eq_right hr]

private lemma xdJ_deriv (r : ℝ) : HasDerivAt xdJ (xdG r) r :=
  (xdG_C1.continuous.integral_hasStrictDerivAt 0 r).hasDerivAt

private lemma xdJ_neg {r : ℝ} (hr : r ≤ 0) : xdJ r = 0 := by
  rw [xdJ]
  refine intervalIntegral.integral_zero_ae (.of_forall fun s hs => xdG_zero ?_)
  rw [uIoc_of_ge hr] at hs
  exact hs.2

private lemma xdJ_nonneg (r : ℝ) : 0 ≤ xdJ r := by
  rcases le_total r 0 with h | h
  · rw [xdJ_neg h]
  · exact intervalIntegral.integral_nonneg h fun s _ => xdG_nonneg s

private lemma xdJ_pos {r : ℝ} (hr : 0 < r) : 0 < xdJ r := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (xdG_C1.continuous.intervalIntegrable _ _) (fun s hs => ?_) hr
  have : 0 < max s 0 := lt_max_of_lt_left hs.1
  rw [xdG]; positivity

private lemma xdJ_le (r : ℝ) : |xdJ r| ≤ |r| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r) (f := xdG)
    (C := 1) fun s _ => xdG_le s
  simpa [xdJ] using this

/-- comparison with zero -/
private lemma xd_le_zero {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T) {y₀ : E d → ℝ}
    (hy₀ : MemLp y₀ 2 (om D)) {F y yt : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) (h : SSol D T y₀ F y yt Dy)
    (h0 : ∀ᵐ x ∂om D, y₀ x ≤ 0) (hk : ∀ᵐ q ∂Qm D T, 0 < y q.1 q.2 → F q.1 q.2 ≤ y q.1 q.2) :
    ∀ᵐ q ∂Qm D T, y q.1 q.2 ≤ 0 := by
  have hP := SSol.psol hN hy₀ hF h
  have hE := psol_entropy hN le_rfl hT hy₀ hF (fun _ => MemLp.zero') hP xdG_C1 (xdG_zero le_rfl)
    xdG_deriv_le xdJ_deriv (xdJ_neg le_rfl)
  have hc' : Continuous (deriv xdG) := xdG_C1.continuous_deriv le_rfl
  have mG : MemLp (uncurry fun t x => xdG (y t x)) 2 (Qm D T) :=
    MemLp.of_bound (xdG_C1.continuous.comp_aestronglyMeasurable h.mem.aestronglyMeasurable) 1
      (.of_forall fun q => xdG_le _)
  have mD (i) : MemLp (uncurry fun t x => deriv xdG (y t x) * Dy i t x) 2 (Qm D T) :=
    memLp_mul_bdd (hc'.comp_aestronglyMeasurable h.mem.aestronglyMeasurable)
      (.of_forall fun q => xdG_deriv_le _) (hP.memD i)
  have ha : ∀ᵐ r ∂tm T, aF D 0 N (y r) (fun i => Dy i r) (fun x => xdG (y r x))
      (fun i x => deriv xdG (y r x) * Dy i r x) =
      (∑ i, ∫ x in D.carrier, Dy i r x * (deriv xdG (y r x) * Dy i r x)) +
        ∫ x in D.carrier, y r x * xdG (y r x) := by
    filter_upwards [hP.h1, slice_memLp mG, ae_all_iff.mpr fun i => slice_memLp (mD i)]
      with r e1 e2 e3
    exact xd_aF e1.mem e1.memD e2 e3
  have hai : Integrable (fun r => aF D 0 N (y r) (fun i => Dy i r) (fun x => xdG (y r x))
      (fun i x => deriv xdG (y r x) * Dy i r x)) (tm T) :=
    ((integrable_finsetSum _ fun i _ => integrable_slice_mul (hP.memD i) (mD i)).add
      (integrable_slice_mul h.mem mG)).congr (ha.mono fun r hr => hr.symm)
  have hle : ∀ᵐ r ∂tm T, pF D (F r) (fun _ _ => 0) (fun x => xdG (y r x))
      (fun i x => deriv xdG (y r x) * Dy i r x) ≤
      aF D 0 N (y r) (fun i => Dy i r) (fun x => xdG (y r x))
        (fun i x => deriv xdG (y r x) * Dy i r x) := by
    filter_upwards [ha, ae_slice hk, slice_memLp mG, slice_memLp hF, slice_memLp h.mem]
      with r e1 e2 e3 e4 e5
    rw [e1, xd_pF]
    have i1 : 0 ≤ ∑ i, ∫ x in D.carrier, Dy i r x * (deriv xdG (y r x) * Dy i r x) :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun x => by
        have := mul_nonneg (xdG_deriv_nonneg (y r x)) (mul_self_nonneg (Dy i r x))
        change 0 ≤ Dy i r x * (deriv xdG (y r x) * Dy i r x)
        linarith
    have i2 : ∫ x in D.carrier, F r x * xdG (y r x) ≤ ∫ x in D.carrier, y r x * xdG (y r x) := by
      refine integral_mono_ae (imul e4 e3) (imul e5 e3) ?_
      filter_upwards [e2] with x hx
      rcases le_or_gt (y r x) 0 with h1 | h1
      · simp [xdG_zero h1]
      · exact mul_le_mul_of_nonneg_right (hx h1) (xdG_nonneg _)
    linarith
  have hsl : ∀ᵐ t ∂tm T, (fun x => max (y t x) 0) =ᵐ[om D] fun _ => 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hmt := hP.slice t ht'
    have hr := ta_restrict_le (le_refl (0 : ℝ)) ht'.2
    have e1 := hE t ht'
    have e2 : ∫ x in D.carrier, xdJ (y₀ x) = 0 :=
      integral_eq_zero_of_ae (h0.mono fun x hx => xdJ_neg hx)
    have e3 := integral_mono_ae (μ := volume.restrict (Ioc 0 t))
      (((integrable_slice_mul hF mG).congr (.of_forall fun r => (xd_pF _ _ _).symm)).mono_measure
        hr) (hai.mono_measure hr) (ae_mono hr hle)
    have hJc : Continuous xdJ := continuous_iff_continuousAt.mpr fun r => (xdJ_deriv r).continuousAt
    have hJi : Integrable (fun x => xdJ (y t x)) (om D) :=
      (hmt.integrable (by norm_num)).norm.mono'
        (hJc.comp_aestronglyMeasurable hmt.aestronglyMeasurable) (.of_forall fun x => xdJ_le _)
    have e4 : ∫ x in D.carrier, xdJ (y t x) = 0 :=
      le_antisymm (by linarith) (integral_nonneg fun x => xdJ_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => xdJ_nonneg _) hJi).mp e4] with x hx
    refine max_eq_right (le_of_not_gt fun h1 => ?_)
    exact (xdJ_pos h1).ne' hx
  have := ta_ae_of_slice (F := fun t x => max (y t x) 0) (F' := fun _ _ => 0)
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable h.mem.aestronglyMeasurable)
    aestronglyMeasurable_const hsl
  filter_upwards [this] with q hq
  exact max_eq_right_iff.mp hq

/-- comparison with a constant from above -/
private lemma ssol_le {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T) {y₀ : E d → ℝ}
    (hy₀ : MemLp y₀ 2 (om D)) {F y yt : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) (h : SSol D T y₀ F y yt Dy) {k : ℝ}
    (h0 : ∀ᵐ x ∂om D, y₀ x ≤ k) (hk : ∀ᵐ q ∂Qm D T, k < y q.1 q.2 → F q.1 q.2 ≤ y q.1 q.2) :
    ∀ᵐ q ∂Qm D T, y q.1 q.2 ≤ k := by
  have h1 := xd_le_zero hN hT (F := fun t x => 1 * F t x + (-k)) (xd_affine_mem hy₀ 1 (-k))
    (xd_affine_mem hF 1 (-k))
    (xd_affine hF h 1 (-k))
    (h0.mono fun x hx => by linarith)
    (hk.mono fun q hq h2 => by simp only [one_mul] at h2 ⊢; linarith [hq (by linarith)])
  filter_upwards [h1] with q hq
  linarith

/-- comparison with a constant from below -/
private lemma ssol_ge {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T) {y₀ : E d → ℝ}
    (hy₀ : MemLp y₀ 2 (om D)) {F y yt : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) (h : SSol D T y₀ F y yt Dy) {k : ℝ}
    (h0 : ∀ᵐ x ∂om D, k ≤ y₀ x) (hk : ∀ᵐ q ∂Qm D T, y q.1 q.2 < k → y q.1 q.2 ≤ F q.1 q.2) :
    ∀ᵐ q ∂Qm D T, k ≤ y q.1 q.2 := by
  have h1 := xd_le_zero hN hT (F := fun t x => (-1) * F t x + k) (xd_affine_mem hy₀ (-1) k)
    (xd_affine_mem hF (-1) k)
    (xd_affine hF h (-1) k)
    (h0.mono fun x hx => by linarith)
    (hk.mono fun q hq h2 => by linarith [hq (by linarith)])
  filter_upwards [h1] with q hq
  linarith

/-! #### Density of time primitives -/

private lemma xd_sgT_add {ψ ξ : ℝ × E d → ℝ} (h : SgT T ψ) (h' : SgT T ξ) : SgT T (ψ + ξ) :=
  ⟨h.1.add h'.1, h.2.add h'.2, (tsupport_add ψ ξ).trans (union_subset h.3 h'.3)⟩

private lemma xd_sgT_smul {ψ : ℝ × E d → ℝ} (c : ℝ) (h : SgT T ψ) : SgT T (c • ψ) :=
  ⟨contDiff_const.smul h.1, h.2.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) ψ).trans h.3⟩

/-- test functions on the cylinder, as a subspace of `L²(Q)` -/
private def xdS (D : C2Domain d) (T : ℝ) : Submodule ℝ (Lp ℝ 2 (Qm D T)) where
  carrier := {g | ∃ (ψ : ℝ × E d → ℝ) (h : SgT T ψ), (h.memLp (Qm D T)).toLp ψ = g}
  add_mem' := by
    rintro _ _ ⟨ψ, h, rfl⟩ ⟨ξ, h', rfl⟩
    exact ⟨ψ + ξ, xd_sgT_add h h', MemLp.toLp_add _ _⟩
  zero_mem' := ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩, MemLp.toLp_zero _⟩
  smul_mem' := by
    rintro c _ ⟨ψ, h, rfl⟩
    exact ⟨c • ψ, xd_sgT_smul c h, MemLp.toLp_const_smul _ _⟩

private lemma xd_dense_top (D : C2Domain d) (T : ℝ) : (xdS D T).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  have hcyl : Qm D T = volume.restrict (Ioo 0 T ×ˢ D.carrier) := (cyl_eq D T).symm
  have hU : IsOpen (Ioo (0 : ℝ) T ×ˢ D.carrier) := isOpen_Ioo.prod D.isOpen
  have h0 : ∀ ψ, SgT T ψ → ∫ x, ψ x * g x ∂Qm D T = 0 := fun ψ hψ => by
    have h4 := (Submodule.mem_orthogonal _ _).mp hg _ ⟨ψ, hψ, rfl⟩
    have h5 := integral_mul_eq_inner (hψ.memLp (Qm D T)) (Lp.memLp g)
    rwa [Lp.toLp_coeFn, h4] at h5
  have hgi : Integrable g (Qm D T) := (Lp.memLp g).integrable (by norm_num)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  generalize (g : ℝ × E d → ℝ) = f at h0 hgi ⊢
  rw [hcyl] at h0 hgi ⊢
  have := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := f)
    (IntegrableOn.locallyIntegrableOn hgi) fun ψ h1 h2 h3 => by
      have h4 := h0 ψ ⟨h1, h2, h3.trans (prod_mono le_rfl (subset_univ _))⟩
      rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hx (h3 h'), zero_mul]] at h4
  exact (ae_restrict_iff' hU.measurableSet).mpr this

/-- time primitives of smooth functions are dense in `L²(Q)` -/
private lemma xd_dense {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
    ∃ ψ : ℕ → ℝ × E d → ℝ, (∀ n, SgT T (ψ n)) ∧ L2Lim (Qm D T) ψ (uncurry F) := by
  have h : hF.toLp ∈ closure (xdS D T : Set (Lp ℝ 2 (Qm D T))) := by
    rw [← Submodule.topologicalClosure_coe, xd_dense_top]; trivial
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp h
  choose ψ hψ he using hu
  refine ⟨ψ, hψ, fun n => (hψ n).memLp _, hF, ?_⟩
  refine (tendsto_iff_norm_sub_tendsto_zero.mp hl).congr fun n => ?_
  rw [← he n, ← MemLp.toLp_sub, ← n2_eq_norm]; rfl

/-! #### Limits -/

/-- completeness of `L²`, relative to a convergent sequence -/
private lemma xd_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : ℕ → α → ℝ}
    {g' : α → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (h : L2Lim μ g g') {C : ℝ}
    (hC : ∀ n m, n2 μ (fun x => f n x - f m x) ≤ C * n2 μ (fun x => g n x - g m x)) :
    ∃ f', L2Lim μ f f' := by
  have e {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      dist (ha.toLp a) (hb.toLp b) = n2 μ (fun x => a x - b x) := by
    rw [dist_eq_norm, ← MemLp.toLp_sub, ← n2_eq_norm]; rfl
  have h1 : CauchySeq fun n => (h.mem n).toLp (g n) := h.toLp.cauchySeq
  have h2 : CauchySeq fun n => (hf n).toLp (f n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at h1 ⊢
    have h3 := h1.const_mul C
    rw [mul_zero] at h3
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h3
    rw [e, e]; exact hC _ _
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨l, hf, Lp.memLp l, ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.mp hl).congr fun n => ?_
  rw [← e (hf n) (Lp.memLp l), Lp.toLp_coeFn]

/-- convergence of almost all slices along a subsequence -/
private lemma xd_slices {ι : Type*} [Finite ι] {f : ι → ℕ → ℝ → E d → ℝ} {g : ι → ℝ → E d → ℝ}
    (h : ∀ i, L2Lim (Qm D T) (fun k => uncurry (f i k)) (uncurry (g i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ t ∂tm T, ∀ i, L2Lim (om D) (fun k => f i (φ k) t) (g i t) := by
  have h1 (i) : L2Lim (tm T) (fun k t => n2 (om D) (fun x => f i k t x - g i t x))
      (fun _ => 0) := by
    have hm (k) : MemLp (uncurry fun t x => f i k t x - g i t x) 2 (Qm D T) :=
      ((h i).mem k).sub (h i).mem_lim
    refine ⟨fun k => n2_slice_memLp (hm k), MemLp.zero', (h i).lim.congr fun k => ?_⟩
    simp only [sub_zero]
    exact (n2_slice (hm k)).symm
  obtain ⟨φ, hφ, h2⟩ := L2Lim.exists_ae_fin h1
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h2, ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => slice_memLp ((h i).mem k),
    ae_all_iff.mpr fun i => slice_memLp (h i).mem_lim] with t e1 e2 e3 i
  exact ⟨fun k => e2 i (φ k), e3 i, e1 i⟩

/-- a common subsequence for three sequences and a finite family -/
private lemma xd_slices4 {f₁ f₂ f₃ : ℕ → ℝ → E d → ℝ} {g₁ g₂ g₃ : ℝ → E d → ℝ}
    {f : Fin d → ℕ → ℝ → E d → ℝ} {g : Fin d → ℝ → E d → ℝ}
    (h₁ : L2Lim (Qm D T) (fun k => uncurry (f₁ k)) (uncurry g₁))
    (h₂ : L2Lim (Qm D T) (fun k => uncurry (f₂ k)) (uncurry g₂))
    (h₃ : L2Lim (Qm D T) (fun k => uncurry (f₃ k)) (uncurry g₃))
    (h : ∀ i, L2Lim (Qm D T) (fun k => uncurry (f i k)) (uncurry (g i))) :
    ∃ φ : ℕ → ℕ, ∀ᵐ t ∂tm T, L2Lim (om D) (fun k => f₁ (φ k) t) (g₁ t) ∧
      L2Lim (om D) (fun k => f₂ (φ k) t) (g₂ t) ∧ L2Lim (om D) (fun k => f₃ (φ k) t) (g₃ t) ∧
      ∀ i, L2Lim (om D) (fun k => f i (φ k) t) (g i t) := by
  obtain ⟨φ, hφ, a⟩ := xd_slices (ι := Unit) fun _ => h₁
  obtain ⟨χ, hχ, b⟩ := xd_slices (ι := Unit) (f := fun _ k => f₂ (φ k)) fun _ =>
    h₂.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, c⟩ := xd_slices (ι := Unit) (f := fun _ k => f₃ (φ (χ k))) fun _ =>
    h₃.comp (hφ.comp hχ).tendsto_atTop
  obtain ⟨θ, hθ, e⟩ := xd_slices (f := fun i k => f i (φ (χ (ψ k)))) fun i =>
    (h i).comp ((hφ.comp hχ).comp hψ).tendsto_atTop
  refine ⟨fun k => φ (χ (ψ (θ k))), ?_⟩
  filter_upwards [a, b, c, e] with t a b c e
  exact ⟨(a ()).comp (hχ.comp (hψ.comp hθ)).tendsto_atTop,
    (b ()).comp (hψ.comp hθ).tendsto_atTop, (c ()).comp hθ.tendsto_atTop, e⟩

/-! #### Time primitives -/

/-- the time primitive -/
private noncomputable def xdP (G : ℝ → E d → ℝ) (t : ℝ) (x : E d) : ℝ := ∫ r in Ioc 0 t, G r x

section
variable {G G' : ℝ → E d → ℝ}

private lemma xdP_prim (hG : MemLp (uncurry G) 2 (Qm D T)) :
    D.IsTimePrimitive T (fun _ => 0) G (xdP G) :=
  ⟨by rw [cyl_eq]; exact hG, fun t _ => .of_forall fun x => by simp [xdP]⟩

private lemma xdP_mem (hG : MemLp (uncurry G) 2 (Qm D T)) :
    MemLp (uncurry (xdP G)) 2 (Qm D T) := memLp_time_integral hG

private lemma xdP_slice (hG : MemLp (uncurry G) 2 (Qm D T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (xdP G t) 2 (om D) := (ta_integral hG le_rfl ht.2).1

private lemma xdP_le (hT : 0 < T) (hG : MemLp (uncurry G) 2 (Qm D T)) :
    n2 (Qm D T) (uncurry (xdP G)) ≤ T * n2 (Qm D T) (uncurry G) := by
  have h1 : ∫ r in Ioo 0 T, n2 (om D) (G r) ≤ √T * n2 (Qm D T) (uncurry G) := by
    have a := abs_integral_mul_le (μ := tm T) (f := fun _ => (1 : ℝ)) (memLp_const 1)
      (n2_slice_memLp hG)
    rw [n2_const, n2_slice hG] at a
    simp only [one_mul, abs_one, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hT.le] at a
    exact (le_abs_self _).trans a
  have h2 := n2_le_of_slice_const (xdP_mem hG) (mul_nonneg (Real.sqrt_nonneg T) (n2_nonneg _)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ((ta_integral hG le_rfl ht.2.le).2.trans (integral_mono_measure
      (ta_restrict_le le_rfl ht.2.le) (.of_forall fun r => n2_nonneg _)
      ((n2_slice_memLp hG).integrable (by norm_num)))).trans h1)
  refine h2.trans (le_of_eq ?_)
  rw [mul_right_comm, Real.mul_self_sqrt hT.le]

private lemma xdP_sub (hG : MemLp (uncurry G) 2 (Qm D T))
    (hG' : MemLp (uncurry G') 2 (Qm D T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    xdP (fun t x => G t x - G' t x) t =ᵐ[om D] fun x => xdP G t x - xdP G' t x := by
  filter_upwards [ta_int hG, ta_int hG'] with x h1 h2
  exact integral_sub (h1.mono_set (Ioc_subset_Ioc_right ht.2))
    (h2.mono_set (Ioc_subset_Ioc_right ht.2))

private lemma xdP_subQ (hG : MemLp (uncurry G) 2 (Qm D T))
    (hG' : MemLp (uncurry G') 2 (Qm D T)) :
    uncurry (xdP fun t x => G t x - G' t x) =ᵐ[Qm D T]
      uncurry fun t x => xdP G t x - xdP G' t x := by
  refine ta_ae_of_slice (xdP_mem (hG.sub hG')).aestronglyMeasurable
    ((xdP_mem hG).sub (xdP_mem hG')).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact xdP_sub hG hG' ⟨ht.1.le, ht.2.le⟩

private lemma xdP_pos (hT : 0 < T) (hG : MemLp (uncurry G) 2 (Qm D T)) :
    0 ≤ ∫ q, uncurry (xdP G) q * uncurry G q ∂Qm D T := by
  have h := prim_energy (xdP_prim hG) MemLp.zero' (xdP_mem hG) (right_mem_Icc.mpr hT.le)
  rw [n2_zero, integral_Ioc_eq_integral_Ioo, ← integral_Q_mul (xdP_mem hG) hG] at h
  simp only [uncurry]
  nlinarith [sq_nonneg (n2 (om D) (xdP G T))]

private lemma xdP_H1 {v : ℝ → E d → ℝ} {Dv : Fin d → ℝ → E d → ℝ}
    (mv : MemLp (uncurry v) 2 (Qm D T))
    (mD : ∀ i, MemLp (uncurry (Dv i)) 2 (Qm D T))
    (h1 : ∀ᵐ t ∂tm T, H1 D (v t) fun i => Dv i t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    H1 D (xdP v t) fun i => xdP (Dv i) t :=
  ⟨xdP_slice mv ht, fun i => xdP_slice (mD i) ht, fun i =>
    ta_weak (sliceDeriv_iff.mpr ⟨mv, mD i, h1.mono fun _ h => h.weak i⟩) le_rfl ht.2⟩

end

/-! #### Regular solutions -/

/-- solutions `v` of `v - Δ w + w = f`, `w = ∫₀ᵗ v`, with `v` in `L²(0,T;H¹)` -/
private structure XdReg (D : C2Domain d) (T : ℝ) (f v : ℝ → E d → ℝ) (Dv : Fin d → ℝ → E d → ℝ) :
    Prop where
  mf : MemLp (uncurry f) 2 (Qm D T)
  mv : MemLp (uncurry v) 2 (Qm D T)
  mD : ∀ i, MemLp (uncurry (Dv i)) 2 (Qm D T)
  h1 : ∀ᵐ t ∂tm T, H1 D (v t) fun i => Dv i t
  eq : ∀ᵐ t ∂tm T, ∀ η Dη, H1 D η Dη → (∫ x in D.carrier, v t x * η x) +
    ((∑ i, ∫ x in D.carrier, xdP (Dv i) t x * Dη i x) + ∫ x in D.carrier, xdP v t x * η x) =
      ∫ x in D.carrier, f t x * η x

section
variable {f f' v v' : ℝ → E d → ℝ} {Dv Dv' : Fin d → ℝ → E d → ℝ}

private lemma XdReg.sub (h : XdReg D T f v Dv) (h' : XdReg D T f' v' Dv') :
    XdReg D T (fun t x => f t x - f' t x) (fun t x => v t x - v' t x)
      fun i t x => Dv i t x - Dv' i t x := by
  refine ⟨h.mf.sub h'.mf, h.mv.sub h'.mv, fun i => (h.mD i).sub (h'.mD i), ?_, ?_⟩
  · filter_upwards [h.h1, h'.h1] with t a b using a.sub b
  · filter_upwards [h.eq, h'.eq, h.h1, h'.h1, slice_memLp h.mf, slice_memLp h'.mf,
      ae_restrict_mem measurableSet_Ioo] with t a a' b b' c c' ht η Dη hη
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have key {G G' : ℝ → E d → ℝ} {k : E d → ℝ} (hG : MemLp (uncurry G) 2 (Qm D T))
        (hG' : MemLp (uncurry G') 2 (Qm D T)) (hk : MemLp k 2 (om D)) :
        ∫ x in D.carrier, xdP (fun t x => G t x - G' t x) t x * k x =
          (∫ x in D.carrier, xdP G t x * k x) - ∫ x in D.carrier, xdP G' t x * k x := by
      rw [← par_ip_sub (xdP_slice hG ht') (xdP_slice hG' ht') hk]
      refine integral_congr_ae ?_
      filter_upwards [xdP_sub hG hG' ht'] with x hx
      rw [hx]
    rw [par_ip_sub b.mem b'.mem hη.mem, par_ip_sub c c' hη.mem, key h.mv h'.mv hη.mem,
      Finset.sum_congr rfl fun i _ => key (h.mD i) (h'.mD i) (hη.memD i),
      Finset.sum_sub_distrib, ← a η Dη hη, ← a' η Dη hη]
    ring

/-- the equation tested with a space-time function -/
private lemma XdReg.int (h : XdReg D T f v Dv) {η : ℝ → E d → ℝ} {Dη : Fin d → ℝ → E d → ℝ}
    (mη : MemLp (uncurry η) 2 (Qm D T))
    (mD : ∀ i, MemLp (uncurry (Dη i)) 2 (Qm D T))
    (hη : ∀ᵐ t ∂tm T, H1 D (η t) fun i => Dη i t) :
    (∫ q, uncurry v q * uncurry η q ∂Qm D T) +
      ((∑ i, ∫ q, uncurry (xdP (Dv i)) q * uncurry (Dη i) q ∂Qm D T) +
        ∫ q, uncurry (xdP v) q * uncurry η q ∂Qm D T) =
      ∫ q, uncurry f q * uncurry η q ∂Qm D T := by
  have e : ∀ᵐ t ∂tm T, (∫ x in D.carrier, v t x * η t x) +
      ((∑ i, ∫ x in D.carrier, xdP (Dv i) t x * Dη i t x) + ∫ x in D.carrier, xdP v t x * η t x) =
        ∫ x in D.carrier, f t x * η t x := by
    filter_upwards [h.eq, hη] with t a b using a _ _ b
  have i0 (i) := integrable_slice_mul (xdP_mem (h.mD i)) (mD i)
  have i1 : Integrable (fun t => (∑ i, ∫ x in D.carrier, xdP (Dv i) t x * Dη i t x) +
      ∫ x in D.carrier, xdP v t x * η t x) (tm T) :=
    (integrable_finsetSum _ fun i _ => i0 i).add (integrable_slice_mul (xdP_mem h.mv) mη)
  have e1 := integral_congr_ae e
  rw [integral_add (integrable_slice_mul h.mv mη) i1,
    integral_add (integrable_finsetSum _ fun i _ => i0 i) (integrable_slice_mul (xdP_mem h.mv) mη),
    integral_finsetSum _ fun i _ => i0 i, ← integral_Q_mul h.mv mη, ← integral_Q_mul h.mf mη,
    ← integral_Q_mul (xdP_mem h.mv) mη,
    Finset.sum_congr rfl fun i _ => (integral_Q_mul (xdP_mem (h.mD i)) (mD i)).symm] at e1
  exact e1

/-- maximal regularity estimate -/
private lemma XdReg.n2_le (hT : 0 < T) (h : XdReg D T f v Dv) :
    n2 (Qm D T) (uncurry v) ≤ n2 (Qm D T) (uncurry f) := by
  have e := h.int h.mv h.mD h.h1
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => xdP_pos hT (h.mD i)
  have h2 := xdP_pos hT h.mv
  have h3 := (le_abs_self _).trans (abs_integral_mul_le h.mf h.mv)
  have h4 := n2_sq h.mv
  simp only [pow_two (uncurry v _)] at h4
  have h5 := n2_nonneg (μ := Qm D T) (uncurry v)
  by_contra hc
  push Not at hc
  have h6 := n2_nonneg (μ := Qm D T) (uncurry f)
  nlinarith

/-- gradient estimate -/
private lemma XdReg.grad_le (hT : 0 < T) (h : XdReg D T f v Dv) (i : Fin d) :
    n2 (Qm D T) (uncurry (xdP (Dv i))) ≤
      (T + 1) * n2 (Qm D T) (uncurry f) := by
  have e := h.int (xdP_mem h.mv) (fun i => xdP_mem (h.mD i)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact xdP_H1 h.mv h.mD h.h1 ⟨ht.1.le, ht.2.le⟩)
  have h1 := (le_abs_self _).trans (abs_integral_mul_le h.mf (xdP_mem h.mv))
  have h2 := (neg_abs_le _).trans' (neg_le_neg (abs_integral_mul_le h.mv (xdP_mem h.mv)))
  have h3 : 0 ≤ ∫ q, uncurry (xdP v) q * uncurry (xdP v) q ∂Qm D T :=
    integral_nonneg fun q => mul_self_nonneg _
  have h4 (i) := n2_sq (xdP_mem (h.mD i))
  simp only [pow_two (uncurry (xdP (Dv _)) _)] at h4
  have h5 := Finset.single_le_sum (fun j _ => sq_nonneg
    (n2 (Qm D T) (uncurry (xdP (Dv j))))) (Finset.mem_univ i)
  simp only [h4] at h5
  have h6 := h.n2_le hT
  have h7 := xdP_le hT h.mv
  have h8 := n2_nonneg (μ := Qm D T) (uncurry f)
  have h9 := n2_nonneg (μ := Qm D T) (uncurry v)
  have h10 := n2_nonneg (μ := Qm D T) (uncurry (xdP v))
  rw [← h4] at h5
  refine (pow_le_pow_iff_left₀ (n2_nonneg _) (by positivity) two_ne_zero).mp ?_
  have h11 := h7.trans (mul_le_mul_of_nonneg_left h6 hT.le)
  have h12 := mul_le_mul_of_nonneg_left h11 h8
  have h13 := mul_le_mul h6 h11 h10 h8
  nlinarith [mul_nonneg (sq_nonneg (T - 1)) (sq_nonneg (n2 (Qm D T) (uncurry f)))]

end

/-- smooth right-hand sides -/
private lemma xd_reg_exists {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T)
    {ψ : ℝ × E d → ℝ} (hψ : SgT T ψ) : ∃ v Dv, XdReg D T (fun t x => ψ (t, x)) v Dv := by
  obtain ⟨v, Dv, mv, mD, h1, he⟩ := lin_regular hN le_rfl hT (G₀ := fun t x => sgDt ψ (t, x))
    (G₁ := fun _ _ _ => 0) (hψ.dt.memLp (Qm D T)) fun _ => MemLp.zero'
  refine ⟨v, Dv, hψ.memLp _, mv, mD, h1, ?_⟩
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t e ht η Dη hη
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have e1 := e η Dη hη
  have e2 : ∀ x, ∫ r in Ioc 0 t, sgDt ψ (r, x) = ψ (t, x) := fun x => by
    rw [hψ.ftc ht.1.le, hψ.zero (t := 0) (by simp), sub_zero]
  simp only [e2, integral_zero] at e1
  rw [xd_pF] at e1
  rw [← e1]
  congr 1
  exact (xd_aF (xdP_slice mv ht') (fun i => xdP_slice (mD i) ht') hη.mem hη.memD).symm

/-- existence with zero data -/
private lemma xd_zero_exists {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T)
    {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T)) :
    ∃ (v : ℝ → E d → ℝ) (Z : Fin d → ℝ → E d → ℝ), MemLp (uncurry v) 2 (Qm D T) ∧
      n2 (Qm D T) (uncurry v) ≤ n2 (Qm D T) (uncurry F) ∧
      (∀ i, MemLp (uncurry (Z i)) 2 (Qm D T)) ∧
      (∀ᵐ t ∂tm T, H1 D (xdP v t) fun i => Z i t) ∧
      ∀ᵐ t ∂tm T, ∀ η Dη, H1 D η Dη → (∫ x in D.carrier, v t x * η x) +
        ((∑ i, ∫ x in D.carrier, Z i t x * Dη i x) + ∫ x in D.carrier, xdP v t x * η x) =
          ∫ x in D.carrier, F t x * η x := by
  obtain ⟨ψ, hψ, hl⟩ := xd_dense hF
  choose v Dv hv using fun n => xd_reg_exists hN hT (hψ n)
  obtain ⟨w, hw⟩ := xd_cauchy (fun n => (hv n).mv) hl (C := 1) fun n m => by
    rw [one_mul]; exact ((hv n).sub (hv m)).n2_le hT
  have hZ (i) : ∃ z, L2Lim (Qm D T) (fun n => uncurry (xdP (Dv n i))) z :=
    xd_cauchy (fun n => xdP_mem ((hv n).mD i)) hl (C := T + 1) fun n m => by
      refine le_trans (le_of_eq ?_) (((hv n).sub (hv m)).grad_le hT i)
      exact n2_congr (xdP_subQ ((hv n).mD i) ((hv m).mD i)).symm
  choose Z hZ using hZ
  have hw' : L2Lim (Qm D T) (fun n => uncurry (v n))
    (uncurry fun t x => w (t, x)) := hw
  have hPw : L2Lim (Qm D T) (fun n => uncurry (xdP (v n)))
      (uncurry (xdP fun t x => w (t, x))) := by
    refine ⟨fun n => xdP_mem (hv n).mv, xdP_mem hw'.mem_lim, ?_⟩
    have h1 := hw'.lim.const_mul T
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => n2_nonneg _) (fun n => ?_) h1
    refine le_trans (le_of_eq ?_) (xdP_le (G := fun t x => v n t x - w (t, x)) hT
      ((hv n).mv.sub hw'.mem_lim))
    exact n2_congr (xdP_subQ (hv n).mv hw'.mem_lim).symm
  have hl' : L2Lim (Qm D T) (fun n => uncurry fun t x => ψ n (t, x))
    (uncurry F) := hl
  have hZ' (i) : L2Lim (Qm D T) (fun n => uncurry (xdP (Dv n i)))
    (uncurry fun t x => Z i (t, x)) := hZ i
  obtain ⟨φ, hs⟩ := xd_slices4 (f := fun i n => xdP (Dv n i)) (g := fun i t x => Z i (t, x))
    hw' hPw hl' hZ'
  refine ⟨fun t x => w (t, x), fun i t x => Z i (t, x), hw'.mem_lim,
    le_of_tendsto_of_tendsto' hw'.n2 hl.n2 fun n => (hv n).n2_le hT, fun i => (hZ i).mem_lim,
    ?_, ?_⟩
  · filter_upwards [hs, ae_restrict_mem measurableSet_Ioo] with t e ht
    exact H1.of_lim (fun k => xdP_H1 (hv (φ k)).mv (hv (φ k)).mD (hv (φ k)).h1
      ⟨ht.1.le, ht.2.le⟩) e.2.1 e.2.2.2
  · filter_upwards [hs, ae_all_iff.mpr fun k => (hv k).eq] with t e e' η Dη hη
    have l1 := e.1.integral_mul (L2Lim.const hη.mem)
    have l2 := e.2.1.integral_mul (L2Lim.const hη.mem)
    have l3 := e.2.2.1.integral_mul (L2Lim.const hη.mem)
    have l4 := tendsto_finsetSum Finset.univ fun i _ =>
      (e.2.2.2 i).integral_mul (L2Lim.const (hη.memD i))
    exact tendsto_nhds_unique (l1.add (l4.add l2)) (l3.congr fun k => (e' (φ k) η Dη hη).symm)

/-- existence of strong solutions, with the maximal regularity bound -/
private lemma xd_exists {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T)
    {y₀ g₀ : E d → ℝ}
    {Dy₀ : Fin d → E d → ℝ} (hy₀ : H1 D y₀ Dy₀) (hg₀ : MemLp g₀ 2 (om D))
    (heq : NEq D Dy₀ g₀ fun _ _ => 0) : ∃ C, 0 ≤ C ∧ ∀ F : ℝ → E d → ℝ,
      MemLp (uncurry F) 2 (Qm D T) → ∃ y yt Dy, SSol D T y₀ F y yt Dy ∧
        n2 (Qm D T) (uncurry yt) ≤ n2 (Qm D T) (uncurry F) + C := by
  have hm : MemLp (uncurry fun (_ : ℝ) x => g₀ x + y₀ x) 2 (Qm D T) :=
    memLp_snd (hg₀.add hy₀.mem)
  refine ⟨n2 (Qm D T) (uncurry fun (_ : ℝ) x => g₀ x + y₀ x), n2_nonneg _,
    fun F hF => ?_⟩
  obtain ⟨v, Z, mv, hb, mZ, hZ, he⟩ := xd_zero_exists hN hT
    (F := fun t x => F t x - (g₀ x + y₀ x)) (hF.sub hm)
  have hp := prim_of_integral hy₀.mem mv
  refine ⟨fun t x => y₀ x + xdP v t x, v, fun i t x => Dy₀ i x + Z i t x,
    ⟨hp.1, hp.2, fun i => ?_, ?_⟩, hb.trans (n2_sub_le hF hm)⟩
  · refine sliceDeriv_iff.mpr ⟨hp.2, (memLp_snd (hy₀.memD i)).add (mZ i), ?_⟩
    filter_upwards [hZ] with t e
    exact (hy₀.add e).weak i
  · filter_upwards [he, hZ, slice_memLp hF, slice_memLp mv] with t e e1 e2 e3 η hη
    have h1 : H1 D η fun i => partialDeriv i η := H1.of_smooth hη.smooth
    have h2 := e η _ h1
    have h3 := heq.par_test hg₀ hy₀.memD h1
    simp only [zero_mul, Finset.sum_const_zero, integral_zero, add_zero]
    rw [integral_finsetSum _ fun i _ => imul (f := fun x => Dy₀ i x + Z i t x)
        ((hy₀.memD i).add (e1.memD i)) (h1.memD i),
      Finset.sum_congr rfl fun i _ => xd_ip_add (hy₀.memD i) (e1.memD i) (h1.memD i),
      Finset.sum_add_distrib, h3,
      par_ip_sub (f := fun x => F t x - (y₀ x + xdP v t x))
        (par_sub_mem e2 (hy₀.mem.add e1.mem)) e3 h1.mem,
      par_ip_sub (g := fun x => y₀ x + xdP v t x) e2 (hy₀.mem.add e1.mem) h1.mem,
      xd_ip_add hy₀.mem e1.mem h1.mem]
    rw [par_ip_sub (g := fun x => g₀ x + y₀ x) e2 (hg₀.add hy₀.mem) h1.mem,
      xd_ip_add hg₀ hy₀.mem h1.mem] at h2
    linarith

private lemma ssol_exists {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T)
    {y₀ g₀ : E d → ℝ}
    {Dy₀ : Fin d → E d → ℝ} (hy₀ : H1 D y₀ Dy₀) (hg₀ : MemLp g₀ 2 (om D))
    (heq : NEq D Dy₀ g₀ fun _ _ => 0) {F : ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) : ∃ y yt Dy, SSol D T y₀ F y yt Dy := by
  obtain ⟨C, -, h⟩ := xd_exists hN hT hy₀ hg₀ heq
  obtain ⟨y, yt, Dy, h1, -⟩ := h F hF
  exact ⟨y, yt, Dy, h1⟩

/-! #### Uniqueness and the bound -/

/-- the time derivative of a strong solution is unique -/
private lemma xd_unique {y₀ : E d → ℝ} (hy₀ : MemLp y₀ 2 (om D)) {F y yt y' yt' : ℝ → E d → ℝ}
    {Dy Dy' : Fin d → ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T))
    (h : SSol D T y₀ F y yt Dy) (h' : SSol D T y₀ F y' yt' Dy') :
    uncurry yt =ᵐ[Qm D T] uncurry yt' := by
  have hyt := xd_yt_mem h
  have hyt' := xd_yt_mem h'
  have hH := slice_H1 h.der h.mem
  have hH' := slice_H1 h'.der h'.mem
  have hp : D.IsTimePrimitive T (fun _ => 0) (fun t x => yt t x - yt' t x)
      (fun t x => y t x - y' t x) := by
    refine ⟨by rw [cyl_eq]; exact hyt.sub hyt', fun t ht => ?_⟩
    filter_upwards [h.prim.2 t ht, h'.prim.2 t ht, xdP_sub hyt hyt' ht] with x e1 e2 e3
    rw [e1, e2, zero_add]
    refine Eq.trans ?_ e3.symm
    simp only [xdP]; ring
  have hd : ∀ᵐ s ∂tm T, (∑ i, n2 (om D) (fun x => Dy i s x - Dy' i s x) ^ 2) +
      n2 (om D) (fun x => y s x - y' s x) ^ 2 =
        -∫ x in D.carrier, (y s x - y' s x) * (yt s x - yt' s x) := by
    filter_upwards [h.eq, h'.eq, hH, hH', slice_memLp hF, slice_memLp hyt, slice_memLp hyt']
      with s a a' b b' c e e'
    have m := par_sub_mem b.mem b'.mem
    have m' := par_sub_mem e e'
    rw [a.par_diff_sq a' (par_sub_mem (par_sub_mem c b.mem) e)
      (par_sub_mem (par_sub_mem c b'.mem) e') b b', n2_sq m, ← integral_neg,
      ← integral_add (imul (par_sub_mem (par_sub_mem (par_sub_mem c b.mem) e)
        (par_sub_mem (par_sub_mem c b'.mem) e')) m) m.integrable_sq]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring
  have h0 : ∀ t ∈ Icc 0 T, (fun x => y t x - y' t x) =ᵐ[om D] 0 := fun t ht => by
    have e := par_energy (c := 0) (Dy := fun (_ : Fin d) _ _ => 0) (m := fun _ => 0) hp
      MemLp.zero' (h.mem.sub h'.mem) (fun _ => MemLp.zero') (integrable_zero _ _ _)
      (hd.mono fun s hs => by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          sq_nonneg (n2 (om D) (fun x => Dy i s x - Dy' i s x))
        nlinarith [sq_nonneg (n2 (om D) (fun x => y s x - y' s x))]) ht
    simp only [n2_zero, integral_zero] at e
    refine ae_eq_zero_of_n2 (par_sub_mem (prim_memLp h.prim hy₀ ht) (prim_memLp h'.prim hy₀ ht)) ?_
    nlinarith [n2_nonneg (μ := om D) fun x => y t x - y' t x]
  refine ta_ae_of_slice hyt.aestronglyMeasurable hyt'.aestronglyMeasurable ?_
  filter_upwards [hd, h.eq, h'.eq, hH, hH', slice_memLp hF, slice_memLp hyt, slice_memLp hyt',
    ae_restrict_mem measurableSet_Ioo] with s e a a' b b' c m m' hs
  have z := h0 s ⟨hs.1.le, hs.2.le⟩
  have z1 : ∫ x in D.carrier, (y s x - y' s x) * (yt s x - yt' s x) = 0 :=
    integral_eq_zero_of_ae (z.mono fun x hx => by
      change (y s x - y' s x) * (yt s x - yt' s x) = 0
      have : y s x - y' s x = 0 := hx
      rw [this, zero_mul])
  rw [z1, neg_zero, n2_congr z, show n2 (om D) (0 : E d → ℝ) = 0 from n2_zero] at e
  have z2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp
    (show ∑ i, n2 (om D) (fun x => Dy i s x - Dy' i s x) ^ 2 = 0 by simpa using e)
  have z3 (i) : (fun x => Dy i s x - Dy' i s x) =ᵐ[om D] 0 :=
    ae_eq_zero_of_n2 (par_sub_mem (b.memD i) (b'.memD i))
      (pow_eq_zero_iff two_ne_zero |>.mp (z2 i (Finset.mem_univ i)))
  refine ae_eq_of_test m m' fun η hη => ?_
  have k1 : H1 D η fun i => partialDeriv i η := H1.of_smooth (C1c.of_test hη).smooth
  have k2 := a.par_diff a' (par_sub_mem (par_sub_mem c b.mem) m)
    (par_sub_mem (par_sub_mem c b'.mem) m') b.memD b'.memD k1
  rw [Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae ((z3 i).mono fun x hx => by
    change (Dy i s x - Dy' i s x) * partialDeriv i η x = 0
    have : Dy i s x - Dy' i s x = 0 := hx
    rw [this, zero_mul])] at k2
  have k3 : ∫ x in D.carrier, (yt s x - yt' s x) * η x = 0 := by
    rw [← neg_eq_zero, ← integral_neg, k2]
    refine integral_congr_ae (z.mono fun x hx => ?_)
    have : y s x - y' s x = 0 := hx
    change -((yt s x - yt' s x) * η x) = _
    linear_combination η x * this
  rw [par_ip_sub m m' k1.mem] at k3
  linarith

/-- maximal regularity bound for every strong solution -/
private lemma ssol_bound {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T)
    {y₀ g₀ : E d → ℝ}
    {Dy₀ : Fin d → E d → ℝ} (hy₀ : H1 D y₀ Dy₀) (hg₀ : MemLp g₀ 2 (om D))
    (heq : NEq D Dy₀ g₀ fun _ _ => 0) : ∃ C, 0 ≤ C ∧ ∀ (F y yt : ℝ → E d → ℝ)
      (Dy : Fin d → ℝ → E d → ℝ), MemLp (uncurry F) 2 (Qm D T) → SSol D T y₀ F y yt Dy →
      n2 (Qm D T) (uncurry yt) ≤ C * (1 + n2 (Qm D T) (uncurry F)) ∧
      n2 (Qm D T) (uncurry y) ≤ C * (1 + n2 (Qm D T) (uncurry F)) ∧
      ∀ i, n2 (Qm D T) (uncurry (Dy i)) ≤ C * (1 + n2 (Qm D T) (uncurry F)) := by
  obtain ⟨C, hC, hex⟩ := xd_exists hN hT hy₀ hg₀ heq
  set a := n2 (Qm D T) (uncurry fun (_ : ℝ) x => y₀ x) with ha
  have ha0 : 0 ≤ a := n2_nonneg _
  set b := n2 (om D) y₀ with hb
  have hb0 : 0 ≤ b := n2_nonneg _
  refine ⟨b + 1 + a + T * (1 + C) + (1 + C), by positivity, fun F y yt Dy hF h => ?_⟩
  obtain ⟨y', yt', Dy', h', hb'⟩ := hex F hF
  rw [← n2_congr (xd_unique hy₀.mem hF h h')] at hb'
  have hyt := xd_yt_mem h
  have hy0 : MemLp (uncurry fun (_ : ℝ) x => y₀ x) 2 (Qm D T) := memLp_snd hy₀.mem
  have e1 : uncurry y =ᵐ[Qm D T] fun q =>
      uncurry (fun (_ : ℝ) x => y₀ x) q + uncurry (xdP yt) q := by
    refine ta_ae_of_slice (F' := fun t x => y₀ x + xdP yt t x) h.mem.aestronglyMeasurable
      (hy0.add (xdP_mem hyt)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact h.prim.2 t ⟨ht.1.le, ht.2.le⟩
  have e2 : n2 (Qm D T) (uncurry y) ≤ a + T * n2 (Qm D T) (uncurry yt) := by
    rw [n2_congr e1]
    exact (n2_add_le hy0 (xdP_mem hyt)).trans (add_le_add le_rfl (xdP_le hT hyt))
  have e3 := par_first hT hy₀.mem h.prim h.der h.mem (F := fun t x => F t x - y t x)
    (hF.sub h.mem) h.eq
  have e4 : n2 (Qm D T) (uncurry fun t x => F t x - y t x) ≤
      n2 (Qm D T) (uncurry F) + n2 (Qm D T) (uncurry y) := n2_sub_le hF h.mem
  have f0 := n2_nonneg (μ := Qm D T) (uncurry F)
  have Y0 := n2_nonneg (μ := Qm D T) (uncurry y)
  generalize n2 (Qm D T) (uncurry F) = f at hb' e4 f0 ⊢
  generalize n2 (Qm D T) (uncurry yt) = A at hb' e2 ⊢
  generalize n2 (Qm D T) (uncurry y) = Y at e2 e3 e4 Y0 ⊢
  have e5 : T * A ≤ T * (f + C) := mul_le_mul_of_nonneg_left hb' hT.le
  have p1 := mul_nonneg hT.le f0
  have p2 := mul_nonneg hT.le hC
  have p3 := mul_nonneg p2 f0
  have p4 := mul_nonneg hC f0
  have p5 := mul_nonneg ha0 f0
  have p6 := mul_nonneg hb0 f0
  have e6 : b + f + Y ≤ (b + 1 + a + T * (1 + C) + (1 + C)) * (1 + f) := by nlinarith
  refine ⟨by nlinarith, by linarith, fun i => le_trans ?_ e6⟩
  have e7 := Finset.single_le_sum (fun j _ => sq_nonneg
    (n2 (Qm D T) (uncurry (Dy j)))) (Finset.mem_univ i)
  refine (pow_le_pow_iff_left₀ (n2_nonneg _) (by positivity) two_ne_zero).mp ?_
  have e8 := mul_le_mul_of_nonneg_right e4 Y0
  nlinarith [mul_nonneg hb0 f0, mul_nonneg hb0 Y0, mul_nonneg f0 Y0]

end NeumannStrongPart

/-! ### Traces and boundary data

The trace of a function in `L²(0, T; H¹)` as a function on the boundary, the boundary data as a
functional on `H¹(Ω)`, and its sign on compositions. -/

section BoundaryDataPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-! #### Joint representatives for a general finite measure -/
section Joint
variable {ν : Measure (E d)} [IsFiniteMeasure ν]

/-- a countable family of `C¹_c` functions separating `L²(ν)` -/
private lemma xg_tests (ν : Measure (E d)) [IsFiniteMeasure ν] : ∃ e : ℕ → E d → ℝ,
    (∀ n, C1c univ (e n)) ∧ ∀ f, MemLp f 2 ν → (∀ n, ∫ x, f x * e n x ∂ν = 0) → f =ᵐ[ν] 0 := by
  let S : Set (Lp ℝ 2 ν) := {g | ∃ (ψ : E d → ℝ) (h : C1c univ ψ), g = (h.memLp ν).toLp ψ}
  have hz : C1c univ fun _ : E d => (0 : ℝ) :=
    ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  have hne : S.Nonempty := ⟨_, _, hz, rfl⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hSd : Dense S := by
    refine (Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := ν) (p := 2) (by norm_num)).mono ?_
    rintro f ⟨g, hfg, hg1, hg2⟩
    have hg : C1c univ g := ⟨hg2.of_le (by simp), hg1, subset_univ _⟩
    refine ⟨g, hg, ?_⟩
    rw [← Lp.toLp_coeFn f (Lp.memLp f)]
    exact MemLp.toLp_congr _ _ hfg
  obtain ⟨c, hcS, hc, hcd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hcne : c.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨s, hs⟩ := hne
    have := hcd hs
    simp [h] at this
  obtain ⟨q, hq⟩ := hc.exists_eq_range hcne
  have hqS (n) : q n ∈ S := hcS (hq ▸ mem_range_self n)
  choose e he hqe using hqS
  refine ⟨e, he, fun f hf h0 => ?_⟩
  have h1 : ∀ g ∈ closure c, inner ℝ (hf.toLp f) g = 0 := by
    intro g hg
    refine closure_minimal (t := {g | inner ℝ (hf.toLp f) g = 0}) ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hg
    rw [hq]
    rintro _ ⟨n, rfl⟩
    change inner ℝ (hf.toLp f) (q n) = 0
    rw [hqe n, ← integral_mul_eq_inner hf, h0 n]
  have h2 := h1 (hf.toLp f) (closure_minimal hcd isClosed_closure (hSd _))
  refine ae_eq_zero_of_n2 hf ?_
  rw [n2_eq_norm hf]
  exact norm_eq_zero.mpr (inner_self_eq_zero.mp h2)

/-- slice norms are square integrable in time -/
private lemma xg_slice {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 ((tm T).prod ν)) :
    MemLp (fun t => n2 ν (F t)) 2 (tm T) ∧
      n2 (tm T) (fun t => n2 ν (F t)) = n2 ((tm T).prod ν) (uncurry F) := by
  have e : (fun t => ∫ x, uncurry F (t, x) ^ 2 ∂ν) =ᵐ[tm T]
      fun t => n2 ν (F t) ^ 2 := by
    filter_upwards [sg_slice hF] with t ht
    rw [n2_sq ht]; rfl
  have h := hF.integrable_sq.integral_prod_left.congr e
  have h1 : AEStronglyMeasurable (fun t => n2 ν (F t)) (tm T) := by
    refine (h.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).congr (.of_forall ?_)
    intro t
    exact Real.sqrt_sq (n2_nonneg _)
  have h2 := (memLp_two_iff_integrable_sq h1).mpr h
  refine ⟨h2, ?_⟩
  rw [← sq_eq_sq₀ (n2_nonneg _) (n2_nonneg _), n2_sq h2, n2_sq hF, integral_prod _ hF.integrable_sq]
  exact (integral_congr_ae e).symm

/-- `L²` functions whose slice pairing with `g` is measurable in time -/
private def xg_V (T : ℝ) (ν : Measure (E d)) [IsFiniteMeasure ν] {g : ℝ → E d → ℝ}
    (hg : ∀ᵐ t ∂tm T, MemLp (g t) 2 ν) : Submodule ℝ (ℝ → E d → ℝ) where
  carrier := {v | MemLp (uncurry v) 2 ((tm T).prod ν) ∧
    AEStronglyMeasurable (fun t => ∫ x, g t x * v t x ∂ν) (tm T)}
  zero_mem' := ⟨MemLp.zero, by simp [aestronglyMeasurable_const]⟩
  add_mem' := fun {v w} h h' => ⟨h.1.add h'.1, (h.2.add h'.2).congr (by
    filter_upwards [hg, sg_slice h.1, sg_slice h'.1] with t h1 h2 h3
    rw [Pi.add_apply, ← integral_add (imul h1 h2) (imul h1 h3)]
    simp only [Pi.add_apply, mul_add])⟩
  smul_mem' := fun c v h => ⟨h.1.const_smul c, (h.2.const_mul c).congr (.of_forall fun t => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; ext x; ring)⟩

/-- slice pairings are integrable in time -/
private lemma xg_pair {g v : ℝ → E d → ℝ} {m : ℝ → ℝ} (hm : MemLp m 2 (tm T))
    (hg : ∀ᵐ t ∂tm T, MemLp (g t) 2 ν ∧ n2 ν (g t) ≤ m t)
    (hv : MemLp (uncurry v) 2 ((tm T).prod ν))
    (hvm : AEStronglyMeasurable (fun t => ∫ x, g t x * v t x ∂ν) (tm T)) :
    Integrable (fun t => ∫ x, g t x * v t x ∂ν) (tm T) ∧
      |∫ t in Ioo 0 T, ∫ x, g t x * v t x ∂ν| ≤
        n2 (tm T) m * n2 ((tm T).prod ν) (uncurry v) := by
  have hi := imul hm (xg_slice hv).1
  have hb : ∀ᵐ t ∂tm T, ‖∫ x, g t x * v t x ∂ν‖ ≤ m t * n2 ν (v t) := by
    filter_upwards [hg, sg_slice hv] with t h1 h2
    exact (abs_integral_mul_le h1.1 h2).trans
      (mul_le_mul_of_nonneg_right h1.2 (n2_nonneg _))
  refine ⟨hi.mono' hvm hb, ?_⟩
  rw [← (xg_slice hv).2]
  exact (norm_integral_le_of_norm_le hi hb).trans
    ((le_abs_self _).trans (abs_integral_mul_le hm (xg_slice hv).1))

/-- a weakly measurable family with an `L²(0,T)` bound has a joint representative -/
private lemma xg_joint {g : ℝ → E d → ℝ} {m : ℝ → ℝ} (hm : MemLp m 2 (tm T))
    (hg : ∀ᵐ t ∂tm T, MemLp (g t) 2 ν ∧ n2 ν (g t) ≤ m t)
    (hmeas : ∀ ψ, C1c univ ψ → AEStronglyMeasurable (fun t => ∫ x, g t x * ψ x ∂ν) (tm T)) :
    ∃ G : ℝ → E d → ℝ, MemLp (uncurry G) 2 ((tm T).prod ν) ∧
      ∀ᵐ t ∂tm T, G t =ᵐ[ν] g t := by
  have hg1 : ∀ᵐ t ∂tm T, MemLp (g t) 2 ν := hg.mono fun t h => h.1
  let ι : xg_V T ν hg1 →ₗ[ℝ] (ℝ × E d → ℝ) :=
    { toFun := fun v => uncurry v.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Λ : xg_V T ν hg1 →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ t in Ioo 0 T, ∫ x, g t x * v.1 t x ∂ν
      map_add' := fun v w => by
        rw [← integral_add (xg_pair hm hg v.2.1 v.2.2).1 (xg_pair hm hg w.2.1 w.2.2).1]
        refine integral_congr_ae ?_
        filter_upwards [hg1, sg_slice v.2.1, sg_slice w.2.1] with t h1 h2 h3
        rw [← integral_add (imul h1 h2) (imul h1 h3)]
        congr 1; ext x
        change g t x * (v.1 t x + w.1 t x) = _
        ring
      map_smul' := fun c v => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1; ext t
        rw [← integral_const_mul]
        congr 1; ext x
        change g t x * (c * v.1 t x) = _
        ring }
  obtain ⟨F, hF, -, hrep⟩ := riesz_of_bound ι (fun v => v.2.1) Λ
    (fun v => (xg_pair hm hg v.2.1 v.2.2).2) (n2_nonneg m)
  have hF' : MemLp (uncurry (Function.curry F)) 2 ((tm T).prod ν) := hF
  refine ⟨Function.curry F, hF', ?_⟩
  obtain ⟨e, he, hsep⟩ := xg_tests ν
  have key : ∀ n, ∀ᵐ t ∂tm T,
      ∫ x, Function.curry F t x * e n x ∂ν = ∫ x, g t x * e n x ∂ν := by
    intro n
    have hen := (he n).memLp ν
    have hen' : MemLp (uncurry fun (_ : ℝ) => e n) 2 ((tm T).prod ν) := sg_snd hen
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (imul hF' hen').integral_prod_left
      (xg_pair hm hg hen' (hmeas _ (he n))).1 fun s hs _ => ?_
    have hv : MemLp (uncurry fun t x => s.indicator (fun _ => (1 : ℝ)) t * e n x) 2
        ((tm T).prod ν) := by
      refine memLp_mul_bdd (C := 1) ((stronglyMeasurable_const.indicator hs).comp_measurable
        measurable_fst).aestronglyMeasurable (.of_forall fun y => ?_) hen'
      by_cases hy : y.1 ∈ s <;> simp [hy]
    have hp : ∀ f : ℝ → E d → ℝ, (fun t => ∫ x,
        f t x * (s.indicator (fun _ => (1 : ℝ)) t * e n x) ∂ν) =
        s.indicator fun t => ∫ x, f t x * e n x ∂ν := by
      intro f
      ext t
      by_cases ht : t ∈ s <;> simp [ht]
    have hvm : AEStronglyMeasurable (fun t => ∫ x,
        g t x * (s.indicator (fun _ => (1 : ℝ)) t * e n x) ∂ν) (tm T) := by
      rw [hp]
      exact (hmeas _ (he n)).indicator hs
    have h1 := hrep ⟨_, hv, hvm⟩
    have h2 : ∫ y, F y * (s.indicator (fun _ => (1 : ℝ)) y.1 * e n y.2) ∂(tm T).prod ν =
        ∫ t in Ioo 0 T, ∫ x, Function.curry F t x *
          (s.indicator (fun _ => (1 : ℝ)) t * e n x) ∂ν := integral_prod _ (imul hF hv)
    rw [hp, integral_indicator hs] at h2
    refine h2.symm.trans (h1.symm.trans ?_)
    rw [← integral_indicator hs, ← hp]
    rfl
  filter_upwards [ae_all_iff.mpr key, sg_slice hF', hg1] with t h1 h2 h3
  have h4 := hsep _ (h2.sub h3) fun n => by
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (imul h2 ((he n).memLp _)) (imul h3 ((he n).memLp _)), h1 n, sub_self]
  filter_upwards [h4] with x hx
  exact sub_eq_zero.mp hx

end Joint

/-! #### The boundary form -/
section Form
variable {cS : ℝ} {N : Fin d → E d → ℝ}

/-- the integrand of the boundary form is integrable -/
private lemma xg_int (hN : ∀ i, ContDiff ℝ 1 (N i)) {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ}
    (hu : MemLp u 2 (om D)) (hDu : ∀ i, MemLp (Du i) 2 (om D)) (hv : MemLp v 2 (om D))
    (hDv : ∀ i, MemLp (Dv i) 2 (om D)) : Integrable (bI N u Du v Dv) (om D) ∧
      bF D N u Du v Dv = ∑ i, ((∫ x in D.carrier, N i x * Du i x * v x) +
        (∫ x in D.carrier, N i x * u x * Dv i x) +
          ∫ x in D.carrier, partialDeriv i (N i) x * u x * v x) := by
  have hm {c f : E d → ℝ} (hc : Continuous c) (hf : MemLp f 2 (om D)) :
      MemLp (fun x => c x * f x) 2 (om D) :=
    ((L2Lim.const hf).mul_C hc).mem_lim
  have i1 (i) := imul (hm (hN i).continuous (hDu i)) hv
  have i2 (i) := imul (hm (hN i).continuous hu) (hDv i)
  have i3 (i) := imul (hm (pd_cont (hN i) i) hu) hv
  have e : bI N u Du v Dv = fun x => ∑ i, (N i x * Du i x * v x + N i x * u x * Dv i x +
      partialDeriv i (N i) x * u x * v x) := by
    ext x
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [bF, e]
  refine ⟨integrable_finsetSum _ fun i _ => ((i1 i).add (i2 i)).add (i3 i), ?_⟩
  refine (integral_finsetSum _ fun i _ => ((i1 i).add (i2 i)).add (i3 i)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact (integral_add ((i1 i).add (i2 i)) (i3 i)).trans
    (congrArg (· + _) (integral_add (i1 i) (i2 i)))

/-- the boundary form is continuous -/
private lemma xg_lim (hN : ∀ i, ContDiff ℝ 1 (N i)) {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ}
    {un vn : ℕ → E d → ℝ} {Dun Dvn : ℕ → Fin d → E d → ℝ} (hu : L2Lim (om D) un u)
    (hDu : ∀ i, L2Lim (om D) (fun n => Dun n i) (Du i)) (hv : L2Lim (om D) vn v)
    (hDv : ∀ i, L2Lim (om D) (fun n => Dvn n i) (Dv i)) :
    Tendsto (fun n => bF D N (un n) (Dun n) (vn n) (Dvn n)) atTop (𝓝 (bF D N u Du v Dv)) := by
  rw [(xg_int hN hu.mem_lim (fun i => (hDu i).mem_lim) hv.mem_lim fun i => (hDv i).mem_lim).2]
  refine (tendsto_finsetSum Finset.univ fun i _ =>
    ((((hDu i).mul_C (hN i).continuous).integral_mul hv).add
      ((hu.mul_C (hN i).continuous).integral_mul (hDv i))).add
      ((hu.mul_C (pd_cont (hN i) i)).integral_mul hv)).congr fun n => ?_
  exact (xg_int hN (hu.mem n) (fun i => (hDu i).mem n) (hv.mem n) fun i => (hDv i).mem n).2.symm

/-- the `H¹` norm as a sum -/
private noncomputable def xg_n (D : C2Domain d) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : ℝ :=
  n2 (om D) u + ∑ i, n2 (om D) (Du i)

private lemma xg_n_nonneg (u : E d → ℝ) (Du : Fin d → E d → ℝ) : 0 ≤ xg_n D u Du :=
  add_nonneg (n2_nonneg _) (Finset.sum_nonneg fun _ _ => n2_nonneg _)

/-- the boundary form is bounded -/
private lemma xg_bdd (D : C2Domain d) (hN : ∀ i, ContDiff ℝ 1 (N i)) : ∃ C, 0 ≤ C ∧
    ∀ (u v : E d → ℝ) (Du Dv : Fin d → E d → ℝ), MemLp u 2 (om D) →
      (∀ i, MemLp (Du i) 2 (om D)) → MemLp v 2 (om D) → (∀ i, MemLp (Dv i) 2 (om D)) →
      |bF D N u Du v Dv| ≤ C * (xg_n D u Du * xg_n D v Dv) := by
  choose C hC0 hC using fun i => cont_bdd D (hN i).continuous
  choose C' hC0' hC' using fun i => cont_bdd D (pd_cont (hN i) i)
  refine ⟨∑ i, (C i + C i + C' i), Finset.sum_nonneg fun i _ => add_nonneg
    (add_nonneg (hC0 i) (hC0 i)) (hC0' i), fun u v Du Dv hu hDu hv hDv => ?_⟩
  rw [(xg_int hN hu hDu hv hDv).2, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h0 : n2 (om D) u ≤ xg_n D u Du :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => n2_nonneg _)
  have h1 : n2 (om D) v ≤ xg_n D v Dv :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => n2_nonneg _)
  have h2 : n2 (om D) (Du i) ≤ xg_n D u Du :=
    (Finset.single_le_sum (f := fun i => n2 (om D) (Du i)) (fun _ _ => n2_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (n2_nonneg _))
  have h3 : n2 (om D) (Dv i) ≤ xg_n D v Dv :=
    (Finset.single_le_sum (f := fun i => n2 (om D) (Dv i)) (fun _ _ => n2_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (n2_nonneg _))
  have key {c f g : E d → ℝ} {K : ℝ} (hc : Continuous c) (hK : 0 ≤ K)
      (hcK : ∀ᵐ x ∂om D, |c x| ≤ K) (hf : MemLp f 2 (om D)) (hg : MemLp g 2 (om D))
      (hf' : n2 (om D) f ≤ xg_n D u Du) (hg' : n2 (om D) g ≤ xg_n D v Dv) :
      |∫ x in D.carrier, c x * f x * g x| ≤ K * (xg_n D u Du * xg_n D v Dv) := by
    refine (abs_integral_mul_le ((L2Lim.const hf).mul_C hc).mem_lim hg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul ((n2_mul_le hK hcK hf).trans (mul_le_mul_of_nonneg_left hf' hK)) hg'
      (n2_nonneg _) (mul_nonneg hK (xg_n_nonneg _ _))
  rw [add_mul, add_mul]
  exact (abs_add_three _ _ _).trans (add_le_add_three
    (key (hN i).continuous (hC0 i) (hC i) (hDu i) hv h2 h1)
    (key (hN i).continuous (hC0 i) (hC i) hu (hDv i) h0 h3)
    (key (pd_cont (hN i) i) (hC0' i) (hC' i) hu hv h0 h1))

/-- the boundary form on squares -/
private lemma xg_sq {η : E d → ℝ} (hη : ContDiff ℝ 1 η) : bF D N η (fun i => partialDeriv i η) η
    (fun i => partialDeriv i η) = ∫ x in D.carrier, divF N (fun x => η x ^ 2) x := by
  rw [bF]
  congr 1; ext x
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun x => η x ^ 2) = fun x => η x * η x := by ext; ring
  rw [this, pd_mul hη hη]; ring

/-- the boundary form is nonnegative on `H¹(Ω)` -/
private lemma xg_nonneg (hN : NF D N cS) {u : E d → ℝ} {Du : Fin d → E d → ℝ} (hu : H1 D u Du) :
    0 ≤ bF D N u Du u Du := by
  obtain ⟨η, hη, h0, h1⟩ := hu.approx
  refine ge_of_tendsto' (xg_lim hN.c1 h0 h1 h0 h1) fun n => ?_
  rw [xg_sq (hη n).smooth]
  exact integral_div_nonneg hN.c1 hN.nn ((hη n).smooth.pow 2) fun x _ => sq_nonneg _

/-- Cauchy–Schwarz for the boundary form -/
private lemma xg_cs (hN : NF D N cS) {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (hu : H1 D u Du)
    (hv : H1 D v Dv) :
    |bF D N u Du v Dv| ≤ √(bF D N u Du u Du) * √(bF D N v Dv v Dv) := by
  have key (s : ℝ) : 0 ≤ bF D N u Du u Du * (s * s) + 2 * bF D N u Du v Dv * s +
      bF D N v Dv v Dv := by
    refine (xg_nonneg hN ((hu.const_mul s).add hv)).trans_eq ?_
    have i1 := (xg_int hN.c1 hu.mem hu.memD hu.mem hu.memD).1.const_mul (s * s)
    have i2 := (xg_int hN.c1 hu.mem hu.memD hv.mem hv.memD).1.const_mul (2 * s)
    have i3 := (xg_int hN.c1 hv.mem hv.memD hv.mem hv.memD).1
    have : bF D N u Du u Du * (s * s) + 2 * bF D N u Du v Dv * s + bF D N v Dv v Dv =
        ∫ x in D.carrier, ((s * s) * bI N u Du u Du x + (2 * s) * bI N u Du v Dv x +
          bI N v Dv v Dv x) := by
      refine Eq.trans ?_ ((integral_add (i1.add i2) i3).trans
        (congrArg (· + _) (integral_add i1 i2))).symm
      rw [integral_const_mul, integral_const_mul]
      simp only [bF]; ring
    rw [this, bF]
    congr 1; ext x
    simp only [bI]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h := discrim_le_zero key
  rw [discrim] at h
  rw [← Real.sqrt_mul (xg_nonneg hN hu)]
  refine Real.abs_le_sqrt ?_
  nlinarith

/-- the boundary form against a test function is bounded by the norm on the boundary -/
private lemma xg_le_S (hN : NF D N cS) : ∃ C, 0 ≤ C ∧ ∀ u Du, H1 D u Du → ∀ η, C1c univ η →
    |bF D N u Du η fun i => partialDeriv i η| ≤ C * xg_n D u Du * n2 D.surface η := by
  have := hN.fin
  obtain ⟨C, hC, hb⟩ := xg_bdd D hN.c1
  refine ⟨√C * √cS, by positivity, fun u Du hu η hη => ?_⟩
  refine (xg_cs hN hu (H1.of_smooth hη.smooth)).trans ?_
  have h1 : √(bF D N u Du u Du) ≤ √C * xg_n D u Du := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (xg_n_nonneg _ _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hC, pow_two]
    exact (le_abs_self _).trans (hb _ _ _ _ hu.mem hu.memD hu.mem hu.memD)
  have h2 : √(bF D N η (fun i => partialDeriv i η) η fun i => partialDeriv i η) ≤
      √cS * n2 D.surface η := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (n2_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hN.cS0, n2_sq (hη.memLp _), xg_sq hη.smooth]
    exact hN.ge _ (hη.smooth.pow 2) fun x => sq_nonneg _
  refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (xg_n_nonneg _ _))).trans_eq (by ring)

/-- the norm on the boundary is bounded by the `H¹` norm -/
private lemma xg_S_le (hN : NF D N cS) : ∃ C, 0 ≤ C ∧ ∀ η, C1c univ η →
    n2 D.surface η ≤ C * xg_n D η fun i => partialDeriv i η := by
  have := hN.fin
  obtain ⟨C, hC, hb⟩ := xg_bdd D hN.c1
  refine ⟨√cS * √C, by positivity, fun η hη => ?_⟩
  refine n2_le_of_sq_le (hη.memLp _) (mul_nonneg (by positivity) (xg_n_nonneg _ _)) ?_
  refine (hN.le _ (hη.smooth.pow 2) fun x => sq_nonneg _).trans ?_
  have h := H1.of_smooth (D := D) hη.smooth
  rw [mul_pow, mul_pow, Real.sq_sqrt hN.cS0, Real.sq_sqrt hC, mul_assoc, ← xg_sq hη.smooth, pow_two]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (hb _ _ _ _ h.mem h.memD h.mem h.memD)) hN.cS0

/-! #### Traces -/

private lemma xg_pd_sub {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d)
    (x : E d) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  change fderiv ℝ (fun y => f y - g y) x _ = fderiv ℝ f x _ - fderiv ℝ g x _
  rw [fderiv_fun_sub (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  rfl

/-- normal components through the gradient of the defining function -/
private lemma xg_nu (Φ : Fin d → E d → ℝ) (x : E d) :
    ∑ i, Φ i x * D.normal x i = ‖gradient D.ρ x‖⁻¹ * dotρ D Φ x := by
  have hgi (k : Fin d) : gradient D.ρ x k = partialDeriv k D.ρ x := by
    have : inner ℝ (gradient D.ρ x) (EuclideanSpace.single k (1 : ℝ)) =
        fderiv ℝ D.ρ x (EuclideanSpace.single k 1) := InnerProductSpace.toDual_symm_apply
    rw [partialDeriv, ← this, EuclideanSpace.inner_single_right]; simp
  rw [dotρ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [C2Domain.normal, PiLp.smul_apply, smul_eq_mul, hgi]
  ring

/-- zeros of the defining function lie on the boundary -/
private lemma xg_zero {x : E d} (hx : D.ρ x = 0) : x ∈ frontier D.carrier := by
  have h0 : x ∉ D.carrier := by rw [D.carrier_eq]; simp [hx]
  rw [D.isOpen.frontier_eq]
  refine ⟨?_, h0⟩
  by_contra h
  refine D.fderiv_ne_zero x hx (IsLocalMin.fderiv_eq_zero ?_)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
  have h1 : y ∉ D.carrier := fun h' => hy (subset_closure h')
  rw [D.carrier_eq] at h1
  rw [hx]
  exact not_lt.mp h1

private lemma xg_dot_C1 {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i)) :
    ContDiff ℝ 1 (dotρ D X) :=
  ContDiff.sum fun k _ => (hX k).mul
    ((D.contDiff_ρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

/-- a positive `C¹` function equal to `N·∇ρ` near the boundary -/
private lemma xg_pos (hN : NF D N cS) : ∃ p : E d → ℝ, ContDiff ℝ 1 p ∧ (∀ x, 0 < p x) ∧
    (∀ x ∈ frontier D.carrier, p x = dotρ D N x) ∧
    ∃ c : E d → ℝ, Continuous c ∧ ∀ x, p x - dotρ D N x = c x * D.ρ x := by
  have hq := xg_dot_C1 (D := D) hN.c1
  have hqf : ∀ x ∈ frontier D.carrier, 0 < dotρ D N x := fun x hx => by
    have h1 := hN.one x hx
    rw [xg_nu] at h1
    have h2 : 0 < ‖gradient D.ρ x‖⁻¹ := by
      refine lt_of_le_of_ne (by positivity) fun h => ?_
      rw [← h, zero_mul] at h1
      exact zero_ne_one h1
    exact pos_of_mul_pos_right (h1.symm ▸ one_pos) h2.le
  obtain ⟨m, hm, hm'⟩ := (sm_K_compact D).exists_forall_le' hq.continuous.continuousOn (a := 0) hqf
  set q := dotρ D N
  obtain ⟨a, ha, ham⟩ := exists_between hm
  let r : E d → ℝ := fun x => max (a - q x) 0 ^ 2 / a
  have hr : ContDiff ℝ 1 r := (sg_C1.comp (contDiff_const.sub hq)).div_const a
  have hr0 : ∀ x ∈ frontier D.carrier, r =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hq.continuous.continuousAt.eventually
      (Ioi_mem_nhds (ham.trans_le (hm' x hx)))] with y hy
    simp only [r]
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt hy))]; simp
  refine ⟨fun x => q x + r x, hq.add hr, fun x => ?_, fun x hx => ?_, fun x => r x / D.ρ x, ?_,
    fun x => ?_⟩
  · rcases le_total (q x) a with h | h
    · have : q x + r x = (a ^ 2 - a * (a - q x) + (a - q x) ^ 2) / a := by
        simp only [r]
        rw [max_eq_left (sub_nonneg.mpr h)]; field_simp; ring
      change 0 < q x + r x
      rw [this]
      refine div_pos ?_ ha
      nlinarith [sq_nonneg (a - 2 * (a - q x)), pow_pos ha 2]
    · have : 0 ≤ r x := by positivity
      change 0 < q x + r x
      linarith
  · change q x + r x = q x
    rw [(hr0 x hx).eq_of_nhds, add_zero]
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : D.ρ x = 0
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hr0 x (xg_zero hx)] with y hy
      rw [hy, zero_div]
    · exact hr.continuous.continuousAt.div (rho_C1 D).continuous.continuousAt hx
  · by_cases hx : D.ρ x = 0
    · simp [hx, (hr0 x (xg_zero hx)).eq_of_nhds]
    · field_simp; ring

/-- the Gauss–Green formula for the representative of the boundary form -/
private lemma xg_GG (hN : NF D N cS) {u ub : E d → ℝ} {Du : Fin d → E d → ℝ} (hu : H1 D u Du)
    (h : ∀ η, C1c univ η → ∫ x, ub x * η x ∂D.surface = bF D N u Du η fun i => partialDeriv i η)
    {Φ : Fin d → E d → ℝ} (hΦ : ∀ i, C1c univ (Φ i)) :
    ∫ x in D.carrier, (u x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Du i x * Φ i x) =
      ∫ x, ub x * ∑ i, Φ i x * D.normal x i ∂D.surface := by
  obtain ⟨p, hp, hp0, hpf, c, hc, hpc⟩ := xg_pos hN
  let G : E d → ℝ := fun x => dotρ D Φ x / p x
  have hG1 : ContDiff ℝ 1 G := (xg_dot_C1 fun i => (hΦ i).smooth).div hp fun x => (hp0 x).ne'
  have hG : C1c univ G := by
    refine ⟨hG1, ?_, subset_univ _⟩
    refine HasCompactSupport.intro (K := ⋃ i, tsupport (Φ i))
      (isCompact_iUnion fun i => (hΦ i).compact) fun x hx => ?_
    simp only [mem_iUnion, not_exists] at hx
    have : dotρ D Φ x = 0 := Finset.sum_eq_zero fun i _ => by
      rw [image_eq_zero_of_notMem_tsupport (hx i), zero_mul]
    simp only [G, this, zero_div]
  have hX (i) : ContDiff ℝ 1 fun x => Φ i x - G x * N i x :=
    (hΦ i).smooth.sub (hG1.mul (hN.c1 i))
  have hXb : ∀ x ∈ D.carrier, dotρ D (fun i x => Φ i x - G x * N i x) x =
      (G x * c x) * D.ρ x := fun x _ => by
    have e : dotρ D (fun i x => Φ i x - G x * N i x) x = dotρ D Φ x - G x * dotρ D N x := by
      simp only [dotρ]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : dotρ D Φ x = G x * p x := (div_mul_cancel₀ _ (hp0 x).ne').symm
    rw [e, mul_assoc, ← hpc x, e2]; ring
  have key := tan_ibp hX (hG1.continuous.mul hc) hXb hu
  have i1 (k) := imul (cont_memLp D (hX k).continuous) (hu.memD k)
  have i2 (k) := imul (cont_memLp D (pd_cont (hX k) k)) hu.mem
  have key' : ∫ x in D.carrier, ∑ k, ((Φ k x - G x * N k x) * Du k x +
      partialDeriv k (fun x => Φ k x - G x * N k x) x * u x) = 0 := by
    rw [← key]
    refine (integral_finsetSum _ fun k _ => (i1 k).add (i2 k)).trans
      (Finset.sum_congr rfl fun k _ => integral_add (i1 k) (i2 k))
  have hS : ∫ x, ub x * ∑ i, Φ i x * D.normal x i ∂D.surface = ∫ x, ub x * G x ∂D.surface := by
    refine integral_congr_ae (Measure.ae_smul_measure ?_ _)
    filter_upwards [ae_restrict_mem (sm_K_compact D).measurableSet] with x hx
    have h1 := hN.one x hx
    rw [xg_nu, ← hpf x hx] at h1
    rw [xg_nu, eq_div_of_mul_eq (hp0 x).ne' h1]
    simp only [G]; ring
  have hHG := H1.of_smooth (D := D) hG1
  rw [hS, h G hG, bF, ← add_zero (∫ x in D.carrier, bI _ _ _ _ _ x), ← key']
  refine Eq.trans ?_ (integral_add (xg_int hN.c1 hu.mem hu.memD hHG.mem hHG.memD).1
    (integrable_finsetSum _ fun k _ => (i1 k).add (i2 k)))
  congr 1; ext x
  rw [bI, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [xg_pd_sub (hΦ i).smooth (hG1.mul (hN.c1 i)), pd_mul hG1 (hN.c1 i)]
  ring

/-- the space of `C¹_c` functions -/
private def xg_C (d : ℕ) : Submodule ℝ (E d → ℝ) where
  carrier := {η | C1c univ η}
  add_mem' h h' := h.add h'
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, subset_univ _⟩
  smul_mem' c _ h := h.mul_left (contDiff_const (c := c))

/-- the boundary form of one `H¹(Ω)` function is represented on the boundary -/
private lemma xg_rep (hN : NF D N cS) :
    ∃ C, 0 ≤ C ∧ ∀ u Du, H1 D u Du → ∃ ub, MemLp ub 2 D.surface ∧
    n2 D.surface ub ≤ C * xg_n D u Du ∧ ∀ η, C1c univ η →
      ∫ x, ub x * η x ∂D.surface = bF D N u Du η fun i => partialDeriv i η := by
  have := hN.fin
  obtain ⟨C, hC, hb⟩ := xg_le_S hN
  refine ⟨C, hC, fun u Du hu => ?_⟩
  have hi {η : E d → ℝ} (hη : C1c univ η) := (xg_int hN.c1 hu.mem hu.memD (hη.memLp (om D))
    fun i => hη.memLp_pd i (om D)).1
  let Λ : xg_C d →ₗ[ℝ] ℝ :=
    { toFun := fun η => bF D N u Du η.1 fun i => partialDeriv i η.1
      map_add' := fun η ξ => by
        refine Eq.trans ?_ (integral_add (hi η.2) (hi ξ.2))
        rw [bF]
        congr 1; ext x
        simp only [bI]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : partialDeriv i (↑(η + ξ) : E d → ℝ) x = _ := pd_add η.2.smooth ξ.2.smooth i x
        rw [this]
        change N i x * (Du i x * (η.1 x + ξ.1 x) + _) + u x * (η.1 x + ξ.1 x) * _ = _
        ring
      map_smul' := fun c η => by
        rw [RingHom.id_apply, smul_eq_mul, bF, bF, ← integral_const_mul]
        congr 1; ext x
        simp only [bI]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : partialDeriv i (↑(c • η) : E d → ℝ) x = _ := pd_const_mul η.2.smooth c i x
        rw [this]
        change N i x * (Du i x * (c * η.1 x) + _) + u x * (c * η.1 x) * _ = _
        ring }
  obtain ⟨g, hg, hgn, hgr⟩ := riesz_of_bound (μ := D.surface) (xg_C d).subtype
    (fun η => η.2.memLp _) Λ (fun η => hb u Du hu _ η.2) (mul_nonneg hC (xg_n_nonneg _ _))
  exact ⟨g, hg, hgn, fun η hη => (hgr ⟨η, hη⟩).symm⟩

private lemma trace_exists {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {y : ℝ → E d → ℝ}
    {Dy : Fin d → ℝ → E d → ℝ} (hy : MemLp (uncurry y) 2 (Qm D T))
    (hD : ∀ i, MemLp (uncurry (Dy i)) 2 (Qm D T))
    (h1 : ∀ᵐ t ∂tm T, H1 D (y t) fun i => Dy i t) :
    ∃ yb : ℝ → E d → ℝ, MemLp (uncurry yb) 2 ((tm T).prod D.surface) ∧
      (∀ᵐ t ∂tm T, ∀ Φ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn univ (Φ i)) →
        ∫ x in D.carrier, (y t x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Dy i t x * Φ i x) =
          ∫ x, yb t x * ∑ i, Φ i x * D.normal x i ∂D.surface) ∧
      ∀ᵐ t ∂tm T, ∀ η, C1c univ η → ∫ x, yb t x * η x ∂D.surface =
        bF D N (y t) (fun i => Dy i t) η fun i => partialDeriv i η := by
  have := hN.fin
  obtain ⟨C, hC, hrep⟩ := xg_rep hN
  obtain ⟨g, hg⟩ := Filter.skolem.mp (h1.mono fun t ht => hrep _ _ ht)
  have hm : MemLp (fun t => C * xg_n D (y t) fun i => Dy i t) 2 (tm T) :=
    ((n2_slice_memLp hy).add (memLp_finsetSum _ fun i _ => n2_slice_memLp (hD i))).const_mul C
  obtain ⟨G, hG, hGg⟩ := xg_joint hm (hg.mono fun t ht => ⟨ht.1, ht.2.1⟩) fun ψ hψ => by
    have hc {c : E d → ℝ} (hc : Continuous c) {f : E d → ℝ} (hf : MemLp f 2 (om D)) :
        MemLp (uncurry fun (_ : ℝ) x => c x * f x) 2 (Qm D T) :=
      memLp_snd ((L2Lim.const hf).mul_C hc).mem_lim
    have m1 (i) := (integrable_slice_mul (hD i)
      (hc (hN.c1 i).continuous (hψ.memLp _))).aestronglyMeasurable
    have m2 (i) := (integrable_slice_mul hy
      (hc (hN.c1 i).continuous (hψ.memLp_pd i _))).aestronglyMeasurable
    have m3 (i) := (integrable_slice_mul hy
      (hc (pd_cont (hN.c1 i) i) (hψ.memLp _))).aestronglyMeasurable
    refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      ((m1 i).add (m2 i)).add (m3 i)).congr ?_
    filter_upwards [hg, h1] with t ht h
    rw [ht.2.2 ψ hψ, (xg_int hN.c1 h.mem h.memD (hψ.memLp _) fun i => hψ.memLp_pd i _).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, mul_left_comm (N i _), mul_assoc,
      mul_left_comm (partialDeriv i (N i) _)]
  have key : ∀ᵐ t ∂tm T, ∀ η, C1c univ η → ∫ x, G t x * η x ∂D.surface =
      bF D N (y t) (fun i => Dy i t) η fun i => partialDeriv i η := by
    filter_upwards [hg, hGg] with t ht h η hη
    rw [← ht.2.2 η hη]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx])
  refine ⟨G, hG, ?_, key⟩
  filter_upwards [key, h1] with t ht h Φ hΦ
  exact xg_GG hN h ht fun i => C1c.of_test (hΦ i)

/-! #### Boundary data -/

/-- the trace operator on the space of graphs of `H¹(Ω)` functions -/
private lemma xg_op (hN : NF D N cS) [IsFiniteMeasure D.surface] :
    ∃ R : Kc D univ 1 →L[ℝ] Lp ℝ 2 D.surface, ∀ (η : Vc univ 1)
      (h : grMap D univ 1 η ∈ Kc D univ 1),
      R ⟨grMap D univ 1 η, h⟩ = ((η.2 0).memLp D.surface).toLp (η.1 0) := by
  obtain ⟨C, hC, hb⟩ := xg_S_le hN
  let f : Vc (univ : Set (E d)) 1 →ₗ[ℝ] Lp ℝ 2 D.surface :=
    { toFun := fun η => ((η.2 0).memLp D.surface).toLp (η.1 0)
      map_add' := fun η ξ => MemLp.toLp_add _ _
      map_smul' := fun c η => MemLp.toLp_const_smul c _ }
  let e' : Vc (univ : Set (E d)) 1 →ₗ[ℝ] Kc D univ 1 := (grMap D univ 1).codRestrict _ fun v =>
    (LinearMap.range (grMap D univ 1)).le_topologicalClosure ⟨v, rfl⟩
  have hd : DenseRange e' := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp
      (show (x : Gr D 1) ∈ closure (LinearMap.range (grMap D univ 1) : Set (Gr D 1)) from x.2)
      ε hε
    exact ⟨e' v, ⟨v, rfl⟩, hv⟩
  have hbd : ∀ η, ‖f η‖ ≤ C * (1 + d) * ‖e' η‖ := fun η => by
    refine (n2_eq_norm ((η.2 0).memLp D.surface)).symm.trans_le ((hb _ (η.2 0)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h1 (q) : n2 (om D) (arr η.1 (fun α i => partialDeriv i (η.1 α)) q) ≤ ‖e' η‖ :=
      (n2_eq_norm (arr_memLp η.2 q)).trans_le (PiLp.norm_apply_le (grMap D univ 1 η) q)
    rw [add_mul, one_mul]
    refine add_le_add (h1 (0, none)) ((Finset.sum_le_sum fun i _ => h1 (0, some i)).trans_eq ?_)
    simp
  exact ⟨f.extendOfNorm e', fun η h => LinearMap.extendOfNorm_eq hd ⟨_, hbd⟩ η⟩

/-- functions of one component -/
private def xg_s (o : Option (Fin d)) (ψ : E d → ℝ) (q : Fin 1 × Option (Fin d)) : E d → ℝ := by
  classical exact if q.2 = o then ψ else fun _ => 0

private lemma xg_s_memLp (o : Option (Fin d)) {ψ : E d → ℝ} (h : MemLp ψ 2 (om D)) (q) :
    MemLp (xg_s o ψ q) 2 (om D) := by
  rw [xg_s]; split_ifs
  · exact h
  · exact MemLp.zero'

private lemma bdry_data {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {g : ℝ → E d → ℝ}
    (hg : MemLp (uncurry g) 2 ((tm T).prod D.surface)) :
    ∃ (Γ₀ : ℝ → E d → ℝ) (Γ₁ : Fin d → ℝ → E d → ℝ), MemLp (uncurry Γ₀) 2 (Qm D T) ∧
      (∀ i, MemLp (uncurry (Γ₁ i)) 2 (Qm D T)) ∧ ∀ᵐ t ∂tm T, ∀ η, C1c univ η →
        ∫ x, g t x * η x ∂D.surface =
          pF D (Γ₀ t) (fun i => Γ₁ i t) η fun i => partialDeriv i η := by
  classical
  have := hN.fin
  obtain ⟨R, hR⟩ := xg_op hN
  have : CompleteSpace (Kc D (univ : Set (E d)) 1) := (Kc_closed D univ 1).completeSpace_coe
  let A : Gr D 1 →L[ℝ] Lp ℝ 2 D.surface := R ∘L (Kc D univ 1).orthogonalProjectionOnto
  let B := A.adjoint
  have hgs := sg_slice hg
  let γ : ℝ → Gr D 1 := fun t => if h : MemLp (g t) 2 D.surface then B (h.toLp (g t)) else 0
  have hγ (t) (h : MemLp (g t) 2 D.surface) (P : Gr D 1) :
      inner ℝ (γ t) P = ∫ x, g t x * (A P : E d → ℝ) x ∂D.surface := by
    simp only [γ, h, dite_true, B]
    rw [ContinuousLinearMap.adjoint_inner_left, integral_mul_eq_inner h (Lp.memLp _), Lp.toLp_coeFn]
  have hj (o : Option (Fin d)) : ∃ G : ℝ → E d → ℝ, MemLp (uncurry G) 2 (Qm D T) ∧
      ∀ᵐ t ∂tm T, G t =ᵐ[om D] γ t (0, o) := by
    refine xg_joint ((xg_slice hg).1.const_mul ‖B‖) ?_ fun ψ hψ => ?_
    · filter_upwards [hgs] with t ht
      refine ⟨Lp.memLp _, ?_⟩
      rw [n2, ← Lp.norm_def, n2_eq_norm ht]
      refine (PiLp.norm_apply_le _ _).trans ?_
      simp only [γ, ht, dite_true]
      exact B.le_opNorm _
    · have hs := xg_s_memLp o (hψ.memLp (om D))
      refine (imul hg (sg_snd (T := T)
        (Lp.memLp (A (mkG _ hs))))).integral_prod_left.aestronglyMeasurable.congr ?_
      filter_upwards [hgs] with t ht
      refine (hγ t ht (mkG _ hs)).symm.trans ?_
      have e := mkG_inner (F := fun q => (γ t q : E d → ℝ)) (fun _ => Lp.memLp _) hs
      rw [← eq_mkG] at e
      rw [e, Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      rw [Finset.sum_eq_single o]
      · simp only [xg_s, ite_true]
      · intro b _ hb
        simp [xg_s, hb]
      · simp
  choose Γ hΓ hΓe using hj
  refine ⟨Γ none, fun i => Γ (some i), hΓ none, fun i => hΓ (some i), ?_⟩
  filter_upwards [hgs, ae_all_iff.mpr hΓe, ae_all_iff.mpr fun o => slice_memLp (hΓ o)]
    with t ht h1 h2 η hη
  let ξ : Vc (univ : Set (E d)) 1 := ⟨fun _ => η, fun _ => hη⟩
  have hξ : grMap D univ 1 ξ ∈ Kc D univ 1 :=
    (LinearMap.range (grMap D univ 1)).le_topologicalClosure ⟨ξ, rfl⟩
  have e1 : A (grMap D univ 1 ξ) = (hη.memLp D.surface).toLp η := by
    refine Eq.trans ?_ (hR ξ hξ)
    change R ((Kc D univ 1).orthogonalProjectionOnto (grMap D univ 1 ξ)) = _
    congr 1
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_, hξ⟩ : Kc D (univ : Set (E d)) 1)
  have e2 := hγ t ht (grMap D univ 1 ξ)
  rw [e1] at e2
  have e3 : ∫ x, g t x * η x ∂D.surface = inner ℝ (γ t) (grMap D univ 1 ξ) := by
    rw [e2]
    refine integral_congr_ae ?_
    filter_upwards [(hη.memLp D.surface).coeFn_toLp] with x hx
    rw [hx]
  rw [e3, eq_mkG (γ t)]
  refine (mkG_inner _ (arr_memLp ξ.2)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Fintype.sum_option]
  have i0 := imul (h2 none) (hη.memLp (om D))
  have i1 (i) := imul (h2 (some i)) (hη.memLp_pd i (om D))
  rw [pF, integral_add i0 (integrable_finsetSum _ fun i _ => i1 i),
    integral_finsetSum _ fun i _ => i1 i]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [h1 none] with x hx
    rw [hx]; rfl
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [h1 (some i)] with x hx
    rw [hx]; rfl

/-! #### Signs -/

/-- compositions with nonnegative functions of bounded derivative are limits of nonnegative
test functions -/
private lemma xg_comp {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {K : ℝ} (hK : ∀ r, |deriv G r| ≤ K)
    (hG0 : ∀ r, 0 ≤ G r) {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) :
    SgNN D (fun x => G (u x)) (fun i x => deriv G (u x) * Du i x) := by
  obtain ⟨w, hw, h0, h1⟩ := h.approx
  obtain ⟨φ, hφ, hae⟩ := h0.exists_ae
  obtain ⟨κ, hκ, hκc, hκ1, U, hU, hUD, hκU⟩ := exists_cut D
  have hκ' : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hlip (a b : ℝ) : |G a - G b| ≤ K * |a - b| := by
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := G) (C := K)
      (fun x _ => hG.differentiable one_ne_zero x) (fun x _ => hK x) (mem_univ b) (mem_univ a)
    simpa using this
  have hFw (n : ℕ) : ContDiff ℝ 1 fun x => G (w (φ n) x) := hG.comp (hw _).smooth
  have hpd (n : ℕ) (i : Fin d) (x : E d) : partialDeriv i (fun x => G (w (φ n) x)) x =
      deriv G (w (φ n) x) * partialDeriv i (w (φ n)) x := by
    have h2 := ((hG.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
      ((hw (φ n)).smooth.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (G ∘ w (φ n)) x _ = _
    rw [h2]; rfl
  have hGu : MemLp (fun x => G (u x)) 2 (om D) := by
    have h2 : MemLp (fun x => G (u x) - G 0) 2 (om D) := by
      refine (h.mem.const_mul K).mono ((hG.continuous.comp_aestronglyMeasurable
        h.mem.aestronglyMeasurable).sub aestronglyMeasurable_const) (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
      simpa using hlip (u x) 0
    exact (h2.add (memLp_const (G 0))).ae_eq (.of_forall fun x => sub_add_cancel _ _)
  have h0' : L2Lim (om D) (fun n x => G (w (φ n) x)) fun x => G (u x) := by
    refine ⟨fun n => cont_memLp D (hFw n).continuous, hGu, ?_⟩
    have h2 := (h0.comp hφ.tendsto_atTop).lim.const_mul K
    rw [mul_zero] at h2
    refine squeeze_zero (fun _ => n2_nonneg _) (fun n => ?_) h2
    refine (n2_le_of_ae (((h0.mem (φ n)).sub h0.mem_lim).const_mul K)
      (.of_forall fun x => ?_)).trans_eq ?_
    · rw [abs_mul, abs_of_nonneg hK0]; exact hlip _ _
    · rw [← abs_of_nonneg hK0, ← n2_const_mul, abs_of_nonneg hK0]; rfl
  refine ⟨fun n x => G (w (φ n) x) * κ x, fun n => ⟨⟨(hFw n).mul hκ', hκc.mul_left,
    subset_univ _⟩, fun x => mul_nonneg (hG0 _) (hκ1 x).1⟩, ?_, fun i => ?_⟩
  · refine h0'.congr (fun n => ?_) .rfl
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [hκU x (hUD (subset_closure hx)), mul_one]
  · refine (L2Lim.mul_bdd (μ := om D) (a := fun n x => deriv G (w (φ n) x))
      (b := fun x => deriv G (u x)) (C := K)
      (fun n => ((hG.continuous_deriv le_rfl).comp (hw _).smooth.continuous).aestronglyMeasurable)
      (fun n => .of_forall fun x => hK _) ?_ ((h1 i).comp hφ.tendsto_atTop)).congr (fun n => ?_)
      .rfl
    · filter_upwards [hae] with x hx using ((hG.continuous_deriv le_rfl).tendsto _).comp hx
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      have : (fun x => G (w (φ n) x) * κ x) =ᶠ[𝓝 x] fun x => G (w (φ n) x) := by
        filter_upwards [hU.mem_nhds (hUD (subset_closure hx))] with y hy
        rw [hκU y hy, mul_one]
      rw [show partialDeriv i (fun x => G (w (φ n) x) * κ x) x =
        partialDeriv i (fun x => G (w (φ n) x)) x by rw [partialDeriv, this.fderiv_eq]; rfl]
      exact (hpd n i x).symm

/-- the functional of the data is continuous -/
private lemma xg_pF_lim {F₀ : E d → ℝ} {F₁ : Fin d → E d → ℝ} (h0 : MemLp F₀ 2 (om D))
    (h1 : ∀ i, MemLp (F₁ i) 2 (om D)) {v : E d → ℝ} {Dv : Fin d → E d → ℝ} {vn : ℕ → E d → ℝ}
    {Dvn : ℕ → Fin d → E d → ℝ} (hv : L2Lim (om D) vn v)
    (hDv : ∀ i, L2Lim (om D) (fun n => Dvn n i) (Dv i)) :
    Tendsto (fun n => pF D F₀ F₁ (vn n) (Dvn n)) atTop (𝓝 (pF D F₀ F₁ v Dv)) := by
  have e {v : E d → ℝ} {Dv : Fin d → E d → ℝ} (hv : MemLp v 2 (om D))
      (hDv : ∀ i, MemLp (Dv i) 2 (om D)) : pF D F₀ F₁ v Dv =
        (∫ x in D.carrier, F₀ x * v x) + ∑ i, ∫ x in D.carrier, F₁ i x * Dv i x := by
    have i1 (i) := imul (h1 i) (hDv i)
    rw [pF, integral_add (imul h0 hv) (integrable_finsetSum _ fun i _ => i1 i),
      integral_finsetSum _ fun i _ => i1 i]
  rw [e hv.mem_lim fun i => (hDv i).mem_lim]
  exact (((L2Lim.const h0).integral_mul hv).add (tendsto_finsetSum _ fun i _ =>
    (L2Lim.const (h1 i)).integral_mul (hDv i))).congr fun n =>
      (e (hv.mem n) fun i => (hDv i).mem n).symm

/-- signs of the boundary functional on compositions -/
private lemma bdry_sign {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {g Γ₀ : E d → ℝ}
    {Γ₁ : Fin d → E d → ℝ} (hg : MemLp g 2 D.surface) (h0 : ∀ᵐ x ∂D.surface, 0 ≤ g x) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ᵐ x ∂D.surface, g x ≤ M) (hΓ₀ : MemLp Γ₀ 2 (om D))
    (hΓ₁ : ∀ i, MemLp (Γ₁ i) 2 (om D))
    (heq : ∀ η, C1c univ η → ∫ x, g x * η x ∂D.surface =
      pF D Γ₀ Γ₁ η fun i => partialDeriv i η) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {K : ℝ}
    (hK : ∀ r, |deriv G r| ≤ K) (hG0 : ∀ r, 0 ≤ G r) {u : E d → ℝ} {Du : Fin d → E d → ℝ}
    (hu : H1 D u Du) :
    0 ≤ pF D Γ₀ Γ₁ (fun x => G (u x)) (fun i x => deriv G (u x) * Du i x) ∧
      pF D Γ₀ Γ₁ (fun x => G (u x)) (fun i x => deriv G (u x) * Du i x) ≤
        M * cS * bF D N (fun _ => 1) (fun _ _ => 0) (fun x => G (u x))
          fun i x => deriv G (u x) * Du i x := by
  have := hN.fin
  obtain ⟨η, hη, l0, l1⟩ := xg_comp hG hK hG0 hu
  have hl := xg_pF_lim hΓ₀ hΓ₁ l0 l1
  refine ⟨ge_of_tendsto' hl fun n => ?_, le_of_tendsto_of_tendsto' hl
    ((xg_lim hN.c1 (L2Lim.const (memLp_const 1)) (fun _ => L2Lim.const MemLp.zero') l0
      l1).const_mul (M * cS)) fun n => ?_⟩
  · rw [← heq _ (hη n).1]
    exact integral_nonneg_of_ae (h0.mono fun x hx => mul_nonneg hx ((hη n).2 x))
  · have hm := (hη n).1.memLp D.surface
    have h1 : ∫ x, g x * η n x ∂D.surface ≤ ∫ x, M * η n x ∂D.surface :=
      integral_mono_ae (imul hg hm) ((hm.integrable (by norm_num)).const_mul M)
        (hM.mono fun x hx => mul_le_mul_of_nonneg_right hx ((hη n).2 x))
    rw [integral_const_mul] at h1
    rw [← heq _ (hη n).1, mul_assoc]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    refine (hN.le _ (hη n).1.smooth (hη n).2).trans_eq ?_
    rw [bF]
    congr 2; ext x
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end Form

end BoundaryDataPart

/-! ### The range of the lactate

The chain rule for a truncated power shows that the lactate is nonnegative and bounded by a
linear function of time. -/

section LactateRangePart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- the comparison constant may be increased -/
private lemma xsg_NF {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) : NF D N (cS + 1) where
  fin := hN.fin
  c1 := hN.c1
  nn := hN.nn
  one := hN.one
  cS0 := by linarith [hN.cS0]
  le η h1 h0 := by
    linarith [hN.le η h1 h0, integral_div_nonneg hN.c1 hN.nn h1 fun x _ => h0 x]
  ge η h1 h0 := by linarith [hN.ge η h1 h0, integral_nonneg (f := η) (μ := D.surface) h0]

private lemma xsg_J_le (r : ℝ) : |xdJ r| ≤ |r| := by
  simpa [xdJ] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
    (f := xdG) (C := 1) fun s _ => xdG_le s

/-- integrability of the boundary density -/
private lemma xsg_bI {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → E d}
    (m : ∀ {a : E d → ℝ} {f : α → ℝ}, Continuous a → MemLp f 2 μ →
      MemLp (fun q => f q * a (X q)) 2 μ)
    {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i)) {u v : α → E d → ℝ}
    {Du Dv : Fin d → α → E d → ℝ} (hu : MemLp (fun q => u q (X q)) 2 μ)
    (hDu : ∀ i, MemLp (fun q => Du i q (X q)) 2 μ) (hv : MemLp (fun q => v q (X q)) 2 μ)
    (hDv : ∀ i, MemLp (fun q => Dv i q (X q)) 2 μ) :
    Integrable (fun q => bI N (u q) (fun i => Du i q) (v q) (fun i => Dv i q) (X q)) μ := by
  refine integrable_finsetSum _ fun i _ => ?_
  have c := (hN i).continuous
  refine (((imul (m c (hDu i)) hv).add (imul (m c hu) (hDv i))).add
    (imul (m (pd_cont (hN i) i) hu) hv)).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  ring

/-- comparison with zero when the boundary data are pushed down -/
private lemma xsg_max {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T) {y₀ : E d → ℝ}
    {F P₀ y : ℝ → E d → ℝ} {P₁ Dy : Fin d → ℝ → E d → ℝ}
    (h : PSol D T 1 N y₀ (fun t x => F t x + P₀ t x) P₁ y Dy) (hy₀ : MemLp y₀ 2 (om D))
    (hF : MemLp (uncurry F) 2 (Qm D T)) (hP₀ : MemLp (uncurry P₀) 2 (Qm D T))
    (hP₁ : ∀ i, MemLp (uncurry (P₁ i)) 2 (Qm D T))
    (h0 : ∀ᵐ x ∂om D, y₀ x ≤ 0)
    (hs : ∀ᵐ q ∂Qm D T, F q.1 q.2 ≤ y q.1 q.2 ∨ y q.1 q.2 ≤ 0)
    (hP : ∀ᵐ t ∂tm T, pF D (P₀ t) (fun i => P₁ i t) (fun x => xdG (y t x))
      (fun i x => deriv xdG (y t x) * Dy i t x) ≤ 0) : ∀ᵐ q ∂Qm D T, y q.1 q.2 ≤ 0 := by
  have hc := xdG_C1.continuous
  have hJ : Continuous xdJ := continuous_iff_continuousAt.mpr fun r => (xdJ_deriv r).continuousAt
  have hm := h.mem.aestronglyMeasurable
  have hv : MemLp (uncurry fun t x => xdG (y t x)) 2 (Qm D T) :=
    .of_bound (hc.comp_aestronglyMeasurable hm) 1 (.of_forall fun q => xdG_le _)
  have hD (i) : MemLp (uncurry fun t x => deriv xdG (y t x) * Dy i t x) 2 (Qm D T) :=
    memLp_mul_bdd (xdG_C1.continuous_deriv_one.comp_aestronglyMeasurable hm)
      (.of_forall fun q => xdG_deriv_le _) (h.memD i)
  have ib := xsg_bI (X := Prod.snd) (v := fun q x => xdG (y q.1 x))
    (Dv := fun i q x => deriv xdG (y q.1 x) * Dy i q.1 x)
    (fun {_ f} ha hf => sg_mul_cont (a := fun t x => f (t, x)) ha hf) hN.c1 h.mem h.memD hv hD
  have i2 := (imul hP₀ hv).add (integrable_finsetSum Finset.univ fun i _ => imul (hP₁ i) (hD i))
  have i1 := (imul hF hv).add i2
  have i3 := ((integrable_finsetSum Finset.univ fun i _ => imul (h.memD i) (hD i)).add
    (imul h.mem hv)).add (ib.const_mul 1)
  have hB : Integrable (fun t => pF D (fun x => F t x + P₀ t x) (fun i => P₁ i t)
      (fun x => xdG (y t x)) fun i x => deriv xdG (y t x) * Dy i t x) (tm T) := by
    simpa only [pF, add_mul, add_assoc, Pi.add_apply, uncurry] using
      i1.integral_prod_left
  have hA : Integrable (fun t => aF D 1 N (y t) (fun i => Dy i t) (fun x => xdG (y t x))
      fun i x => deriv xdG (y t x) * Dy i t x) (tm T) := i3.integral_prod_left
  have hle : ∀ᵐ t ∂tm T, pF D (fun x => F t x + P₀ t x) (fun i => P₁ i t) (fun x => xdG (y t x))
      (fun i x => deriv xdG (y t x) * Dy i t x) ≤ aF D 1 N (y t) (fun i => Dy i t)
        (fun x => xdG (y t x)) fun i x => deriv xdG (y t x) * Dy i t x := by
    filter_upwards [hP, ae_slice hs, h.h1, i1.prod_right_ae, i2.prod_right_ae, i3.prod_right_ae,
      ib.prod_right_ae] with t p1 p2 p3 i1 i2 i3 ib
    have e := integral_mono_ae (i1.add ib) (i3.add i2) (p2.mono fun x hx => by
      have a : 0 ≤ ∑ i, Dy i t x * (deriv xdG (y t x) * Dy i t x) := Finset.sum_nonneg fun i _ => by
        have := mul_nonneg (xdG_deriv_nonneg (y t x)) (mul_self_nonneg (Dy i t x))
        linarith
      have b : F t x * xdG (y t x) ≤ y t x * xdG (y t x) := by
        rcases hx with hx | hx
        · exact mul_le_mul_of_nonneg_right hx (xdG_nonneg _)
        · simp [xdG_zero hx]
      simp only [Pi.add_apply, uncurry]
      linarith)
    rw [integral_add' i1 ib, integral_add' i3 i2] at e
    have := bF_comp_nonneg hN xdG_C1 xdG_deriv_le (fun r => ?_) p3
    · unfold pF at p1 ⊢
      unfold aF
      unfold bF at this
      simp only [Pi.add_apply, uncurry] at e
      simp only [add_mul, add_assoc] at e ⊢
      linarith
    · rcases le_total r 0 with hr | hr
      · simp [xdG_zero hr]
      · exact mul_nonneg hr (xdG_nonneg r)
  have := ta_ae_of_slice (F := fun t x => xdJ (y t x)) (F' := fun _ _ => 0)
    (hJ.comp_aestronglyMeasurable hm) aestronglyMeasurable_const ?_
  · exact this.mono fun q hq => le_of_not_gt fun h1 => (xdJ_pos h1).ne' hq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht := Ioo_subset_Icc_self ht
  have r := ta_restrict_le le_rfl ht.2
  have k1 := psol_entropy hN zero_le_one hT hy₀ (by exact hF.add hP₀) hP₁ h xdG_C1
    (xdG_zero le_rfl) xdG_deriv_le xdJ_deriv (xdJ_neg le_rfl) t ht
  have k2 := integral_mono_ae (hB.mono_measure r)
    (hA.mono_measure r) (ae_mono r hle)
  have k3 := integral_eq_zero_of_ae (h0.mono fun x hx => xdJ_neg hx)
  have hy := h.slice t ht
  exact (integral_eq_zero_iff_of_nonneg (fun x => xdJ_nonneg _)
    ((hy.integrable one_le_two).mono (hJ.comp_aestronglyMeasurable hy.aestronglyMeasurable)
      (.of_forall fun x => xsg_J_le _))).mp
    (le_antisymm (by linarith) (integral_nonneg fun x => xdJ_nonneg _))

/-- the spatially constant comparison solution -/
private lemma xsg_const {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (M k : ℝ) :
    PSol D T 1 N (fun _ => M)
      (fun t x => k + (M + k * t) + (M + k * t) * ∑ i, partialDeriv i (N i) x)
      (fun i t x => (M + k * t) * N i x) (fun t _ => M + k * t) fun _ _ _ => 0 := by
  have hθ : Continuous fun t : ℝ => M + k * t := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hθ.continuousOn
  have hc (c : ℝ) : H1 D (fun _ => c) fun _ _ => 0 :=
    (H1.of_smooth contDiff_const).congr .rfl fun i => .of_forall fun x => by simp [partialDeriv]
  refine ⟨memLp_fst (.of_bound hθ.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Ioo).mono
    fun t ht => hC t (Ioo_subset_Icc_self ht))), fun i => .zero',
    .of_forall fun t => hc _, fun t _ => memLp_const _, fun t ht η Dη hη => ?_⟩
  have h1 : Integrable η (om D) := hη.mem.integrable one_le_two
  have hj := h1.add (xsg_bI (X := fun x => x) (u := fun _ _ => 1) (Du := fun _ _ _ => 0)
    (v := fun _ => η) (Dv := fun i _ => Dη i) (fun ha hf => (memLp_mul_bdd ha.aestronglyMeasurable
    (cont_bdd D ha).choose_spec.2 hf).ae_eq (.of_forall fun x => mul_comm _ _))
    hN.c1 (hc 1).mem (hc 1).memD hη.mem hη.memD)
  set A := ∫ x in D.carrier, (η + bI N (fun _ => 1) (fun _ _ => 0) η Dη) x with hA
  have e1 (r : ℝ) : aF D 1 N (fun _ => M + k * r) (fun _ _ => 0) η Dη = (M + k * r) * A := by
    rw [hA, aF, ← integral_const_mul]
    congr with x
    simp [bI, mul_add, Finset.mul_sum, mul_assoc, mul_left_comm]
  have e2 (r : ℝ) : pF D (fun x => k + (M + k * r) + (M + k * r) *
      ∑ i, partialDeriv i (N i) x) (fun i x => (M + k * r) * N i x) η Dη =
        (M + k * r) * A + k * ∫ x in D.carrier, η x := by
    rw [hA, pF, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hj.const_mul _) (h1.const_mul _)]
    congr with x
    simp only [bI, zero_mul, zero_add, one_mul, mul_add, Finset.mul_sum, add_mul,
      Finset.sum_mul, Finset.sum_add_distrib, Pi.add_apply]
    ring_nf
  simp only [e1, e2]
  rw [integral_add (by exact (hθ.mul continuous_const).integrableOn_Ioc) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const]
  simp only [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le ht.1, smul_eq_mul]
  ring

/-- the data of a constant are a multiple of the boundary form -/
private lemma xsg_pc (N : Fin d → E d → ℝ) (c : ℝ) (v : E d → ℝ) (Dv : Fin d → E d → ℝ) :
    pF D (fun x => c * ∑ i, partialDeriv i (N i) x) (fun i x => c * N i x) v Dv =
      c * bF D N (fun _ => 1) (fun _ _ => 0) v Dv := by
  rw [pF, bF, ← integral_const_mul]
  congr with x
  simp only [bI, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- the functional is linear in the data -/
private lemma xsg_sub {f f' v : E d → ℝ} {g g' w : Fin d → E d → ℝ} (h0 : MemLp f 2 (om D))
    (h1 : ∀ i, MemLp (g i) 2 (om D)) (h0' : MemLp f' 2 (om D)) (h1' : ∀ i, MemLp (g' i) 2 (om D))
    (hv : MemLp v 2 (om D)) (hD : ∀ i, MemLp (w i) 2 (om D)) :
    pF D (fun x => f x - f' x) (fun i x => g i x - g' i x) v w = pF D f g v w - pF D f' g' v w := by
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_sub
    ((imul h0 hv).add (integrable_finsetSum Finset.univ fun i _ => imul (h1 i) (hD i)))
    ((imul h0' hv).add (integrable_finsetSum Finset.univ fun i _ => imul (h1' i) (hD i))))
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- signs of the boundary data of a context -/
private lemma xsg_sign (c : Ctx d) (hc : c.Ok) : ∀ᵐ t ∂tm c.P.T, ∀ u Du, H1 c.P.dom u Du →
    0 ≤ pF c.P.dom (c.Γ₀ t) (fun i => c.Γ₁ i t) (fun x => xdG (u x))
      (fun i x => deriv xdG (u x) * Du i x) ∧
    pF c.P.dom (c.Γ₀ t) (fun i => c.Γ₁ i t) (fun x => xdG (u x))
      (fun i x => deriv xdG (u x) * Du i x) ≤ c.P.M₀ * (c.cS + 1) *
        bF c.P.dom c.N (fun _ => 1) (fun _ _ => 0) (fun x => xdG (u x))
          fun i x => deriv xdG (u x) * Du i x := by
  have := hc.nf.fin
  filter_upwards [sg_slice hc.hyp.σΓ_memLp, Measure.ae_ae_of_ae_prod hc.hyp.σΓ_bounds, hc.Γ_eq,
    slice_memLp hc.Γ₀_mem, ae_all_iff.mpr fun i => slice_memLp (hc.Γ₁_mem i)]
    with t p2 p3 p4 p5 p6 u Du hu
  exact bdry_sign (xsg_NF hc.nf) p2 (p3.mono fun x hx => hx.1) hc.hyp.M₀_pos.le
    (p3.mono fun x hx => hx.2) p5 p6 p4 xdG_C1 xdG_deriv_le xdG_nonneg hu

/-- the lactate density is nonnegative -/
private lemma sigma_nonneg (c : Ctx d) (hc : c.Ok) {F y : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm c.P.dom c.P.T))
    (h : PSol c.P.dom c.P.T 1 c.N c.P.σ₀ (fun t x => F t x + c.Γ₀ t x) c.Γ₁ y Dy)
    (hs : ∀ᵐ q ∂Qm c.P.dom c.P.T, y q.1 q.2 < 0 → y q.1 q.2 ≤ F q.1 q.2) :
    ∀ᵐ q ∂Qm c.P.dom c.P.T, 0 ≤ y q.1 q.2 := by
  have h0 := xsg_const (T := c.P.T) hc.nf 0 0
  simp only [zero_mul, add_zero] at h0
  have h := PSol.sub hc.nf MemLp.zero' hc.hyp.σ₀_memLp MemLp.zero'
    (by exact hF.add hc.Γ₀_mem) (fun _ => MemLp.zero') hc.Γ₁_mem h0 h
  simp only [zero_sub, neg_add] at h
  refine (xsg_max hc.nf hc.hyp.T_pos h hc.hyp.σ₀_memLp.neg hF.neg hc.Γ₀_mem.neg
    (fun i => (hc.Γ₁_mem i).neg) (hc.hyp.σ₀_bounds.mono fun x hx => neg_nonpos.mpr hx.1)
    (hs.mono fun q hq => ?_) ?_).mono fun q hq => neg_nonpos.mp hq
  · rcases lt_or_ge (y q.1 q.2) 0 with hr | hr
    · exact .inl (neg_le_neg (hq hr))
    · exact .inr (neg_nonpos.mpr hr)
  · filter_upwards [h.h1, xsg_sign c hc] with t p1 p2
    refine (le_of_eq ?_).trans (neg_nonpos.mpr (p2 _ _ p1).1)
    simp only [pF, neg_mul, Finset.sum_neg_distrib, ← neg_add, integral_neg]

/-- upper bound of the lactate density -/
private lemma sigma_le (c : Ctx d) (hc : c.Ok) {F y : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm c.P.dom c.P.T))
    (h : PSol c.P.dom c.P.T 1 c.N c.P.σ₀ (fun t x => F t x + c.Γ₀ t x) c.Γ₁ y Dy) {k : ℝ}
    (hk : 0 ≤ k) (hs : ∀ᵐ q ∂Qm c.P.dom c.P.T, F q.1 q.2 ≤ k + y q.1 q.2) :
    ∃ M : ℝ, ∀ᵐ q ∂Qm c.P.dom c.P.T, y q.1 q.2 ≤ M := by
  have := hc.nf.fin
  have hN := xsg_NF hc.nf
  set M := max c.P.M₀ (c.P.M₀ * (c.cS + 1))
  have hK := xsg_const (T := c.P.T) hN M k
  have hKi (i) := sg_mul_cont (hN.c1 i).continuous hK.mem
  have hKd := sg_mul_cont (sg_divN_cont hN.c1) hK.mem
  have hk' := (memLp_const (μ := Qm c.P.dom c.P.T) (p := 2) k).add hK.mem
  have hy := hc.hyp.σ₀_memLp
  have h := PSol.sub hN hy (memLp_const M) (by exact hF.add hc.Γ₀_mem) (by exact hk'.add hKd)
    hc.Γ₁_mem hKi h hK
  simp only [add_sub_add_comm] at h
  have hp : ∀ᵐ t ∂tm c.P.T, pF c.P.dom (fun x => c.Γ₀ t x - (M + k * t) * ∑ i,
      partialDeriv i (c.N i) x) (fun i x => c.Γ₁ i t x - (M + k * t) * c.N i x)
      (fun x => xdG (y t x - (M + k * t)))
      (fun i x => deriv xdG (y t x - (M + k * t)) * (Dy i t x - 0)) ≤ 0 := by
    filter_upwards [h.h1, xsg_sign c hc, slice_memLp hc.Γ₀_mem, slice_memLp hKd,
      ae_all_iff.mpr fun i => slice_memLp (hc.Γ₁_mem i),
      ae_all_iff.mpr fun i => slice_memLp (hKi i),
      ae_restrict_mem measurableSet_Ioo] with t p1 p2 p3 p4 p5 p6 ht
    have hm := p1.mem.aestronglyMeasurable
    have b := bdry_sign hN (g := fun _ => 0) (Γ₀ := fun _ => 0) (Γ₁ := fun _ _ => 0) MemLp.zero'
      (.of_forall fun _ => le_rfl) zero_le_one (.of_forall fun _ => zero_le_one) MemLp.zero'
      (fun _ => MemLp.zero') (fun η _ => by simp [pF]) xdG_C1 xdG_deriv_le xdG_nonneg p1
    have b := nonneg_of_mul_nonneg_right (b.1.trans b.2) (by linarith [hc.nf.cS0])
    have e := mul_le_mul_of_nonneg_right ((le_max_right c.P.M₀ (c.P.M₀ * (c.cS + 1))).trans
      (le_add_of_nonneg_right (mul_nonneg hk ht.1.le))) b
    rw [xsg_sub p3 p5 p4 p6 (.of_bound (xdG_C1.continuous.comp_aestronglyMeasurable hm) 1
      (.of_forall fun x => xdG_le _)) fun i => memLp_mul_bdd
        (xdG_C1.continuous_deriv_one.comp_aestronglyMeasurable hm)
        (.of_forall fun x => xdG_deriv_le _) (p1.memD i), xsg_pc]
    linarith [(p2 _ _ p1).2]
  refine ⟨M + k * c.P.T, ?_⟩
  filter_upwards [xsg_max hN hc.hyp.T_pos h (hy.sub (memLp_const M)) (hF.sub hk')
    (hc.Γ₀_mem.sub hKd) (fun i => (hc.Γ₁_mem i).sub (hKi i))
    (hc.hyp.σ₀_bounds.mono fun x hx => sub_nonpos.mpr (hx.2.trans (le_max_left _ _)))
    (hs.mono fun q hq => .inl (by linarith)) hp,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with q h1 h2
  nlinarith [h2.2]

end LactateRangePart

/-! ### The truncated sources and the existence of a step

The truncated sources are bounded and Lipschitz, and every admissible input has an output. -/

section NonlinearTermsPart

open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- two numbers bounded by `X` at distance at most `X s` -/
private def xh_B (X s x y : ℝ) : Prop := |x| ≤ X ∧ |y| ≤ X ∧ |x - y| ≤ X * s

variable {X Y s x x' y y' : ℝ}

private lemma xh_B.sub (h : xh_B X s x x') (k : xh_B Y s y y') : xh_B (X + Y) s (x - y)
    (x' - y') := by
  unfold xh_B at *; grind

private lemma xh_B.add (h : xh_B X s x x') (k : xh_B Y s y y') : xh_B (X + Y) s (x + y)
    (x' + y') := by
  unfold xh_B at *; grind

private lemma xh_B.mul (h : xh_B X s x x') (k : xh_B Y s y y') :
    xh_B (2 * (X * Y)) s (x * y) (x' * y') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := k
  have a := mul_le_mul h1 k1 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have b := mul_le_mul h2 k2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have e := mul_le_mul h1 k3 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have f := mul_le_mul h3 k2 (abs_nonneg _) ((abs_nonneg _).trans h3)
  have g := abs_add_le (x * (y - y')) ((x - x') * y')
  rw [show x * (y - y') + (x - x') * y' = x * y - x' * y' by ring] at g
  have := abs_nonneg (x * y)
  simp only [xh_B, abs_mul] at *
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma xh_cst (hs : 0 ≤ s) (h : |x| ≤ X) : xh_B X s x x :=
  ⟨h, h, by simpa using mul_nonneg ((abs_nonneg _).trans h) hs⟩

private lemma xh_mk {m M K : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hx : x ∈ Icc m M) (hy : y ∈ Icc m M)
    (h : |x - y| ≤ K * s) : xh_B (|m| + |M| + K) s x y := by
  have b {x} (hx : x ∈ Icc m M) := abs_le_max_abs_abs hx.1 hx.2
  have := max_le_add_of_nonneg (abs_nonneg m) (abs_nonneg M)
  exact ⟨by linarith [b hx], by linarith [b hy], h.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))) hs)⟩

private lemma xh_pr_mem {lo hi : ℝ} (h : lo ≤ hi) (r : ℝ) : pr lo hi r ∈ Icc lo hi := by grind [pr]

private lemma xh_pr {lo hi : ℝ} (h : lo ≤ hi) (k : |x - y| ≤ s) :
    xh_B (|lo| + |hi| + 1) s (pr lo hi x) (pr lo hi y) :=
  xh_mk one_pos.le ((abs_nonneg _).trans k) (xh_pr_mem h _) (xh_pr_mem h _) (by grind [pr])

/-- bounded Lipschitz functions of two variables -/
private lemma xh_G {G : ℝ → ℝ → ℝ} (h : ∃ K, LipschitzWith K (uncurry G)) {m M : ℝ}
    (hb : ∀ a b, m ≤ G a b ∧ G a b ≤ M) : ∃ X, ∀ {a a' b b' s : ℝ}, |a - a'| ≤ s →
      |b - b'| ≤ s → xh_B X s (G a b) (G a' b') := by
  obtain ⟨K, hK⟩ := h
  exact ⟨_, fun {a a' b b' s} h1 h2 => xh_mk K.2 ((abs_nonneg _).trans h1) (hb _ _) (hb _ _)
    ((hK.dist_le_mul (a, b) (a', b')).trans (mul_le_mul_of_nonneg_left (max_le h1 h2) K.2))⟩

/-- increments of `σ / (k + σ)` -/
private lemma xh_quot {k k' c : ℝ} (hc : 0 < c) (hk : c ≤ k) (hk' : c ≤ k') (hx : 0 ≤ x)
    (hy : 0 ≤ y)
    (h : |x - y| ≤ s) (h2 : xh_B X s k k') :
    xh_B (1 + (1 + X) / c) s (x / (k + x)) (y / (k' + y)) := by
  have p : 0 < k + x := by linarith
  have q : 0 < k' + y := by linarith
  have hX := (abs_nonneg _).trans h2.1
  have hs := (abs_nonneg _).trans h
  have u {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) : |x / (k + x)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have h1 : 0 ≤ (1 + X) / c := by positivity
  refine ⟨by linarith [u (hc.le.trans hk) hx], by linarith [u (hc.le.trans hk') hy], ?_⟩
  have e : x / (k + x) - y / (k' + y) = ((x - y) * (k' / (y + k')) -
    y / (k' + y) * (k - k')) / (k + x) := by
    rw [add_comm y]; field_simp; ring
  have b1 := mul_le_mul h (u hy (hc.le.trans hk')) (abs_nonneg _) hs
  have b2 := mul_le_mul (u (hc.le.trans hk') hy) h2.2.2 (abs_nonneg _) zero_le_one
  rw [← abs_mul] at b1 b2
  rw [e, abs_div, abs_of_pos p]
  refine (div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add b1 b2)) hc
    (hk.trans (by linarith))).trans ?_
  rw [add_mul]; ring_nf; linarith

variable {P : Model d}

/-- `β + π` is Lipschitz on compact subintervals -/
private lemma xh_bπ (hP : P.Hypotheses) {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₂ < 1) :
    ∃ K, LipschitzOnWith K (bπ P) (Icc r₁ r₂) := by
  obtain ⟨L, hL⟩ := hP.perturb_lipschitz
  obtain ⟨K, hK⟩ := ((hP.βhat_contDiffOn.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).mono
    fun r (hr : r ∈ Icc r₁ r₂) => ⟨h1.trans_le hr.1, hr.2.trans_lt h2⟩).exists_lipschitzOnWith
      one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact ⟨_, hK.add hL.lipschitzOnWith⟩

private lemma xh_bπ' (hP : P.Hypotheses) {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₂ < 1) (h : r₁ ≤ r₂) :
    ∃ X, ∀ {x y s}, |x - y| ≤ s → xh_B X s (bπ P (pr r₁ r₂ x)) (bπ P (pr r₁ r₂ y)) := by
  obtain ⟨K, hK⟩ := xh_bπ hP h1 h2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  have m r := xh_pr_mem h r
  refine ⟨_, fun {x y s} k => xh_mk K.2 ((abs_nonneg _).trans k) (abs_le.1 (hC _ (m _)))
    (abs_le.1 (hC _ (m _))) ((hK.dist_le_mul _ (m x) _ (m y)).trans
      (mul_le_mul_of_nonneg_left ?_ K.2))⟩
  change |_| ≤ _
  grind [pr]

/-- increments of the strain -/
private lemma xh_strain (Du Du' : Fin d → Fin d → ℝ → E d → ℝ) (t : ℝ) (x : E d) :
    ‖strain Du t x - strain Du' t x‖ ≤ ∑ α, ∑ i, |Du α i t x - Du' α i t x| := by
  have h0 : 0 ≤ ∑ α, ∑ i, |Du α i t x - Du' α i t x| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 (α i) : |Du α i t x - Du' α i t x| ≤ ∑ α, ∑ i, |Du α i t x - Du' α i t x| :=
    (Finset.single_le_sum (f := fun i => |Du α i t x - Du' α i t x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun α => ∑ i, |Du α i t x - Du' α i t x|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ α))
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_
  have e : (strain Du t x - strain Du' t x) i j =
      ((Du i j t x - Du' i j t x) + (Du j i t x - Du' j i t x)) / 2 := by
    simp only [Pi.sub_apply, strain]; ring
  rw [e, Real.norm_eq_abs, abs_div, abs_two]
  have := abs_add_le (Du i j t x - Du' i j t x) (Du j i t x - Du' j i t x)
  linarith [h1 i j, h1 j i]

/-- second component of the control -/
private lemma xh_χ₂ {R : ℝ} {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} (h : P.ControlBound R χ) :
    AEStronglyMeasurable (uncurry χ.2) (Qm P.dom P.T) ∧
      ∀ᵐ y ∂Qm P.dom P.T, |χ.2 y.1 y.2| ≤ |R| := by
  obtain ⟨-, h3, h4⟩ := h
  rw [cyl_eq] at h3 h4
  exact ⟨h3, h4.mono fun y hy => hy.2.trans (le_abs_self R)⟩

/-- the sources are bounded and Lipschitz -/
private lemma xh_key {c : Ctx d} (hc : c.Ok) : ∃ X Y Z, ∀ a a' b b' :
    State d, ∀ᵐ y ∂Qm c.P.dom c.P.T,
    ∀ s, |a.φ y.1 y.2 - a'.φ y.1 y.2| ≤ s → |a.z y.1 y.2 - a'.z y.1 y.2| ≤ s →
      (|a.σ y.1 y.2 - a'.σ y.1 y.2| ≤ s → xh_B X s (gφ c a y.1 y.2) (gφ c a' y.1 y.2) ∧
        xh_B Y s (gσ c a y.1 y.2 - a.σ y.1 y.2) (gσ c a' y.1 y.2 - a'.σ y.1 y.2)) ∧
      (|a.φ y.1 y.2 - a'.φ y.1 y.2| + ‖strain b.Du y.1 y.2 - strain b'.Du y.1 y.2‖ ≤ s →
        xh_B Z s (gz c a b y.1 y.2) (gz c a' b' y.1 y.2)) := by
  have hP := hc.hyp
  obtain ⟨_, _, hc₁, hl⟩ := hP.k₂_bounds
  obtain ⟨_, jp⟩ := xh_G hP.p_lipschitz hP.p_bounds.choose_spec.2
  obtain ⟨_, jg⟩ := xh_G hP.g_lipschitz hP.g_bounds.choose_spec.2
  obtain ⟨_, jk⟩ := xh_G hP.k₁_lipschitz hP.k₁_bounds.choose_spec
  obtain ⟨_, jl⟩ := xh_G hP.k₂_lipschitz hl
  obtain ⟨_, jS⟩ := xh_G hP.S_lipschitz hP.S_bounds.choose_spec
  obtain ⟨_, jb⟩ := xh_bπ' hP hc.r₁_pos hc.r₂_lt hc.r_le
  obtain ⟨L, hL, h4⟩ := hP.Ψ_lipschitz
  obtain ⟨-, b1, -⟩ := χ_facts (dim_pos hP) hc.ctrl
  iterate 3 apply Exists.intro
  case h.h.h =>
    intro a a' b b'
    filter_upwards [b1, (xh_χ₂ hc.ctrl).2, mem_dom_ae c.P.dom c.P.T, hc.lo, hc.hi]
      with y y1 y2 y3 y4 y5 s hφ hz
    have hs := (abs_nonneg _).trans hφ
    have jz := xh_pr hc.r_le hz
    refine ⟨fun hσ => ?_, fun h => ?_⟩
    · have hσ' : |max (a.σ y.1 y.2) 0 - max (a'.σ y.1 y.2) 0| ≤ s := by grind
      have jφ := xh_pr hP.N_pos.le hφ
      simp only [gφ, gσ, Model.source, Model.uptake, div_eq_mul_inv _ c.P.N, mul_div_assoc,
        add_sub_cancel_right]
      exact ⟨(((((jp hσ' hz).sub (xh_cst hs y1)).mul jφ).mul ((xh_cst hs le_rfl).sub
        (jφ.mul (xh_cst hs le_rfl)))).sub (jφ.mul (jg hσ' hz))).add jφ,
        ((xh_cst hs y2).mul (jS hφ hz)).sub ((jk hφ hz).mul (xh_quot hc₁ (hl _ _).1 (hl _ _).1
          (le_max_right _ _) (le_max_right _ _) hσ' (jl hφ hz)))⟩
    · have v φ e : c.P.ι y.1 y.2 - c.P.Ψ (y.2, φ, e) ∈ Icc (bπ c.P c.r₁) (bπ c.P c.r₂) :=
        ⟨by linarith [y4 φ e], by linarith [y5 φ e]⟩
      exact ((xh_mk hL.le hs (v _ _) (v _ _) (by
          rw [sub_sub_sub_cancel_left, abs_sub_comm]
          exact (h4 _ y3.2 _ _ _ _).trans (mul_le_mul_of_nonneg_left h hL.le))).sub
        (jb hz)).add jz

private lemma xh_pr_cont (lo hi : ℝ) : Continuous (pr lo hi) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma xh_m {F : ℝ → E d → ℝ} (h : MemLp (uncurry F) 2 (Qm D T)) :
    AEMeasurable (fun y : ℝ × E d => F y.1 y.2) (Qm D T) := h.aestronglyMeasurable.aemeasurable

/-- composition with a continuous function of two variables -/
private lemma xh_comp {μ : Measure (ℝ × E d)} {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 2 (uncurry G))
    {f g : ℝ × E d → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun y => G (f y) (g y)) μ :=
  hG.continuous.measurable.comp_aemeasurable (hf.prodMk hg)

private lemma gφ_mem (c : Ctx d) (hc : c.Ok) : ∃ C, 0 ≤ C ∧ ∀ a, Inp c a →
    MemLp (uncurry (gφ c a)) 2 (Qm c.P.dom c.P.T) ∧
      ∀ᵐ y ∂Qm c.P.dom c.P.T, |gφ c a y.1 y.2| ≤ C := by
  obtain ⟨X, _, _, h⟩ := xh_key hc
  refine ⟨|X|, abs_nonneg _, fun a ha => ?_⟩
  have hb := (h a a a a).mono fun y hy => ((hy 0 (by simp) (by simp)).1 (by simp)).1.1.trans
    (le_abs_self X)
  refine ⟨memLp_of_bdd ?_ hb, hb⟩
  have hφ := (xh_pr_cont 0 c.P.N).measurable.comp_aemeasurable (xh_m ha.φ_mem)
  have hσ := (xh_m ha.σ_mem).max (aemeasurable_const (b := (0 : ℝ)))
  have hz := xh_m ha.z_mem
  exact (((((xh_comp hc.hyp.p_contDiff hσ hz).sub
    (xh_m (χ_facts (dim_pos hc.hyp) hc.ctrl).1)).mul hφ).mul
    (aemeasurable_const.sub (hφ.div_const _))).sub
    (hφ.mul (xh_comp hc.hyp.g_contDiff hσ hz))).add hφ |>.aestronglyMeasurable

private lemma gσ_mem (c : Ctx d) (hc : c.Ok) : ∃ C, 0 ≤ C ∧ ∀ a, Inp c a →
    MemLp (uncurry (gσ c a)) 2 (Qm c.P.dom c.P.T) ∧
      ∀ᵐ y ∂Qm c.P.dom c.P.T, |gσ c a y.1 y.2 - a.σ y.1 y.2| ≤ C := by
  obtain ⟨_, X, _, h⟩ := xh_key hc
  refine ⟨|X|, abs_nonneg _, fun a ha => ?_⟩
  have hb := (h a a a a).mono fun y hy => ((hy 0 (by simp) (by simp)).1 (by simp)).2.1.trans
    (le_abs_self X)
  refine ⟨?_, hb⟩
  have hφ := xh_m ha.φ_mem
  have hσ' := xh_m ha.σ_mem
  have hσ := hσ'.max (aemeasurable_const (b := (0 : ℝ)))
  have hz := xh_m ha.z_mem
  have hg := (((xh_χ₂ hc.ctrl).1.aemeasurable.mul (xh_comp hc.hyp.S_contDiff hφ hz)).sub
    (((xh_comp hc.hyp.k₁_contDiff hφ hz).mul hσ).div
      ((xh_comp hc.hyp.k₂_contDiff hφ hz).add hσ))).add hσ'
  convert (memLp_of_bdd (F := fun t x => gσ c a t x - a.σ t x)
    (hg.sub hσ').aestronglyMeasurable hb).add ha.σ_mem using 1
  ext y; simp [uncurry]

private lemma gz_mem (c : Ctx d) (hc : c.Ok) : ∃ C, 0 ≤ C ∧ ∀ a b, Inp c a →
    (∀ α i, MemLp (uncurry (b.Du α i)) 2 (Qm c.P.dom c.P.T)) →
    MemLp (uncurry (gz c a b)) 2 (Qm c.P.dom c.P.T) ∧
      ∀ᵐ y ∂Qm c.P.dom c.P.T, |gz c a b y.1 y.2| ≤ C := by
  have hP := hc.hyp
  obtain ⟨_, _, X, h⟩ := xh_key hc
  refine ⟨|X|, abs_nonneg _, fun a b ha hDu => ?_⟩
  have hb := (h a a b b).mono fun y hy => ((hy 0 (by simp) (by simp)).2 (by simp)).1.trans
    (le_abs_self X)
  refine ⟨memLp_of_bdd ?_ hb, hb⟩
  have hz := xh_m ha.z_mem
  have hO : MeasurableSet (c.P.dom.carrier ×ˢ (univ : Set (ℝ × (Fin d → Fin d → ℝ)))) :=
    c.P.dom.isOpen.measurableSet.prod .univ
  have h2 : AEMeasurable (fun y : ℝ × E d => strain b.Du y.1 y.2) (Qm c.P.dom c.P.T) :=
    .of_eval fun i => .of_eval fun j =>
      ((xh_m (hDu i j)).add (xh_m (hDu j i))).div_const 2
  let g (y : ℝ × E d) := (y.2, a.φ y.1 y.2, strain b.Du y.1 y.2)
  have hg : AEMeasurable g (Qm c.P.dom c.P.T) := measurable_snd.aemeasurable.prodMk
    ((xh_m ha.φ_mem).prodMk h2)
  have h3 := hP.Ψ_contDiffOn.continuousOn.aemeasurable (μ := (Qm c.P.dom c.P.T).map g) hO
  rw [Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hg hO).2
    ((mem_dom_ae _ _).mono fun y hy => ⟨hy.2, trivial⟩))] at h3
  have hι := hP.ι_memLp_top.aestronglyMeasurable
  rw [cyl_eq] at hι
  obtain ⟨K, hK⟩ := xh_bπ hP hc.r₁_pos hc.r₂_lt
  exact (((hι.aemeasurable.sub (h3.comp_aemeasurable hg)).sub ((hK.continuousOn.comp_continuous
    (xh_pr_cont _ _) (xh_pr_mem hc.r_le)).measurable.comp_aemeasurable hz)).add
    ((xh_pr_cont _ _).measurable.comp_aemeasurable hz)).aestronglyMeasurable

/-- the sources are Lipschitz -/
private lemma g_lip (c : Ctx d) (hc : c.Ok) : ∃ L, 0 ≤ L ∧ ∀ a a' b b' : State d,
    ∀ᵐ y ∂Qm c.P.dom c.P.T,
      |gφ c a y.1 y.2 - gφ c a' y.1 y.2| ≤ L * (|a.φ y.1 y.2 - a'.φ y.1 y.2| +
        |a.σ y.1 y.2 - a'.σ y.1 y.2| + |a.z y.1 y.2 - a'.z y.1 y.2|) ∧
      |gσ c a y.1 y.2 - gσ c a' y.1 y.2| ≤ L * (|a.φ y.1 y.2 - a'.φ y.1 y.2| +
        |a.σ y.1 y.2 - a'.σ y.1 y.2| + |a.z y.1 y.2 - a'.z y.1 y.2|) ∧
      |gz c a b y.1 y.2 - gz c a' b' y.1 y.2| ≤ L * (|a.φ y.1 y.2 - a'.φ y.1 y.2| +
        |a.z y.1 y.2 - a'.z y.1 y.2| + ∑ α, ∑ i, |b.Du α i y.1 y.2 - b'.Du α i y.1 y.2|) := by
  obtain ⟨X, Y, Z, h⟩ := xh_key hc
  refine ⟨|X| + |Y| + |Z| + 1, by positivity, fun a a' b b' => ?_⟩
  filter_upwards [h a a' b b'] with y hy
  have hS := xh_strain b.Du b'.Du y.1 y.2
  have hS0 := (norm_nonneg _).trans hS
  have p1 := abs_nonneg (a.φ y.1 y.2 - a'.φ y.1 y.2)
  have p2 := abs_nonneg (a.σ y.1 y.2 - a'.σ y.1 y.2)
  have p3 := abs_nonneg (a.z y.1 y.2 - a'.z y.1 y.2)
  have l {A s u v : ℝ} (h : xh_B A s u v) (hs : 0 ≤ s) (k : A ≤ |X| + |Y| + |Z|) :
      |u - v| + s ≤ (|X| + |Y| + |Z| + 1) * s := by nlinarith [h.2.2]
  have q := And.intro (le_abs_self X) (And.intro (le_abs_self Y) (le_abs_self Z))
  have r := And.intro (abs_nonneg X) (And.intro (abs_nonneg Y) (abs_nonneg Z))
  refine ⟨(le_add_of_nonneg_right ?_).trans (l ((hy _ ?_ ?_).1 ?_).1 ?_ ?_),
    le_trans (by grind) (l ((hy _ ?_ ?_).1 ?_).2 ?_ ?_),
    (le_add_of_nonneg_right ?_).trans (l ((hy _ ?_ ?_).2 ?_) ?_ ?_)⟩
  all_goals linarith

private lemma step_exists (c : Ctx d) (hc : c.Ok) {a : State d} (ha : Inp c a) : ∃ b, Step c a b :=
  by
  have hP := hc.hyp
  have hT := hP.T_pos
  obtain ⟨c₀, Cp, hF⟩ := model_form hP
  obtain ⟨Dφ₀, g₀, hφ₀, hg₀, hq₀⟩ := neumann_data hP.φ₀_mem
  obtain ⟨Dz₀, g₁, hz₀, hg₁, hq₁⟩ := neumann_data hP.z₀_mem
  have hbm (α i k l) : AEStronglyMeasurable
      (uncurry fun t x => c.P.B (a.φ t x) (a.z t x) α i k l) (Qm c.P.dom c.P.T) :=
    (hP.B_contDiff α i k l).continuous.comp_aestronglyMeasurable
      (ha.φ_mem.aestronglyMeasurable.prodMk ha.z_mem.aestronglyMeasurable)
  obtain ⟨w, Dw, hw⟩ := disp_exists hF (fun α i β j => (hP.A_symm α i β j).2) hT hc.Mb0
    (b := fun α i k l t x => c.P.B (a.φ t x) (a.z t x) α i k l) hbm
    (fun α i k l => .of_forall fun y => hc.Mb_le _ _ _ _ _ _) hc.f_mem hc.f_le hc.du₀ le_rfl
  let b₀ : State d :=
    { φ := 0, φt := 0, Dφ := 0, D2φ := 0, σ := 0, Dσ := 0, σb := 0
      u := fun t x α => c.P.u₀ x α + ∫ r in Ioc 0 t, w α r x
      w := fun t x α => w α t x
      Du := fun α i t x => c.Du₀ α i x + ∫ r in Ioc 0 t, Dw α i r x
      Dw := Dw, z := 0, zt := 0, Dz := 0, D2z := 0 }
  have hDu (α i) : MemLp (uncurry (b₀.Du α i)) 2 (Qm c.P.dom c.P.T) :=
    (memLp_snd ((hc.du₀ α).h1.memD i)).add (memLp_time_integral (hw.Dw_mem α i))
  obtain ⟨_, _, h1⟩ := gφ_mem c hc
  obtain ⟨_, _, h2⟩ := gσ_mem c hc
  obtain ⟨_, _, h3⟩ := gz_mem c hc
  obtain ⟨φ, φt, Dφ, hφ⟩ := ssol_exists hc.nf hT hφ₀ hg₀ hq₀ (h1 a ha).1
  obtain ⟨z, zt, Dz, hz⟩ := ssol_exists hc.nf hT hz₀ hg₁ hq₁ (h3 a b₀ ha hDu).1
  obtain ⟨σ, Dσ, hσ⟩ := psol_exists hc.nf zero_le_one hT hP.σ₀_memLp
    (F₀ := fun t x => gσ c a t x + c.Γ₀ t x) ((h2 a ha).1.add hc.Γ₀_mem) hc.Γ₁_mem
  exact ⟨{ b₀ with φ := φ, φt := φt, Dφ := Dφ, σ := σ, Dσ := Dσ, z := z, zt := zt, Dz := Dz },
    { φ := hφ, σ := hσ, z := hz, disp := hw
      u_eq := fun _ _ _ => .rfl
      Du_eq := .of_forall fun _ _ _ => .rfl
      Du_mem := hDu }⟩

private lemma Step.inp {c : Ctx d} (hc : c.Ok) {a b : State d} (h : Step c a b) : Inp c b :=
  have _ := hc
  ⟨h.φ.mem, h.σ.mem, h.z.mem, h.φ.der,
    fun i => sliceDeriv_iff.mpr ⟨h.σ.mem, h.σ.memD i, h.σ.h1.mono fun _ ht => ht.weak i⟩, h.z.der⟩

end NonlinearTermsPart

/-! ### First order bounds and the displacement of a step

Bounds of the gradients and of the time differences of the output, and the `L⁴(Ω)` bound of the
displacement gradient by the `H²(Ω)` estimate. -/

section StepFirstPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- weighted squared norm in `L²(0,T;H¹)` -/
private noncomputable def xi_W (D : C2Domain d) (T l : ℝ) (y : ℝ → E d → ℝ)
    (Dy : Fin d → ℝ → E d → ℝ) : ℝ :=
  ∫ t in Ioo 0 T, Real.exp (-(l * t)) * (n2 (om D) (y t) ^ 2 + ∑ i, n2 (om D) (Dy i t) ^ 2)

/-- multiplication by the weight keeps integrability -/
private lemma xi_exp_int {f : ℝ → ℝ} (hf : Integrable f (tm T)) {l : ℝ} (hl : 0 < l) :
    Integrable (fun t => Real.exp (-(l * t)) * f t) (tm T) := by
  refine hf.bdd_mul (c := 1) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by have := mul_pos hl ht.1; linarith)

/-- integrability of the squared `H¹` norm -/
private lemma xi_sq_int {y : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (hy : MemLp (uncurry y) 2 (Qm D T))
    (hD : ∀ i, MemLp (uncurry (Dy i)) 2 (Qm D T)) :
    Integrable (fun t => n2 (om D) (y t) ^ 2 + ∑ i, n2 (om D) (Dy i t) ^ 2) (tm T) :=
  (n2_sq_integrable hy).add (integrable_finsetSum _ fun i _ => n2_sq_integrable (hD i))

/-- the square of a norm of a sum -/
private lemma xi_sq_le {μ : Measure (E d)} {f g h : E d → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (e : ∀ x, f x = g x + h x) : n2 μ f ^ 2 ≤ 2 * n2 μ g ^ 2 + 2 * n2 μ h ^ 2 := by
  have e1 : f = fun x => g x + h x := funext e
  have h1 := n2_add_le hg hh
  rw [← e1] at h1
  have h2 := pow_le_pow_left₀ (n2_nonneg f) h1 2
  nlinarith [sq_nonneg (n2 μ g - n2 μ h)]

/-- triangle inequality for the weighted norm -/
private lemma xi_W_le {y z : ℝ → E d → ℝ} {Dy Dz : Fin d → ℝ → E d → ℝ} {l : ℝ} (hl : 0 < l)
    (hy : MemLp (uncurry y) 2 (Qm D T))
    (hDy : ∀ i, MemLp (uncurry (Dy i)) 2 (Qm D T))
    (hz : MemLp (uncurry z) 2 (Qm D T))
    (hDz : ∀ i, MemLp (uncurry (Dz i)) 2 (Qm D T)) :
    xi_W D T l y Dy ≤ 2 * xi_W D T l (fun t x => y t x - z t x) (fun i t x => Dy i t x - Dz i t x) +
      2 * xi_W D T l z Dz := by
  have hs : MemLp (uncurry fun t x => y t x - z t x) 2 (Qm D T) := hy.sub hz
  have hsD (i) : MemLp (uncurry fun t x => Dy i t x - Dz i t x) 2 (Qm D T) :=
    (hDy i).sub (hDz i)
  have i1 := xi_exp_int (xi_sq_int hy hDy) hl
  have i2 := xi_exp_int (xi_sq_int hs hsD) hl
  have i3 := xi_exp_int (xi_sq_int hz hDz) hl
  rw [xi_W, xi_W, xi_W, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i2.const_mul 2) (i3.const_mul 2)]
  refine integral_mono_ae i1 ((i2.const_mul 2).add (i3.const_mul 2)) ?_
  filter_upwards [slice_memLp hs, slice_memLp hz, ae_all_iff.mpr fun i => slice_memLp (hsD i),
    ae_all_iff.mpr fun i => slice_memLp (hDz i)] with t h1 h2 h3 h4
  have e0 := xi_sq_le (f := y t) h1 h2 fun x => by ring
  have e1 : ∑ i, n2 (om D) (Dy i t) ^ 2 ≤
      2 * ∑ i, n2 (om D) (fun x => Dy i t x - Dz i t x) ^ 2 + 2 * ∑ i, n2 (om D) (Dz i t) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => xi_sq_le (f := Dy i t) (h3 i) (h4 i) fun x => by ring
  have e2 := mul_le_mul_of_nonneg_left (add_le_add e0 e1) (Real.exp_pos (-(l * t))).le
  refine e2.trans (le_of_eq ?_)
  ring

/-- the gradient over the cylinder is bounded by the weighted norm -/
private lemma xi_grad_le {y : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ} {l : ℝ} (hl : 0 < l)
    (hy : MemLp (uncurry y) 2 (Qm D T))
    (hDy : ∀ i, MemLp (uncurry (Dy i)) 2 (Qm D T)) (i : Fin d) :
    n2 (Qm D T) (uncurry (Dy i)) ^ 2 ≤ Real.exp (l * T) * xi_W D T l y Dy := by
  rw [n2_sq_int (hDy i), xi_W, ← integral_const_mul]
  refine integral_mono_ae (n2_sq_integrable (hDy i))
    ((xi_exp_int (xi_sq_int hy hDy) hl).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have e1 : n2 (om D) (Dy i t) ^ 2 ≤ n2 (om D) (y t) ^ 2 + ∑ i, n2 (om D) (Dy i t) ^ 2 :=
    (Finset.single_le_sum (f := fun i => n2 (om D) (Dy i t) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have e2 : 1 ≤ Real.exp (l * T) * Real.exp (-(l * t)) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [ht.2, hl])
  have e3 : 0 ≤ n2 (om D) (y t) ^ 2 + ∑ i, n2 (om D) (Dy i t) ^ 2 := (sq_nonneg _).trans e1
  change n2 (om D) (Dy i t) ^ 2 ≤ Real.exp (l * T) * (Real.exp (-(l * t)) *
    (n2 (om D) (y t) ^ 2 + ∑ i, n2 (om D) (Dy i t) ^ 2))
  rw [← mul_assoc]
  exact e1.trans (le_mul_of_one_le_left e3 e2)

/-- weighted bound of a source that differs from `s` by a bounded function -/
private lemma xi_src_le {g s : ℝ → E d → ℝ} {Ds : Fin d → ℝ → E d → ℝ} {C l : ℝ} (hC : 0 ≤ C)
    (hl : 0 < l)
    (hT : 0 < T) (hg : MemLp (uncurry g) 2 (Qm D T))
    (hs : MemLp (uncurry s) 2 (Qm D T))
    (hDs : ∀ i, MemLp (uncurry (Ds i)) 2 (Qm D T))
    (h : ∀ᵐ y ∂Qm D T, |g y.1 y.2 - s y.1 y.2| ≤ C) :
    ∫ t in Ioo 0 T, Real.exp (-(l * t)) * n2 (om D) (g t) ^ 2 ≤
      2 * (C * √((om D).real univ)) ^ 2 * T + 2 * xi_W D T l s Ds := by
  have i1 := xi_exp_int (n2_sq_integrable hg) hl
  have i3 := xi_exp_int (xi_sq_int hs hDs) hl
  have i2 : Integrable (fun _ : ℝ => 2 * (C * √((om D).real univ)) ^ 2) (tm T) :=
    integrable_const _
  have e0 : ∫ _ in Ioo 0 T, 2 * (C * √((om D).real univ)) ^ 2 =
      2 * (C * √((om D).real univ)) ^ 2 * T := by
    simp [hT.le, mul_comm]
  rw [← e0, xi_W, ← integral_const_mul, ← integral_add i2 (i3.const_mul 2)]
  refine integral_mono_ae i1 (i2.add (i3.const_mul 2)) ?_
  have hd : MemLp (uncurry fun t x => g t x - s t x) 2 (Qm D T) := hg.sub hs
  filter_upwards [slice_memLp hd, slice_memLp hs, ae_slice h, ae_restrict_mem measurableSet_Ioo]
    with t h1 h2 h3 ht
  have e1 := xi_sq_le (f := g t) h1 h2 fun x => by ring
  have e2 : n2 (om D) (fun x => g t x - s t x) ^ 2 ≤ (C * √((om D).real univ)) ^ 2 :=
    pow_le_pow_left₀ (n2_nonneg _) (n2_le_of_abs_le hC h3) 2
  have e3 : Real.exp (-(l * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_pos hl ht.1; linarith)
  have e4 := (Real.exp_pos (-(l * t))).le
  have e5 : 0 ≤ ∑ i, n2 (om D) (Ds i t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e6 := mul_le_mul_of_nonneg_left (e1.trans (add_le_add_left (mul_le_mul_of_nonneg_left e2
    (zero_le_two)) _)) e4
  have e7 := mul_le_mul_of_nonneg_right e3
    (by positivity : 0 ≤ 2 * (C * √((om D).real univ)) ^ 2)
  have e8 := mul_nonneg e4 e5
  change Real.exp (-(l * t)) * n2 (om D) (g t) ^ 2 ≤ 2 * (C * √((om D).real univ)) ^ 2 +
    2 * (Real.exp (-(l * t)) * (n2 (om D) (s t) ^ 2 + ∑ i, n2 (om D) (Ds i t) ^ 2))
  nlinarith

/-- bounds of a strong solution with a bounded source -/
private lemma xi_strong {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T) {y₀ : E d → ℝ}
    (hy₀ : MemNeumannH2 D.carrier y₀) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ (F y yt : ℝ → E d → ℝ) (Dy : Fin d → ℝ → E d → ℝ),
      MemLp (uncurry F) 2 (Qm D T) → (∀ᵐ q ∂Qm D T, |F q.1 q.2| ≤ K) →
      SSol D T y₀ F y yt Dy → (∀ i, n2 (Qm D T) (uncurry (Dy i)) ≤ C) ∧
        ∀ h, 0 < h → h < T → n2 (Qm D (T - h))
          (uncurry fun t x => y (t + h) x - y t x) ≤ h * C := by
  obtain ⟨Dy₀, g₀, h1, h2, h3⟩ := neumann_data hy₀
  obtain ⟨C, hC, hb⟩ := ssol_bound hN hT h1 h2 h3
  refine ⟨C * (1 + K * √((Qm D T).real univ)), by positivity, fun F y yt Dy hF hFb h => ?_⟩
  have h4 : C * (1 + n2 (Qm D T) (uncurry F)) ≤ C * (1 + K * √((Qm D T).real univ)) :=
    mul_le_mul_of_nonneg_left (by linarith [n2_Q_le hK hFb]) hC
  obtain ⟨b1, -, b3⟩ := hb F y yt Dy hF h
  exact ⟨fun i => (b3 i).trans h4, fun k hk hkT => (prim_diffquot_le h.prim h.mem hk hkT).trans
    (mul_le_mul_of_nonneg_left (b1.trans h4) hk.le)⟩

/-- bounds of the output that do not depend on the density and damage of the input -/
private lemma step_R1 (c : Ctx d) (hc : c.Ok) : ∃ C l : ℝ, 0 ≤ C ∧ 0 < l ∧
    ∀ B, 0 ≤ B → ∃ C', 0 ≤ C' ∧ ∀ a b, Inp c a → Step c a b →
      ∫ t in Ioo 0 c.P.T, Real.exp (-(l * t)) * (n2 (om c.P.dom) (a.σ t) ^ 2 +
        ∑ i, n2 (om c.P.dom) (a.Dσ i t) ^ 2) ≤ C + B →
      ∫ t in Ioo 0 c.P.T, Real.exp (-(l * t)) * (n2 (om c.P.dom) (b.σ t) ^ 2 +
        ∑ i, n2 (om c.P.dom) (b.Dσ i t) ^ 2) ≤ C + B ∧ R1 c C' b := by
  have hP := hc.hyp
  have hT := hP.T_pos
  obtain ⟨K₁, hK₁, h₁⟩ := gφ_mem c hc
  obtain ⟨K₂, hK₂, h₂⟩ := gσ_mem c hc
  obtain ⟨K₃, hK₃, h₃⟩ := gz_mem c hc
  obtain ⟨Cφ, hCφ, hφ⟩ := xi_strong hc.nf hT hP.φ₀_mem hK₁
  obtain ⟨Cz, hCz, hz⟩ := xi_strong hc.nf hT hP.z₀_mem hK₃
  obtain ⟨ys, Dys, hys⟩ := psol_exists hc.nf zero_le_one hT hP.σ₀_memLp hc.Γ₀_mem hc.Γ₁_mem
  set Ws := xi_W c.P.dom c.P.T 8 ys Dys with hWs
  have hWs0 : 0 ≤ Ws := integral_nonneg fun t => by positivity
  set K := 2 * (K₂ * √((om c.P.dom).real univ)) ^ 2 * c.P.T with hKd
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * (K + 2 * Ws), 8, by positivity, by norm_num, fun B hB => ?_⟩
  refine ⟨Cφ + Cz + √(Real.exp (8 * c.P.T) * (2 * (K + 2 * Ws) + B)), by positivity,
    fun a b ha hs hW => ?_⟩
  have r3 := Real.sqrt_nonneg (Real.exp (8 * c.P.T) * (2 * (K + 2 * Ws) + B))
  obtain ⟨m2, b2⟩ := h₂ a ha
  have haD (i) := (sliceDeriv_iff.mp (ha.σ_D i)).2.1
  have hsum : MemLp (uncurry fun t x => gσ c a t x + c.Γ₀ t x) 2
      (Qm c.P.dom c.P.T) := m2.add hc.Γ₀_mem
  have hδ := PSol.sub hc.nf hP.σ₀_memLp hP.σ₀_memLp hsum hc.Γ₀_mem hc.Γ₁_mem hc.Γ₁_mem hs.σ hys
  simp only [sub_self, add_sub_cancel_right] at hδ
  have w1 := psol_weighted hc.nf zero_le_one hT m2 hδ (l := 8) (by norm_num)
  have w2 := xi_src_le hK₂ (l := 8) (by norm_num) hT m2 ha.σ_mem haD b2
  have w3 := xi_W_le (l := 8) (by norm_num) hs.σ.mem hs.σ.memD hys.mem hys.memD
  have hW' : xi_W c.P.dom c.P.T 8 a.σ a.Dσ ≤ 2 * (K + 2 * Ws) + B := hW
  have w4 : xi_W c.P.dom c.P.T 8 (fun t x => b.σ t x - ys t x)
      (fun i t x => b.Dσ i t x - Dys i t x) ≤
      1 / 8 * ∫ t in Ioo 0 c.P.T, Real.exp (-(8 * t)) * n2 (om c.P.dom) (gσ c a t) ^ 2 := w1
  have hWb : xi_W c.P.dom c.P.T 8 b.σ b.Dσ ≤ 2 * (K + 2 * Ws) + B := by linarith
  obtain ⟨m1, b1⟩ := h₁ a ha
  obtain ⟨m3, b3⟩ := h₃ a b ha hs.Du_mem
  obtain ⟨p1, p2⟩ := hφ _ _ _ _ m1 b1 hs.φ
  obtain ⟨q1, q2⟩ := hz _ _ _ _ m3 b3 hs.z
  refine ⟨hWb, ⟨fun i => (p1 i).trans (by linarith), fun i => ?_,
    fun i => (q1 i).trans (by linarith),
    fun h h0 h1 => (p2 h h0 h1).trans (mul_le_mul_of_nonneg_left (by linarith) h0.le),
    fun h h0 h1 => (q2 h h0 h1).trans (mul_le_mul_of_nonneg_left (by linarith) h0.le)⟩⟩
  have g1 := xi_grad_le (l := 8) (by norm_num) hs.σ.mem hs.σ.memD i
  have g2 := g1.trans (mul_le_mul_of_nonneg_left hWb (Real.exp_pos (8 * c.P.T)).le)
  exact (Real.le_sqrt_of_sq_le g2).trans (by linarith)

/-- time integral of the approximable displacement velocity -/
private lemma xi_approx_int {W : Set (E d)} {w : Fin d → ℝ → E d → ℝ}
    {Dw : Fin d → Fin d → ℝ → E d → ℝ}
    (hw : ∀ α, MemLp (uncurry (w α)) 2 (Qm D T))
    (hD : ∀ α i, MemLp (uncurry (Dw α i)) 2 (Qm D T))
    (h : ∀ᵐ t ∂tm T, ∀ α, Approx D W (w α t) fun i => Dw α i t) {t : ℝ} (ht : t ≤ T) (α : Fin d) :
    Approx D W (fun x => ∫ s in Ioc 0 t, w α s x) fun i x => ∫ s in Ioc 0 t, Dw α i s x :=
  Kc_time_integral (F := fun q => q.2.elim (w q.1) (Dw q.1)) (fun q => by
    rcases q with ⟨α, _ | i⟩
    · exact hw α
    · exact hD α i) h ht α

/-- slicewise `L⁴` bound of the displacement gradient of the output -/
private lemma step_U4 (c : Ctx d) (hc : c.Ok) {C : ℝ} (hC : 0 ≤ C) : ∃ C', 0 ≤ C' ∧ ∀ a b, Inp c a →
    Step c a b → G4 c C a → U4 c C' b := by
  have hP := hc.hyp
  have hT := hP.T_pos
  obtain ⟨c₀, Cp, hF⟩ := model_form hP
  have hCp := hF.Cp_nonneg
  obtain ⟨Du₀', D2u₀, hu₀, hD2u₀'⟩ := u0_data hP
  have hD2u₀ (α i) : H1 c.P.dom (c.Du₀ α i) (D2u₀ α i) :=
    (hD2u₀' α i).congr ((hu₀ α).h1.unique (hc.du₀ α).h1 i) fun _ => .rfl
  obtain ⟨K₄, hK₄, hcoef⟩ := coef_slice hP hc.Mb_le hC
  obtain ⟨C₁, hC₁, hfirst⟩ := disp_first hF hT hc.Mb0 hc.Bf0 (nA_nonneg (D := c.P.dom) c.Du₀)
  obtain ⟨C₂, hC₂, hsec⟩ := disp_H2 hP.dim hF (fun α i β j => (hP.A_symm α i β j).2) hT hc.Mb0
    hK₄ hc.Bf0 (nA_nonneg (D := c.P.dom) c.Du₀)
    (nN_nonneg (D := c.P.dom) (fun α x => c.P.u₀ x α) c.Du₀ D2u₀)
  obtain ⟨C₄, hC₄, hL4⟩ := dirichlet_L4 c.P.dom hP.dim
  set N := ∑ α, ∑ i, ∑ j, n2 (om c.P.dom) (D2u₀ α i j) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => n2_nonneg _
  refine ⟨C₄ * (Cp * C₁ + C₁ + (N + d * (d * (C₂ * c.P.T)))) ^ 2, by positivity,
    fun a b ha hs h4 => ?_⟩
  have hD := hs.disp
  obtain ⟨-, hf2⟩ := hfirst _ _ _ _ _ _ hD
  have hφH := slice_H1 ha.φ_D ha.φ_mem
  have hzH := slice_H1 ha.z_D ha.z_mem
  have hex : ∀ t, ∃ Db : Fin d → Fin d → Fin d → Fin d → Fin d → E d → ℝ,
      (∃ Db', Coef c.P.dom c.Mb K₄ (fun α i k l x => c.P.B (a.φ t x) (a.z t x) α i k l) Db') →
        Coef c.P.dom c.Mb K₄ (fun α i k l x => c.P.B (a.φ t x) (a.z t x) α i k l) Db :=
    fun t => by
      by_cases h : ∃ Db', Coef c.P.dom c.Mb K₄
        (fun α i k l x => c.P.B (a.φ t x) (a.z t x) α i k l) Db'
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨fun _ _ _ _ _ _ => 0, fun h' => absurd h' h⟩
  choose Db hDb using hex
  have h2 := hsec _ (fun α i k l j t => Db t α i k l j) _ _ _ D2u₀ _ _ hD (by
    filter_upwards [hφH, hzH, h4] with t h3 h4 h5
    exact hDb t (hcoef _ _ _ _ h3 h4 (fun i => (h5 i).1) fun i => (h5 i).2)) hD2u₀ le_rfl
  have hjw (α i j) := joint_deriv (f := b.Dw α i) (hD.Dw_mem α i) j (memLp_const C₂)
    (h2.mono fun t ht => by
      obtain ⟨D2, h3, h4⟩ := ht α i
      exact ⟨D2 j, h3.memD j, h4 j, h3.weak j⟩)
  choose D2w hD2w hD2wn using hjw
  have hD2wm (α i j) := (sliceDeriv_iff.mp (hD2w α i j)).2.1
  have hint {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm c.P.dom c.P.T))
      (hb : ∀ᵐ t ∂tm c.P.T, n2 (om c.P.dom) (F t) ≤ C₂) {t : ℝ} (ht : t ≤ c.P.T) :
      MemLp (fun x => ∫ r in Ioc 0 t, F r x) 2 (om c.P.dom) ∧
        n2 (om c.P.dom) (fun x => ∫ r in Ioc 0 t, F r x) ≤ C₂ * c.P.T := by
    obtain ⟨e1, e2⟩ := n2_integral_le hF le_rfl ht
    have hi := (n2_slice_memLp hF).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine ⟨e1, e2.trans ((integral_mono_measure (par_ioc_le ht) (.of_forall fun _ => n2_nonneg _)
      hi).trans ((integral_mono_ae hi (integrable_const C₂) hb).trans (le_of_eq ?_)))⟩
    simp [hT.le, mul_comm]
  filter_upwards [hs.Du_eq, ae_restrict_mem measurableSet_Ioo] with t h3 ht α i
  have htT := ht.2.le
  have a1 := (hc.du₀ α).add (xi_approx_int hD.w_mem hD.Dw_mem hD.w_ap htT α)
  have a2 (i) := (hD2u₀ α i).add (H1_time_integral (hD.Dw_mem α i) (hD2w α i) htT)
  obtain ⟨e1, e2⟩ := hL4 _ _ _ a1 a2 i
  have k1 : ∑ i, n2 (om c.P.dom) (fun x => c.Du₀ α i x + ∫ s in Ioc 0 t, b.Dw α i s x) ≤ C₁ :=
    (Finset.single_le_sum (f := fun α => ∑ i, n2 (om c.P.dom)
      (fun x => c.Du₀ α i x + ∫ s in Ioc 0 t, b.Dw α i s x))
      (fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _) (Finset.mem_univ α)).trans (hf2 t htT)
  have k0 := (hF.poinc _ _ a1).trans (mul_le_mul_of_nonneg_left k1 hCp)
  have k2 : ∑ i, ∑ j, n2 (om c.P.dom) (fun x => D2u₀ α i j x + ∫ s in Ioc 0 t, D2w α i j s x) ≤
      N + d * (d * (C₂ * c.P.T)) := by
    have g1 : ∑ i, ∑ j, n2 (om c.P.dom) (D2u₀ α i j) ≤ N :=
      Finset.single_le_sum (f := fun α => ∑ i, ∑ j, n2 (om c.P.dom) (D2u₀ α i j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _)
        (Finset.mem_univ α)
    have g2 : ∑ _i : Fin d, ∑ _j : Fin d, C₂ * c.P.T = d * (d * (C₂ * c.P.T)) := by simp
    rw [← g2]
    refine le_trans ?_ (add_le_add_left g1 _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨e3, e4⟩ := hint (hD2wm α i j) ((hD2wn α i j).mono fun t ht => ht.2) htT
    exact (n2_add_le ((hD2u₀ α i).memD j) e3).trans (add_le_add le_rfl e4)
  have hq : (fun x => (c.Du₀ α i x + ∫ s in Ioc 0 t, b.Dw α i s x) ^ 2) =ᵐ[om c.P.dom]
      fun x => b.Du α i t x ^ 2 := (h3 α i).mono fun x hx => by simp only [hx]
  refine ⟨e1.ae_eq hq, ?_⟩
  rw [← n2_congr hq]
  refine e2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (add_le_add
    (add_le_add k0 k1) k2) 2) hC₄)
  exact add_nonneg (add_nonneg (n2_nonneg _) (Finset.sum_nonneg fun _ _ => n2_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n2_nonneg _)

end StepFirstPart

/-! ### Gradient bounds of a step

The time derivatives of the density and of the damage are bounded in `L^∞(0, T; L²)`, and the
elliptic estimates bound the gradients in `L⁴(Ω)` for almost every time. -/

section StepGradientPart

open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- `u ∈ H¹` with gradient at most `S` -/
private def xig_H (D : C2Domain d) (S : ℝ) (u : E d → ℝ) : Prop :=
  ∃ Du, H1 D u Du ∧ ∀ i, n2 (om D) (Du i) ≤ S

/-- the absolute value of an `H¹` function -/
private lemma xig_abs {S : ℝ} (hS : 0 ≤ S) (k : ℝ) {u : E d → ℝ} (h : xig_H D S u) :
    xig_H D S fun x => |u x - k| := by
  obtain ⟨Du, h, hb⟩ := h
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n) : 0 < e n := by simp only [e]; positivity
  let G (n : ℕ) (p : Fin 1 → ℝ) : ℝ := ‖((p 0 - k : ℝ) : ℂ) + e n * Complex.I‖
  have hG (n) : ContDiff ℝ 1 (G n) := ((Complex.ofRealCLM.contDiff.comp (by fun_prop :
    ContDiff ℝ 1 fun p : Fin 1 → ℝ => p 0 - k)).add contDiff_const).norm ℝ fun p h => by
      simpa [(he n).ne'] using congrArg Complex.im h
  have hf (n) (p) : ‖fderiv ℝ (G n) p‖ ≤ 1 := by
    refine norm_fderiv_le_of_lipschitz ℝ (C := 1) (.of_dist_le_mul fun p q => ?_)
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
      sub_sub_sub_cancel_right, NNReal.coe_one, one_mul]
    exact dist_le_pi_dist p q 0
  have hc (n) := H1.chain (hG n) (hf n) (u := fun _ => u) fun _ => h
  refine H1_of_bdd_lim hS hc (fun n i => ?_)
    (.of_unif (fun n => (hc n).mem) (h.mem.sub (memLp_const k)).abs fun r hr => ?_)
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    exact (n2_mul_le zero_le_one (.of_forall fun x => fderiv_single_le (hf n) _ _)
      (h.memD i)).trans ((one_mul _).trans_le (hb i))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  filter_upwards [eventually_ge_atTop N] with n hn x
  change |‖_‖ - ‖u x - k‖| ≤ r
  rw [← Complex.norm_real (u x - k)]
  refine (abs_norm_sub_norm_le _ _).trans (le_trans ?_ ((Nat.one_div_le_one_div hn).trans hN.le))
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  exact (abs_of_pos (he n)).le

/-- a bounded `C²` Lipschitz function of two `H¹` functions -/
private lemma xig_comp2 {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 2 (uncurry G)) {K : ℝ≥0}
    (hK : LipschitzWith K (uncurry G)) {M S : ℝ} (hM : ∀ a b, 0 ≤ G a b ∧ G a b ≤ M)
    {u v : E d → ℝ} (h : xig_H D S u) (h' : xig_H D S v) :
    ∃ Dg, BH D M (K * 2) S (fun x => G (u x) (v x)) Dg := by
  obtain ⟨Du, h, hu⟩ := h
  obtain ⟨Dv, h', hv⟩ := h'
  obtain ⟨g₁, g₂, m1, m2, b1, b2, h1⟩ := H1.comp2 hG hK h h'
  refine ⟨_, h1, .of_forall fun x => (abs_of_nonneg (hM _ _).1).trans_le (hM _ _).2, fun i => ?_⟩
  have := n2_add_le (memLp_mul_bdd m1 (.of_forall b1) (h.memD i))
    (memLp_mul_bdd m2 (.of_forall b2) (h'.memD i))
  have := n2_mul_le K.2 (.of_forall b1) (h.memD i)
  have := n2_mul_le K.2 (.of_forall b2) (h'.memD i)
  have := mul_le_mul_of_nonneg_left (hu i) K.2
  have := mul_le_mul_of_nonneg_left (hv i) K.2
  simp only [NNReal.val_eq_coe] at *
  linarith

/-- the truncated tumour source as an `H¹` function -/
private lemma xig_source {P : Model d} (hP : P.Hypotheses) (R : ℝ) : ∃ cF, 0 ≤ cF ∧
    ∀ (φ σ z c : E d → ℝ) (S : ℝ), 0 ≤ S → xig_H P.dom S φ → xig_H P.dom S σ →
      xig_H P.dom S z → xig_H P.dom S c → (∀ᵐ x ∂om P.dom, |c x| ≤ |R|) →
      xig_H P.dom (cF * S) fun x => P.source (pr 0 P.N (φ x)) (max (σ x) 0) (z x) (c x) +
        pr 0 P.N (φ x) := by
  obtain ⟨Kp, hKp⟩ := hP.p_lipschitz
  obtain ⟨Kg, hKg⟩ := hP.g_lipschitz
  obtain ⟨Mp, hMp, hp⟩ := hP.p_bounds
  obtain ⟨Mg, hMg, hg⟩ := hP.g_bounds
  have hN := hP.N_pos
  refine ⟨(|1| + |P.N⁻¹| * P.N) * (P.N * (Kp * 2 + 1) + (Mp + |R|) * 1) +
      (Mp + |R|) * P.N * (0 + |P.N⁻¹| * 1) + (Mg * 1 + P.N * (Kg * 2)) + 1,
    by positivity, fun φ σ z c S hS h1 h2 h3 ⟨_, h4, k4⟩ h5 => ?_⟩
  -- half the difference of two functions
  have hd {u v w : E d → ℝ} (hu : xig_H P.dom S u) (hv : xig_H P.dom S v) (r : ℝ)
      (e : ∀ x, 1 / 2 * (u x - v x) + r = w x) : xig_H P.dom S w := by
    obtain ⟨_, a1, a2⟩ := hu
    obtain ⟨_, b1, b2⟩ := hv
    refine ⟨_, (((a1.sub b1).const_mul (1 / 2)).add (BH.const P.dom (S := 0) r).h1).congr
      (.of_forall e) fun i => .rfl, fun i => ?_⟩
    simp only [add_zero, n2_const_mul]
    rw [abs_of_pos one_half_pos]
    linarith [n2_sub_le (a1.memD i) (b1.memD i), a2 i, b2 i]
  obtain ⟨_, a1, a2⟩ := hd (w := fun x => pr 0 P.N (φ x)) (xig_abs hS 0 h1) (xig_abs hS P.N h1)
    (P.N / 2) fun x => by simp only [pr]; grind
  have hf : BH P.dom P.N 1 S _ _ := ⟨a1, .of_forall fun x => by simp only [pr]; grind,
    fun i => (a2 i).trans_eq (one_mul S).symm⟩
  have hs := hd (w := fun x => max (σ x) 0) (xig_abs hS 0 h2) (v := fun x => -σ x) (by
    obtain ⟨_, a, b⟩ := h2
    exact ⟨_, a.neg, fun i => (n2_neg _).trans_le (b i)⟩) 0 fun x => by grind
  have hc : BH P.dom |R| 1 S c _ := ⟨h4, h5, fun i => (k4 i).trans_eq (one_mul S).symm⟩
  obtain ⟨_, hp'⟩ := xig_comp2 hP.p_contDiff hKp hp hs h3
  obtain ⟨_, hg'⟩ := xig_comp2 hP.g_contDiff hKg hg hs h3
  have e1 := ((((hp'.sub hc).mul (by positivity) hN.le hf).mul (by positivity) (by positivity)
    ((BH.const P.dom (S := S) 1).sub (hf.const_mul P.N⁻¹))).sub (hf.mul hN.le hMg.le hg')).add hf
  refine ⟨_, e1.h1.congr (.of_forall fun x => ?_) fun i => .rfl, e1.der⟩
  simp only [Model.source]; ring

/-- `L⁴` bound of the gradient of a strong solution whose source is regular in space or time -/
private lemma xig_main {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hT : 0 < T) {y₀ : E d → ℝ}
    (hy : MemNeumannH2 D.carrier y₀) {K L B' : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hB' : 0 ≤ B')
    (h0 : ∀ᵐ x ∂om D, |y₀ x| ≤ L) : ∃ C, 0 ≤ C ∧ ∀ (F y yt : ℝ → E d → ℝ)
      (Dy : Fin d → ℝ → E d → ℝ), MemLp (uncurry F) 2 (Qm D T) ∧
        (∀ᵐ q ∂Qm D T, |F q.1 q.2| ≤ K) →
      SSol D T y₀ F y yt Dy → ((∀ i, ∃ DF, D.IsSliceDeriv T i (fun t x => F t x - y t x) DF ∧
        n2 (Qm D T) (uncurry DF) ≤ B') ∨ ∀ h, 0 < h → h < T → n2 (Qm D (T - h))
          (uncurry fun t x => F (t + h) x - F t x) ≤ h * B') →
      ∀ᵐ t ∂tm T, ∀ i, MemLp (fun x => Dy i t x ^ 2) 2 (om D) ∧
        n2 (om D) (fun x => Dy i t x ^ 2) ≤ C := by
  obtain ⟨Dg, g, hg, hg', hq⟩ := neumann_data hy
  obtain ⟨C₁, hC₁, hp₁⟩ := par_neumann D hT
  obtain ⟨C₂, hC₂, hp₂⟩ := par_monotone D hT (le_refl (0 : ℝ))
  obtain ⟨_, -, hn⟩ := neumannH2 D
  have g0 := n2_nonneg (μ := om D) g
  set m := √((om D).real univ)
  let A := K * m + (K + L) * m
  have hA : 0 ≤ A := by positivity
  let B := n2 (om D) g + A + B'
  have hB : 0 ≤ B := by positivity
  obtain ⟨C, hC, hsl⟩ := neu_slice D (M := K + L) (G := A + (C₁ + C₂) * B) (by positivity)
    (by positivity)
  refine ⟨C, hC, fun F y yt Dy ⟨hF, hFb⟩ h hr => ?_⟩
  have hs : ∀ᵐ q ∂Qm D T, |y q.1 q.2| ≤ K + L := by
    filter_upwards [ssol_le hN hT hg.mem hF h (k := K + L) (h0.mono fun x hx => by grind)
      (hFb.mono fun q hq hk => by grind), ssol_ge hN hT hg.mem hF h (k := -(K + L))
      (h0.mono fun x hx => by grind) (hFb.mono fun q hq hk => by grind)] with q h3 h4
    exact abs_le.2 ⟨h4, h3⟩
  have s1 := slice_n2_le hK hFb
  have s2 := slice_n2_le (by positivity) hs
  have hd : MemLp (uncurry fun t x => F t x - y t x) 2 (Qm D T) := hF.sub h.mem
  have s3 : ∀ᵐ t ∂tm T, n2 (om D) (fun x => F t x - y t x) ≤ A := by
    filter_upwards [s1, s2, slice_memLp hF, slice_memLp h.mem] with t h1 h2 h3 h4
    exact (n2_sub_le h3 h4).trans (add_le_add h1 h2)
  have ht : MemLp (uncurry yt) 2 (Qm D T) := by rw [← cyl_eq]; exact h.prim.1
  have k1 : 0 ≤ K * m := by positivity
  have k2 : 0 ≤ (K + L) * m := by positivity
  have p : ∀ᵐ t ∂tm T, n2 (om D) (yt t) ≤ (C₁ + C₂) * B := by
    rcases hr with hr | hr
    · choose DF h1 h2 using hr
      refine (hp₁ B y₀ g Dg y yt _ Dy DF hB hg hg' hq (by grind) h.prim h.der h.mem hd h1
        (s3.mono fun t ht => by grind) (fun i => (h2 i).trans (by grind)) h.eq).1.mono
        fun t ht => ht.trans (by gcongr; linarith)
    · refine (hp₂ B (-(K + L)) (K + L) id y₀ g Dg y yt F Dy hB hg hg' hq (by grind) h.prim h.der
        h.mem (fun r _ s _ => by simp only [id]; nlinarith [sq_nonneg (r - s)])
        (hs.mono fun q => abs_le.1) h.mem (s2.mono fun t ht => ht.trans (by grind)) hF
        (s1.mono fun t ht => by grind) (fun k hk hkT => (hr k hk hkT).trans
          (by gcongr; grind)) h.eq).1.mono fun t ht => ht.trans (by gcongr; linarith)
  filter_upwards [slice_H1 h.der h.mem, slice_memLp hd, slice_memLp ht, h.eq, ae_slice hs, s3,
    p] with t h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, h8, -⟩ := hn _ _ _ _ _ h1 (h2.sub h3) (fun _ => H1.zero) h4
  exact (hsl _ _ _ _ h1 h8 (h2.sub h3) h4 h5 ((n2_sub_le h2 h3).trans (add_le_add h6 h7))).2.2

/-- the gradient of the density source -/
private lemma xig_grad (c : Ctx d) (hc : c.Ok) {C : ℝ} (hC : 0 ≤ C) : ∃ B, 0 ≤ B ∧ ∀ a b, Inp c a →
    Step c a b → R1 c C a → R1 c C b → ∀ i, ∃ DF, c.P.dom.IsSliceDeriv c.P.T i
      (fun t x => gφ c a t x - b.φ t x) DF ∧
        n2 (Qm c.P.dom c.P.T) (uncurry DF) ≤ B := by
  have hP := hc.hyp
  obtain ⟨_, -, hF⟩ := gφ_mem c hc
  obtain ⟨cF, hcF, hsrc⟩ := xig_source hP c.R
  obtain ⟨-, c2, Dχ, hDχ, hDn⟩ := χ_facts (dim_pos hP) hc.ctrl
  refine ⟨(cF + 1) * ∑ _ : Fin 5 × Fin d, (C + |c.R|), by positivity, fun a b hi hs ha hb i => ?_⟩
  let y : Fin 5 → ℝ → E d → ℝ := ![a.φ, a.σ, a.z, c.χ.1, b.φ]
  let f : Fin 5 → Fin d → ℝ → E d → ℝ := ![a.Dφ, a.Dσ, a.Dz, Dχ, b.Dφ]
  have hy : ∀ k i, c.P.dom.IsSliceDeriv c.P.T i (y k) (f k i) := fun
    | 0 => hi.φ_D | 1 => hi.σ_D | 2 => hi.z_D | 3 => hDχ | 4 => hs.φ.der
  have hb : ∀ k i, n2 (Qm c.P.dom c.P.T) (uncurry (f k i)) ≤ C + |c.R| := by
    have := abs_nonneg c.R
    exact fun
      | 0, i => (ha.Dφ i).trans (by grind) | 1, i => (ha.Dσ i).trans (by grind)
      | 2, i => (ha.Dz i).trans (by grind) | 3, i => (hDn i).trans (by grind)
      | 4, i => (hb.Dφ i).trans (by grind)
  obtain ⟨hS, hSn⟩ := sum_slice fun q : Fin 5 × Fin d => (sliceDeriv_iff.1 (hy q.1 q.2)).2.1
  obtain ⟨DF, h1, h2⟩ := joint_deriv ((hF a hi).1.sub hs.φ.mem) i (hS.const_mul (cF + 1)) (by
    filter_upwards [ae_all_iff.2 fun k => slice_H1 (hy k) (sliceDeriv_iff.1 (hy k i)).1,
      ae_slice c2] with t h1 h5
    have H (k) : xig_H c.P.dom (∑ q : Fin 5 × Fin d, n2 (om c.P.dom) (f q.1 q.2 t)) (y k t) :=
      ⟨_, h1 k, fun i => Finset.single_le_sum (f := fun q : Fin 5 × Fin d =>
        n2 (om c.P.dom) (f q.1 q.2 t)) (fun _ _ => n2_nonneg _) (Finset.mem_univ (k, i))⟩
    obtain ⟨_, l1, l2⟩ := hsrc _ _ _ _ _ (Finset.sum_nonneg fun _ _ => n2_nonneg _) (H 0) (H 1)
      (H 2) (H 3) h5
    obtain ⟨_, l3, l4⟩ := H 4
    exact ⟨_, (l1.sub l3).memD i, (n2_sub_le (l1.memD i) (l3.memD i)).trans
      (by linarith [l2 i, l4 i]), (l1.sub l3).weak i⟩)
  refine ⟨DF, h1, (n2_le_of_slice (sliceDeriv_iff.1 h1).2.1 (hS.const_mul _)
    (h2.mono fun t ht => ht.2)).trans ?_⟩
  rw [n2_const_mul, abs_of_nonneg (by positivity)]
  gcongr
  exact hSn.trans (Finset.sum_le_sum fun q _ => hb _ _)

/-- time regularity of the damage source -/
private lemma xig_gz_time (c : Ctx d) (hc : c.Ok) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B, 0 ≤ B ∧ ∀ a b, Inp c a →
    Step c a b → R1 c C a → ∀ k, 0 < k → k < c.P.T → n2 (Qm c.P.dom (c.P.T - k))
      (uncurry fun t x => gz c a b (t + k) x - gz c a b t x) ≤ k * B := by
  have hP := hc.hyp
  obtain ⟨L, hL, hlip⟩ := g_lip c hc
  obtain ⟨_, _, hform⟩ := model_form hP
  obtain ⟨Cw, hCw, hw⟩ := disp_first hform hP.T_pos hc.Mb0 hc.Bf0
    (nA_nonneg (D := c.P.dom) c.Du₀)
  obtain ⟨_, j, hj, hj', hi'⟩ := hP.ι_H1
  rw [cyl_eq] at hj' hi'
  have := n2_nonneg (μ := Qm c.P.dom c.P.T) (uncurry j)
  refine ⟨n2 (Qm c.P.dom c.P.T) (uncurry j) +
    L * (C + C + ∑ _ : Fin d, ∑ _ : Fin d, Cw * √c.P.T), by positivity,
    fun a b hi hs ha k hk hkT => ?_⟩
  let Z (A : ℝ) (f : ℝ × E d → ℝ) := MemLp f 2 (Qm c.P.dom (c.P.T - k)) ∧
    n2 (Qm c.P.dom (c.P.T - k)) f ≤ A
  have ab {A f} (h : Z A f) : Z A fun y => |f y| := ⟨h.1.abs, (n2_abs h.1).trans_le h.2⟩
  have ad {A B f g} (h : Z A f) (h' : Z B g) : Z (A + B) fun y => f y + g y :=
    ⟨h.1.add h'.1, (n2_add_le h.1 h'.1).trans (add_le_add h.2 h'.2)⟩
  have su {A} {f : Fin d → _} (h : ∀ i, Z A (f i)) : Z (∑ _ : Fin d, A) fun y => ∑ i, f i y :=
    ⟨memLp_finsetSum _ fun i _ => (h i).1, (n2_sum_le _ fun i _ => (h i).1).trans
      (Finset.sum_le_sum fun i _ => (h i).2)⟩
  have hsh {f : ℝ → E d → ℝ} (hf : MemLp (uncurry f) 2 (Qm c.P.dom c.P.T)) :
      MemLp (uncurry fun t x => f (t + k) x - f t x) 2 (Qm c.P.dom (c.P.T - k)) :=
    (ta_shift hf hk.le (by linarith)).1.sub (hf.mono_measure (ta_Qm_le (by linarith)))
  have hD := hs.disp.Dw_mem
  have a3 (i j) : Z (k * (Cw * √c.P.T)) fun y => b.Du i j (y.1 + k) y.2 - b.Du i j y.1 y.2 := by
    have h1 := (hc.du₀ i).h1.memD j
    refine (diffquot_of_ae h1 (hD i j) (ae_of_slice_eq (hs.Du_mem i j) (prim_of_integral h1
      (hD i j)).2 (hs.Du_eq.mono fun t ht => ht i j)) hk hkT).imp_right fun h => h.trans ?_
    gcongr
    exact n2_le_of_slice_const (hD i j) hCw ((hw _ _ _ _ _ _ hs.disp).1.mono fun t ht =>
      (n2_le_nA (fun i j => b.Dw i j t) i j).trans ht)
  have h4 := ad (ad (ab ⟨hsh hi.φ_mem, ha.φh k hk hkT⟩) (ab ⟨hsh hi.z_mem, ha.zh k hk hkT⟩))
    (su fun i => su fun j => ab (a3 i j))
  have hH := ad (ab (diffquot_of_ae hj hj' hi' hk hkT)) (B := L * _) ⟨h4.1.const_mul L,
    (n2_mul_le hL (.of_forall fun _ => (abs_of_nonneg hL).le) h4.1).trans
      (mul_le_mul_of_nonneg_left h4.2 hL)⟩
  refine (n2_le_of_ae hH.1 ?_).trans (hH.2.trans_eq (by simp; ring))
  filter_upwards [Q_mono (hlip { a with φ := fun t => a.φ (t + k), z := fun t => a.z (t + k) } a
    { b with Du := fun i j t => b.Du i j (t + k) } b) (sub_le_self c.P.T hk.le)] with y hy
  refine le_trans ?_ ((add_le_add le_rfl hy.2.2).trans (le_abs_self _))
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  change c.P.ι (y.1 + k) y.2 - _ - _ + _ - (_ - _ - _ + _) = _ - _ +
    (_ - c.P.Ψ (_, _, strain b.Du (y.1 + k) y.2) - _ + _ - (_ - _ - _ + _))
  ring

private lemma step_G4 (c : Ctx d) (hc : c.Ok) {C : ℝ} (hC : 0 ≤ C) : ∃ C', 0 ≤ C' ∧ ∀ a b, Inp c a →
    Step c a b → R1 c C a → R1 c C b → G4 c C' b := by
  have hP := hc.hyp
  obtain ⟨K, hK, hF⟩ := gφ_mem c hc
  obtain ⟨K', hK', hF'⟩ := gz_mem c hc
  obtain ⟨B, hB, h1⟩ := xig_grad c hc hC
  obtain ⟨B', hB', h2⟩ := xig_gz_time c hc hC
  obtain ⟨C₁, hC₁, h3⟩ := xig_main hc.nf hP.T_pos hP.φ₀_mem hK hP.N_pos.le hB
    (hP.φ₀_bounds.mono fun x hx => by grind)
  obtain ⟨C₂, hC₂, h4⟩ := xig_main hc.nf hP.T_pos hP.z₀_mem hK' zero_le_one hB'
    (hc.z₀_mem.mono fun x hx => by have := hc.r₁_pos; have := hc.r₂_lt; grind)
  refine ⟨C₁ + C₂, by positivity, fun a b hi hs ha hb => ?_⟩
  filter_upwards [h3 _ _ _ _ (hF a hi) hs.φ (.inl (h1 a b hi hs ha hb)),
    h4 _ _ _ _ (hF' a b hi hs.Du_mem) hs.z (.inr (h2 a b hi hs ha))] with t h3 h4 i
  exact ⟨⟨(h3 i).1, (h3 i).2.trans (by linarith)⟩, (h4 i).1, (h4 i).2.trans (by linarith)⟩

end StepGradientPart

/-! ### The contraction estimate

The difference of two outputs is at most half of the difference of the inputs, in `L²(0, T; H¹)`
with an exponential weight in time. -/

section ContractionPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- the sum of the three slice distances -/
private noncomputable def xj_e (c : Ctx d) (a a' : State d) (t : ℝ) : ℝ :=
  e1 c.P.dom a.φ a'.φ a.Dφ a'.Dφ t + e1 c.P.dom a.σ a'.σ a.Dσ a'.Dσ t +
    e1 c.P.dom a.z a'.z a.Dz a'.Dz t

private lemma xj_e1_nonneg (y y' : ℝ → E d → ℝ) (Dy Dy' : Fin d → ℝ → E d → ℝ) (t : ℝ) :
    0 ≤ e1 D y y' Dy Dy' t :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma xj_sub {y y' : ℝ → E d → ℝ} (h : MemLp (uncurry y) 2 (Qm D T))
    (h' : MemLp (uncurry y') 2 (Qm D T)) :
    MemLp (uncurry fun t x => y t x - y' t x) 2 (Qm D T) := h.sub h'

private lemma xj_i {y y' : ℝ → E d → ℝ} {Dy Dy' : Fin d → ℝ → E d → ℝ}
    (h : ∀ i, D.IsSliceDeriv T i y (Dy i)) (h' : ∀ i, D.IsSliceDeriv T i y' (Dy' i))
    (hy : MemLp (uncurry y) 2 (Qm D T)) (hy' : MemLp (uncurry y') 2 (Qm D T)) :
    Integrable (e1 D y y' Dy Dy') (tm T) :=
  (n2_sq_integrable (xj_sub hy hy')).add (integrable_finsetSum _ fun i _ =>
    n2_sq_integrable (xj_sub (sliceDeriv_iff.1 (h i)).2.1 (sliceDeriv_iff.1 (h' i)).2.1))

private lemma xj_e_nonneg (c : Ctx d) (a a' : State d) (t : ℝ) : 0 ≤ xj_e c a a' t :=
  add_nonneg (add_nonneg (xj_e1_nonneg ..) (xj_e1_nonneg ..)) (xj_e1_nonneg ..)

private lemma xj_e_int {c : Ctx d} {a a' : State d} (h : Inp c a) (h' : Inp c a') :
    Integrable (xj_e c a a') (tm c.P.T) :=
  ((xj_i h.φ_D h'.φ_D h.φ_mem h'.φ_mem).add (xj_i h.σ_D h'.σ_D h.σ_mem h'.σ_mem)).add
    (xj_i h.z_D h'.z_D h.z_mem h'.z_mem)

private lemma xj_exp {l : ℝ} (hl : 0 ≤ l) {g : ℝ → ℝ} (hg : Integrable g (tm T)) :
    Integrable (fun t => Real.exp (-(l * t)) * g t) (tm T) := by
  refine hg.bdd_mul (c := 1) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.2 (mul_nonneg hl ht.1.le)

/-- weighted bound of a quantity controlled by `e` and its primitive -/
private lemma xj_w {e g : ℝ → ℝ} (he : Integrable e (tm T)) (h0 : ∀ t, 0 ≤ e t) {l A : ℝ}
    (hl : 0 ≤ l)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hg0 : ∀ t, 0 ≤ g t)
    (hg : ∀ᵐ t ∂tm T, g t ≤ A * (e t + ∫ s in Ioc 0 t, e s)) :
    ∫ t in Ioo 0 T, Real.exp (-(l * t)) * g t ≤
      A * (1 + T) * ∫ t in Ioo 0 T, Real.exp (-(l * t)) * e t := by
  have i := xj_exp hl he
  set W := ∫ t in Ioo 0 T, Real.exp (-(l * t)) * e t with hW
  have h : ∫ t in Ioo 0 T, Real.exp (-(l * t)) * g t ≤
      ∫ t in Ioo 0 T, A * (Real.exp (-(l * t)) * e t + W) := by
    refine integral_mono_of_nonneg (.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hg0 t))
      ((i.add (integrable_const W)).const_mul A) ?_
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    have hs := par_ioc_le ht.2.le
    have h2 : Real.exp (-(l * t)) * ∫ s in Ioc 0 t, e s ≤ W := by
      rw [← integral_const_mul]
      refine (setIntegral_mono_on ((he.mono_measure hs).const_mul _) (i.mono_measure hs)
        measurableSet_Ioc fun s h => ?_).trans (integral_mono_measure hs
          (.of_forall fun s => mul_nonneg (Real.exp_pos _).le (h0 s)) i)
      have := h0 s
      have := h.2
      gcongr
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(l * t))).le
    have h4 := mul_le_mul_of_nonneg_left h2 hA
    linarith
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add i (integrable_const W)]
  simp [hT]
  ring

/-- Cauchy–Schwarz for a primitive -/
private lemma xj_cs {f : ℝ → ℝ} (hf : MemLp f 2 (tm T)) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ T) :
    (∫ s in Ioc 0 t, f s) ^ 2 ≤ T * ∫ s in Ioc 0 t, f s ^ 2 := by
  have hf' : MemLp f 2 (volume.restrict (Ioc 0 t)) := hf.mono_measure (par_ioc_le ht)
  have h1 := abs_integral_mul_le (memLp_const (μ := volume.restrict (Ioc 0 t)) (1 : ℝ)) hf'
  simp only [one_mul] at h1
  have h2 : n2 (volume.restrict (Ioc 0 t)) (fun _ => (1 : ℝ)) ^ 2 = t := by
    rw [n2_sq (memLp_const _)]
    simp [h0]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, h2, n2_sq hf'] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right ht (integral_nonneg fun _ => sq_nonneg _))

/-- a function dominated by a sum -/
private lemma xj_tri {ι : Type*} [Fintype ι] {g : E d → ℝ} {p : ι → E d → ℝ} {L B : ℝ} (hL : 0 ≤ L)
    (hp : ∀ i, MemLp (p i) 2 (om D) ∧ n2 (om D) (p i) ≤ B)
    (h : ∀ᵐ x ∂om D, |g x| ≤ L * ∑ i, |p i x|) : n2 (om D) g ≤ L * (Fintype.card ι * B) := by
  refine (n2_le_of_ae ((memLp_finsetSum _ fun i _ => (hp i).1.abs).const_mul L)
    (h.mono fun x h => h.trans (le_abs_self _))).trans ?_
  rw [n2_const_mul, abs_of_nonneg hL]
  refine mul_le_mul_of_nonneg_left ((n2_sum_le _ fun i _ => (hp i).1.abs).trans
    ((Finset.sum_le_sum fun i _ => (n2_le_of_ae (hp i).1 (.of_forall fun x => by
      simp)).trans (hp i).2).trans (by simp))) hL

private lemma xj_le (c : Ctx d) (a a' : State d) (t : ℝ) :
    e1 c.P.dom a.φ a'.φ a.Dφ a'.Dφ t ≤ xj_e c a a' t ∧
    e1 c.P.dom a.σ a'.σ a.Dσ a'.Dσ t ≤ xj_e c a a' t ∧
      e1 c.P.dom a.z a'.z a.Dz a'.Dz t ≤ xj_e c a a' t := by
  have h := @xj_e1_nonneg d c.P.dom
  have h1 := h a.φ a'.φ a.Dφ a'.Dφ t
  have h2 := h a.σ a'.σ a.Dσ a'.Dσ t
  have h3 := h a.z a'.z a.Dz a'.Dz t
  unfold xj_e
  exact ⟨by linarith, by linarith, by linarith⟩

/-- common Lipschitz constant of the viscoelastic tensor -/
private lemma xj_B_lip {P : Model d} (hP : P.Hypotheses) : ∃ L, 0 ≤ L ∧ ∀ r s r' s' i j k l,
    |P.B r s i j k l - P.B r' s' i j k l| ≤ L * (|r - r'| + |s - s'|) := by
  choose K hK using hP.B_lipschitz
  obtain ⟨L, hL⟩ := (Set.finite_range
    fun q : Fin d × Fin d × Fin d × Fin d => (K q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ)).bddAbove
  refine ⟨max L 0, le_max_right _ _, fun r s r' s' i j k l => ?_⟩
  have h1 := (hK i j k l).dist_le_mul (r, s) (r', s')
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h1
  have h2 : (K i j k l : ℝ) ≤ max L 0 :=
    (hL (mem_range_self (i, j, k, l))).trans (le_max_left _ _)
  refine h1.trans (mul_le_mul h2 ?_ (le_max_of_le_left (abs_nonneg _)) (le_max_right _ _))
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- velocity gradients -/
private lemma xj_dw (c : Ctx d) (hc : c.Ok) {C : ℝ} : ∃ K : ℝ, 0 ≤ K ∧
    ∀ a a' b b', Inp c a → Inp c a' → Step c a b → Step c a' b' → U4 c C b' →
      ∀ᵐ t ∂tm c.P.T, (nA c.P.dom fun α i x => b.Dw α i t x - b'.Dw α i t x) ^ 2 ≤
        K * (xj_e c a a' t + ∫ s in Ioc 0 t, xj_e c a a' s) := by
  obtain ⟨c₀, Cp, hF⟩ := model_form hc.hyp
  have hT := hc.hyp.T_pos
  obtain ⟨Cd, hCd, hdd⟩ := disp_diff hF hT (Bf := c.Bf) (B₀ := nA c.P.dom c.Du₀) hc.Mb0
  obtain ⟨L, hL, hlip⟩ := xj_B_lip hc.hyp
  obtain ⟨A, hA, h4⟩ := h1_L4 c.P.dom hc.hyp.dim
  set C₁ : ℝ := L * (Fintype.card (Bool × Fin d × Fin d) * √(A * C))
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨2 * Cd ^ 2 * C₁ ^ 2 * (1 + c.P.T), by positivity,
    fun a a' b b' ha ha' hb hb' hU => ?_⟩
  have he := xj_e_int ha ha'
  have he0 := xj_e_nonneg c a a'
  set e := xj_e c a a'
  have hm2 (t) : (C₁ * √(e t)) ^ 2 = C₁ ^ 2 * e t := by rw [mul_pow, Real.sq_sqrt (he0 t)]
  have hm : MemLp (fun t => C₁ * √(e t)) 2 (tm c.P.T) := by
    refine (memLp_two_iff_integrable_sq
      (he.aestronglyMeasurable.aemeasurable.sqrt.const_mul C₁).aestronglyMeasurable).2 ?_
    simp only [hm2]
    exact he.const_mul _
  have main := hdd _ _ _ _ _ _ _ _ _ hb.disp hb'.disp (fun t => C₁ * √(e t)) hm
    (fun t => by positivity) ?_
  · filter_upwards [main, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    have h2 := xj_cs hm ht.1.le ht.2.le
    simp only [hm2] at h2
    rw [integral_const_mul (C₁ ^ 2)] at h2
    have hE : 0 ≤ ∫ s in Ioc 0 t, e s := integral_nonneg he0
    refine (pow_le_pow_left₀ (nA_nonneg _) h1 2).trans ?_
    have h3 : (C₁ * √(e t) + ∫ s in Ioc 0 t, C₁ * √(e s)) ^ 2 ≤
        2 * (C₁ ^ 2 * e t + c.P.T * (C₁ ^ 2 * ∫ s in Ioc 0 t, e s)) := by
      have := add_sq_le (a := C₁ * √(e t)) (b := ∫ s in Ioc 0 t, C₁ * √(e s))
      rw [hm2] at this
      linarith
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg Cd)).trans ?_
    have h4 : 0 ≤ 2 * Cd ^ 2 * C₁ ^ 2 * (c.P.T * e t + ∫ s in Ioc 0 t, e s) := by
      have := mul_nonneg hT.le (he0 t)
      positivity
    linarith
  · filter_upwards [slice_H1 ha.φ_D ha.φ_mem, slice_H1 ha'.φ_D ha'.φ_mem, slice_H1 ha.z_D ha.z_mem,
      slice_H1 ha'.z_D ha'.z_mem, hU, hb'.Du_eq,
      ae_all_iff.2 fun k => ae_all_iff.2 fun l => slice_memLp (hb'.Du_mem k l),
      ae_all_iff.2 fun α => ae_all_iff.2 fun i => ae_all_iff.2 fun k =>
        ae_all_iff.2 fun l => slice_aesm (hb.disp.b_meas α i k l),
      ae_all_iff.2 fun α => ae_all_iff.2 fun i => ae_all_iff.2 fun k =>
        ae_all_iff.2 fun l => slice_aesm (hb'.disp.b_meas α i k l)]
      with t p1 p2 q1 q2 u4 ueq um bm bm' α i
    have key {v : E d → ℝ} {Dv : Fin d → E d → ℝ} (hv : H1 c.P.dom v Dv)
        (hle : n2 (om c.P.dom) v ^ 2 + ∑ i, n2 (om c.P.dom) (Dv i) ^ 2 ≤ e t) (k l) :
        MemLp (fun x => v x * b'.Du k l t x) 2 (om c.P.dom) ∧
          n2 (om c.P.dom) (fun x => v x * b'.Du k l t x) ≤ √(A * C) * √(e t) := by
      obtain ⟨h1, h2⟩ := h4 _ _ hv
      have h := mul_L4 hv.mem (um k l) h1 (u4 k l).1
      rw [← Real.sqrt_mul' _ (he0 t)]
      exact ⟨h.1, Real.le_sqrt_of_sq_le (h.2.trans ((mul_le_mul (h2.trans
        (mul_le_mul_of_nonneg_left hle hA)) (u4 k l).2 (n2_nonneg _)
          (mul_nonneg hA (he0 t))).trans (by linarith)))⟩
    have hx : ∀ᵐ x ∂om c.P.dom, ∀ k l, b'.Du k l t x = _ :=
      ae_all_iff.2 fun k => ae_all_iff.2 (ueq k)
    refine ⟨?_, ?_⟩
    · exact ((stress_bound (add_nonneg hc.Mb0 hc.Mb0)
        (fun α i k l => (bm α i k l).sub (bm' α i k l)) (fun α i k l => .of_forall fun x =>
          (abs_sub _ _).trans (add_le_add (hc.Mb_le _ _ _ _ _ _) (hc.Mb_le _ _ _ _ _ _)))
        fun k l => (um k l).ae_eq (ueq k l)).1 α i).neg.ae_eq
          (.of_forall fun x => neg_neg _)
    · refine (xj_tri hL (B := √(A * C) * √(e t))
        (p := fun (q : Bool × Fin d × Fin d) x => (bif q.1 then a.φ t x - a'.φ t x else
          a.z t x - a'.z t x) * b'.Du q.2.1 q.2.2 t x) ?_ ?_).trans
          (le_of_eq (by simp only [C₁]; ring))
      · rintro ⟨_ | _, k, l⟩
        exacts [key (q1.sub q2) (xj_le c a a' t).2.2 k l, key (p1.sub p2) (xj_le c a a' t).1 k l]
      · filter_upwards [hx] with x hx
        simp only [← hx, Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
          ← Finset.sum_add_distrib, Finset.mul_sum, abs_mul, ← add_mul, ← mul_assoc]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hlip _ _ _ _ _ _ _ _) (abs_nonneg _)

/-- sources -/
private lemma xj_src (c : Ctx d) (hc : c.Ok) {C : ℝ} : ∃ C₅ : ℝ, 0 ≤ C₅ ∧
    ∀ a a' b b', Inp c a → Inp c a' → Step c a b → Step c a' b' → U4 c C b' →
      ∀ᵐ t ∂tm c.P.T,
        n2 (om c.P.dom) (fun x => gφ c a t x - gφ c a' t x) ^ 2 ≤
          C₅ * (xj_e c a a' t + ∫ s in Ioc 0 t, xj_e c a a' s) ∧
        n2 (om c.P.dom) (fun x => gσ c a t x - gσ c a' t x) ^ 2 ≤
          C₅ * (xj_e c a a' t + ∫ s in Ioc 0 t, xj_e c a a' s) ∧
        n2 (om c.P.dom) (fun x => gz c a b t x - gz c a' b' t x) ^ 2 ≤
          C₅ * (xj_e c a a' t + ∫ s in Ioc 0 t, xj_e c a a' s) := by
  obtain ⟨C₃, hC₃, h3⟩ := xj_dw c hc (C := C)
  obtain ⟨L, hL, hlip⟩ := g_lip c hc
  have hT := hc.hyp.T_pos
  set C₄ := c.P.T * (C₃ * (1 + c.P.T))
  set m : ℝ := ((Fintype.card (Fin 3 ⊕ Fin d × Fin d) : ℕ) : ℝ)
  refine ⟨(L * m) ^ 2 * (1 + C₄), by positivity, fun a a' b b' ha ha' hb hb' hU => ?_⟩
  have he := xj_e_int ha ha'
  have he0 := xj_e_nonneg c a a'
  have h3 := h3 a a' b b' ha ha' hb hb' hU
  have hl := xj_le c a a'
  set e := xj_e c a a'
  have hP (α i) := xj_sub (hb.disp.Dw_mem α i) (hb'.disp.Dw_mem α i)
  have hg := nA_slice_memLp hP
  have hs : ∀ᵐ x ∂om c.P.dom, ∀ α i, Integrable (fun s => b.Dw α i s x) (tm c.P.T) ∧
      Integrable (fun s => b'.Dw α i s x) (tm c.P.T) := by
    refine ae_all_iff.2 fun α => ae_all_iff.2 fun i => ?_
    filter_upwards [((hb.disp.Dw_mem α i).integrable one_le_two).prod_left_ae,
      ((hb'.disp.Dw_mem α i).integrable one_le_two).prod_left_ae] with x h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hb.Du_eq, hb'.Du_eq, ae_restrict_mem measurableSet_Ioo,
    ae_slice (hlip a a' b b'), slice_memLp (xj_sub ha.φ_mem ha'.φ_mem),
    slice_memLp (xj_sub ha.σ_mem ha'.σ_mem), slice_memLp (xj_sub ha.z_mem ha'.z_mem),
    ae_all_iff.2 fun α => ae_all_iff.2 fun i => slice_memLp (xj_sub (hb.Du_mem α i)
      (hb'.Du_mem α i))] with t h1 h2 ht hL' pφ pσ pz pu
  have h0 : 0 ≤ ∫ s in Ioc 0 t, e s := integral_nonneg he0
  have h4 (α i) : n2 (om c.P.dom) (fun x => b.Du α i t x - b'.Du α i t x) ^ 2 ≤
      C₄ * ∫ s in Ioc 0 t, e s := by
    have e1 : (fun x => b.Du α i t x - b'.Du α i t x) =ᵐ[om c.P.dom]
        fun x => ∫ s in Ioc 0 t, (b.Dw α i s x - b'.Dw α i s x) := by
      filter_upwards [h1 α i, h2 α i, hs] with x k1 k2 k3
      rw [k1, k2, integral_sub ((k3 α i).1.mono_measure (par_ioc_le ht.2.le))
        ((k3 α i).2.mono_measure (par_ioc_le ht.2.le))]
      ring
    rw [n2_congr e1]
    have k1 := (n2_le_nA (D := c.P.dom) (fun α i x => ∫ s in Ioc 0 t,
      (b.Dw α i s x - b'.Dw α i s x)) α i).trans (nA_time_le hP ht.2.le)
    refine (pow_le_pow_left₀ (n2_nonneg _) k1 2).trans ((xj_cs hg ht.1.le ht.2.le).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    have i := he.mono_measure (par_ioc_le ht.2.le)
    refine (integral_mono_of_nonneg (g := fun s => C₃ * (e s + ∫ s in Ioc 0 t, e s))
      (.of_forall fun s => sq_nonneg _) ((i.add (integrable_const _)).const_mul C₃) ?_).trans ?_
    · filter_upwards [ae_Ioc h3 ht.2.le, ae_restrict_mem measurableSet_Ioc] with s h hs
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (setIntegral_mono_set i
        (.of_forall he0) (.of_forall (Ioc_subset_Ioc_right hs.2))) _) hC₃)
    · rw [integral_const_mul, integral_add i (integrable_const _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₃
      simp [ht.1.le]
      nlinarith [ht.2]
  have hC₄ : 0 ≤ C₄ := by positivity
  have hs {r : E d → ℝ} (h : n2 (om c.P.dom) r ^ 2 ≤ e t + C₄ * ∫ s in Ioc 0 t, e s) :
      n2 (om c.P.dom) r ≤ √((1 + C₄) * (e t + ∫ s in Ioc 0 t, e s)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hC₄ (he0 t)])
  have h5 {y y' : ℝ → E d → ℝ} {Dy Dy' : Fin d → ℝ → E d → ℝ}
      (h : e1 c.P.dom y y' Dy Dy' t ≤ e t) := hs (((le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h).trans
          (le_add_of_nonneg_right (mul_nonneg hC₄ h0)))
  have key {g : E d → ℝ} (h : ∀ᵐ x ∂om c.P.dom, |g x| ≤ L * (|a.φ t x - a'.φ t x| +
      |a.σ t x - a'.σ t x| + |a.z t x - a'.z t x| + ∑ α, ∑ i, |b.Du α i t x - b'.Du α i t x|)) :
      n2 (om c.P.dom) g ^ 2 ≤ (L * m) ^ 2 * (1 + C₄) * (e t + ∫ s in Ioc 0 t, e s) := by
    refine (pow_le_pow_left₀ (n2_nonneg _) (xj_tri hL
      (B := √((1 + C₄) * (e t + ∫ s in Ioc 0 t, e s))) (p := Sum.elim ![fun x => a.φ t x - a'.φ t x,
        fun x => a.σ t x - a'.σ t x, fun x => a.z t x - a'.z t x]
      fun (q : Fin d × Fin d) x => b.Du q.1 q.2 t x - b'.Du q.1 q.2 t x) ?_
        (h.mono fun x h => ?_)) 2).trans (le_of_eq ?_)
    · rintro (i | q)
      · fin_cases i
        exacts [⟨pφ, h5 (hl t).1⟩, ⟨pσ, h5 (hl t).2.1⟩, ⟨pz, h5 (hl t).2.2⟩]
      · exact ⟨pu _ _, hs ((h4 _ _).trans (le_add_of_nonneg_left (he0 t)))⟩
    · simpa [Fin.sum_univ_three, Fintype.sum_prod_type] using h
    · rw [← mul_assoc, mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (add_nonneg (he0 t) h0)),
        mul_assoc (_ ^ 2)]
  have hn (x) : 0 ≤ ∑ α, ∑ i, |b.Du α i t x - b'.Du α i t x| := by positivity
  exact ⟨key (hL'.mono fun x h => h.1.trans (mul_le_mul_of_nonneg_left (by linarith [hn x]) hL)),
    key (hL'.mono fun x h => h.2.1.trans (mul_le_mul_of_nonneg_left (by linarith [hn x]) hL)),
    key (hL'.mono fun x h => h.2.2.trans (mul_le_mul_of_nonneg_left
      (by linarith [abs_nonneg (a.σ t x - a'.σ t x)]) hL))⟩

/-- weighted bound of the difference of two solutions with equal data -/
private lemma xj_out {κ cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) (hκ : 0 ≤ κ) (hT : 0 < T)
    {y₀ : E d → ℝ} (hy₀ : MemLp y₀ 2 (om D)) {F F' y y' : ℝ → E d → ℝ}
    {F₁ Dy Dy' : Fin d → ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T))
    (hF' : MemLp (uncurry F') 2 (Qm D T))
    (hF₁ : ∀ i, MemLp (uncurry (F₁ i)) 2 (Qm D T))
    (h : PSol D T κ N y₀ F F₁ y Dy) (h' : PSol D T κ N y₀ F' F₁ y' Dy') {l : ℝ} (hl : 0 < l) :
    ∫ t in Ioo 0 T, Real.exp (-(l * t)) * e1 D y y' Dy Dy' t ≤
      1 / l * ∫ t in Ioo 0 T, Real.exp (-(l * t)) * n2 (om D) (fun x => F t x - F' t x) ^ 2 := by
  have h1 := h.sub hN hy₀ hy₀ hF hF' hF₁ hF₁ h'
  simp only [sub_self] at h1
  exact psol_weighted hN hκ hT (F₀ := fun t x => F t x - F' t x) (hF.sub hF') h1 hl

/-- the step map is a contraction for a large weight -/
private lemma step_contract (c : Ctx d) (hc : c.Ok) {C : ℝ} (hC : 0 ≤ C) : ∃ l K :
    ℝ, 0 < l ∧ 0 ≤ K ∧
    ∀ a a' b b', Inp c a → Inp c a' → Step c a b → Step c a' b' → U4 c C b' →
      dst c l b b' ≤ 1 / 4 * dst c l a a' ∧
      ∀ α i, n2 (Qm c.P.dom c.P.T) (uncurry fun t x => b.Dw α i t x - b'.Dw α i t x) ^ 2 ≤
        K * dst c l a a' := by
  have _ := hC
  obtain ⟨C₃, hC₃, h3⟩ := xj_dw c hc (C := C)
  obtain ⟨C₅, hC₅, h5⟩ := xj_src c hc (C := C)
  obtain ⟨_, _, hgφ⟩ := gφ_mem c hc
  obtain ⟨_, _, hgσ⟩ := gσ_mem c hc
  obtain ⟨_, _, hgz⟩ := gz_mem c hc
  have hT := hc.hyp.T_pos
  set l : ℝ := 1 + 12 * (C₅ * (1 + c.P.T))
  have hl0 : 0 < l := by positivity
  refine ⟨l, Real.exp (l * c.P.T) * (C₃ * (1 + c.P.T)), hl0, by positivity,
    fun a a' b b' ha ha' hb hb' hU => ?_⟩
  have he := xj_e_int ha ha'
  have he0 := xj_e_nonneg c a a'
  have h3 := h3 a a' b b' ha ha' hb hb' hU
  have h5 := h5 a a' b b' ha ha' hb hb' hU
  have hd0 : 0 ≤ dst c l a a' :=
    integral_nonneg fun t => mul_nonneg (Real.exp_pos _).le (he0 t)
  constructor
  · have w {g : ℝ → E d → ℝ} (hg : ∀ᵐ t ∂tm c.P.T, n2 (om c.P.dom) (g t) ^ 2 ≤
        C₅ * (xj_e c a a' t + ∫ s in Ioc 0 t, xj_e c a a' s)) :
        1 / l * ∫ t in Ioo 0 c.P.T, Real.exp (-(l * t)) * n2 (om c.P.dom) (g t) ^ 2 ≤
          1 / 12 * dst c l a a' := by
      have h1 := xj_w he he0 hl0.le hC₅ hT.le (fun t => sq_nonneg _) hg
      have h2 : 1 / l * (C₅ * (1 + c.P.T)) ≤ 1 / 12 := by
        rw [one_div, inv_mul_le_iff₀ hl0]
        linarith
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 hd0
    have z0 (i : Fin d) : MemLp (uncurry fun (_ : ℝ) (_ : E d) => (0 : ℝ)) 2
      (Qm c.P.dom c.P.T) := memLp_snd MemLp.zero
    have Fφ := (hgφ a ha).1
    have Fφ' := (hgφ a' ha').1
    have Fz := (hgz a b ha hb.Du_mem).1
    have Fz' := (hgz a' b' ha' hb'.Du_mem).1
    have Fσ {a} (ha : Inp c a) : MemLp (uncurry fun t x => gσ c a t x + c.Γ₀ t x) 2
      (Qm c.P.dom c.P.T) := (hgσ a ha).1.add hc.Γ₀_mem
    have yφ : MemLp c.P.φ₀ 2 (om c.P.dom) := hc.hyp.φ₀_mem.1
    have yz : MemLp c.P.z₀ 2 (om c.P.dom) := hc.hyp.z₀_mem.1
    have o1 := (xj_out hc.nf le_rfl hT yφ Fφ Fφ' z0 (hb.φ.psol hc.nf yφ Fφ)
      (hb'.φ.psol hc.nf yφ Fφ') hl0).trans (w (h5.mono fun t h => h.1))
    have o2 := (xj_out hc.nf zero_le_one hT hc.hyp.σ₀_memLp (Fσ ha) (Fσ ha') hc.Γ₁_mem hb.σ hb'.σ
      hl0).trans (w (h5.mono fun t h => by
        simp only [add_sub_add_right_eq_sub]
        exact h.2.1))
    have o3 := (xj_out hc.nf le_rfl hT yz Fz Fz' z0 (hb.z.psol hc.nf yz Fz)
      (hb'.z.psol hc.nf yz Fz') hl0).trans (w (h5.mono fun t h => h.2.2))
    have ib := hb.inp hc
    have ib' := hb'.inp hc
    have i1 := xj_exp hl0.le (xj_i ib.φ_D ib'.φ_D ib.φ_mem ib'.φ_mem)
    have i2 := xj_exp hl0.le (xj_i ib.σ_D ib'.σ_D ib.σ_mem ib'.σ_mem)
    have i3 := xj_exp hl0.le (xj_i ib.z_D ib'.z_D ib.z_mem ib'.z_mem)
    refine (le_of_eq ?_).trans ((add_le_add (add_le_add o1 o2) o3).trans (by linarith))
    simp only [dst, mul_add]
    exact (integral_add (i1.add i2) i3).trans (congrArg (· + _) (integral_add i1 i2))
  · intro α i
    have hP := xj_sub (hb.disp.Dw_mem α i) (hb'.disp.Dw_mem α i)
    have h1 := xj_w he he0 hl0.le hC₃ hT.le (fun t => sq_nonneg _) (h3.mono fun t ht =>
      (pow_le_pow_left₀ (n2_nonneg _) (n2_le_nA (D := c.P.dom)
        (fun α i x => b.Dw α i t x - b'.Dw α i t x) α i) 2).trans ht)
    rw [n2_sq_int hP, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (l * c.P.T)).le)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun t => sq_nonneg _)
      ((xj_exp hl0.le (n2_sq_integrable hP)).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
    nlinarith [mul_le_mul_of_nonneg_left ht.2.le hl0.le]

end ContractionPart

/-! ### The fixed point

The iterates of the step converge, and the limit is a fixed point. -/

section FixedPointPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- a sequence in `L²` with geometric increments converges -/
private lemma xk_limit {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) {C : ℝ}
    (h : ∀ n, n2 μ (fun x => f n x - f (n + 1) x) ≤ C * (1 / 2) ^ n) : ∃ g, L2Lim μ f g := by
  have hc : CauchySeq fun n => (hf n).toLp (f n) := by
    refine cauchySeq_of_le_geometric (1 / 2) C (by norm_num) fun n => ?_
    rw [dist_eq_norm, ← MemLp.toLp_sub, ← n2_eq_norm]
    exact h n
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, hf, Lp.memLp g, ?_⟩
  have h1 : Tendsto (fun n => ‖(hf n).toLp (f n) - g‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hg
  refine h1.congr fun n => ?_
  have h2 : (hf n).toLp (f n) - g = ((hf n).sub (Lp.memLp g)).toLp (f n - ⇑g) := by
    rw [MemLp.toLp_sub (hf n) (Lp.memLp g), Lp.toLp_coeFn]
  rw [h2, ← n2_eq_norm]
  rfl

/-- the slices of an `L²(Q)`-convergent family converge along a subsequence -/
private lemma xk_sub {ι : Type*} [Finite ι] {f : ι → ℕ → ℝ → E d → ℝ} {g : ι → ℝ → E d → ℝ}
    (h : ∀ j, L2Lim (Qm D T) (fun n => uncurry (f j n)) (uncurry (g j))) :
    ∃ φ : ℕ → ℕ, ∀ᵐ t ∂tm T, ∀ j, L2Lim (om D) (fun k => f j (φ k) t) (g j t) := by
  have h0 (j n) : MemLp (uncurry fun t x => f j n t x - g j t x) 2 (Qm D T) :=
    ((h j).mem n).sub (h j).mem_lim
  have h1 (j) : L2Lim (tm T) (fun n t => n2 (om D) (fun x => f j n t x - g j t x))
      (fun _ => 0) := by
    refine ⟨fun n => n2_slice_memLp (h0 j n), MemLp.zero, (h j).lim.congr fun n => ?_⟩
    simp only [sub_zero]
    exact (n2_slice (h0 j n)).symm
  obtain ⟨φ, -, h2⟩ := L2Lim.exists_ae_fin h1
  refine ⟨φ, ?_⟩
  have h3 : ∀ᵐ t ∂tm T, ∀ j, MemLp (g j t) 2 (om D) :=
    ae_all_iff.mpr fun j => slice_memLp (h j).mem_lim
  have h4 : ∀ᵐ t ∂tm T, ∀ j n, MemLp (f j n t) 2 (om D) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun n => slice_memLp ((h j).mem n)
  filter_upwards [h2, h3, h4] with t a1 a2 a3 j
  exact ⟨fun k => a3 j _, a2 j, a1 j⟩

/-- slice derivatives pass to the limit -/
private lemma xk_sliceDeriv {i : Fin d} {f f' : ℕ → ℝ → E d → ℝ} {g g' : ℝ → E d → ℝ}
    (h : L2Lim (Qm D T) (fun n => uncurry (f n)) (uncurry g))
    (h' : L2Lim (Qm D T) (fun n => uncurry (f' n)) (uncurry g'))
    (hd : ∀ n, D.IsSliceDeriv T i (f n) (f' n)) : D.IsSliceDeriv T i g g' := by
  refine sliceDeriv_iff.mpr ⟨h.mem_lim, h'.mem_lim, ?_⟩
  obtain ⟨φ, hφ⟩ := xk_sub (D := D) (T := T) (f := fun j : Bool => cond j f f')
    (g := fun j : Bool => cond j g g') fun j => by cases j <;> assumption
  have h1 : ∀ᵐ t ∂tm T, ∀ n, IsWeakPartialDerivOn D.carrier i (f n t) (f' n t) :=
    ae_all_iff.mpr fun n => (sliceDeriv_iff.mp (hd n)).2.2
  filter_upwards [hφ, h1] with t a1 a2 ψ hψ
  have hψ' := C1c.of_test hψ
  have b0 : L2Lim (om D) (fun k => f (φ k) t) (g t) := a1 true
  have b1 : L2Lim (om D) (fun k => f' (φ k) t) (g' t) := a1 false
  refine tendsto_nhds_unique (b0.integral_mul (L2Lim.const (hψ'.memLp_pd i _))) ?_
  refine (b1.integral_mul (L2Lim.const (hψ'.memLp _))).neg.congr fun k => ?_
  exact (a2 (φ k) ψ hψ).symm

/-- the components of a state that enter the distance -/
private def xk_c (a : State d) : Fin 3 × Option (Fin d) → ℝ → E d → ℝ
  | (0, none) => a.φ
  | (0, some i) => a.Dφ i
  | (1, none) => a.σ
  | (1, some i) => a.Dσ i
  | (2, none) => a.z
  | (2, some i) => a.Dz i

/-- the state with given components -/
private def xk_st (G : Fin 3 × Option (Fin d) → ℝ → E d → ℝ) : State d where
  φ := G (0, none)
  φt := fun _ _ => 0
  Dφ := fun i => G (0, some i)
  D2φ := fun _ _ _ _ => 0
  σ := G (1, none)
  Dσ := fun i => G (1, some i)
  σb := fun _ _ => 0
  u := fun _ _ _ => 0
  w := fun _ _ _ => 0
  Du := fun _ _ _ _ => 0
  Dw := fun _ _ _ _ => 0
  z := G (2, none)
  zt := fun _ _ => 0
  Dz := fun i => G (2, some i)
  D2z := fun _ _ _ _ => 0

private lemma xk_c_st (G : Fin 3 × Option (Fin d) → ℝ → E d → ℝ) (p) : xk_c (xk_st G) p = G p := by
  obtain ⟨j, o⟩ := p
  fin_cases j <;> cases o <;> rfl

private lemma xk_mem {c : Ctx d} {a : State d} (h : Inp c a) (p) :
    MemLp (uncurry (xk_c a p)) 2 (Qm c.P.dom c.P.T) := by
  obtain ⟨j, o⟩ := p
  fin_cases j <;> cases o
  exacts [h.φ_mem, (sliceDeriv_iff.mp (h.φ_D _)).2.1, h.σ_mem, (sliceDeriv_iff.mp (h.σ_D _)).2.1,
    h.z_mem, (sliceDeriv_iff.mp (h.z_D _)).2.1]

/-- admissible states from limits -/
private lemma xk_inp {c : Ctx d} {r : ℕ → State d} (hr : ∀ n, Inp c (r n))
    {G : Fin 3 × Option (Fin d) → ℝ → E d → ℝ}
    (h : ∀ p, L2Lim (Qm c.P.dom c.P.T) (fun n => uncurry (xk_c (r n) p))
      (uncurry (G p))) : Inp c (xk_st G) where
  φ_mem := (h (0, none)).mem_lim
  σ_mem := (h (1, none)).mem_lim
  z_mem := (h (2, none)).mem_lim
  φ_D i := xk_sliceDeriv (h (0, none)) (h (0, some i)) fun n => (hr n).φ_D i
  σ_D i := xk_sliceDeriv (h (1, none)) (h (1, some i)) fun n => (hr n).σ_D i
  z_D i := xk_sliceDeriv (h (2, none)) (h (2, some i)) fun n => (hr n).z_D i

/-- the integrand of the distance -/
private lemma xk_e1 (D : C2Domain d) (a a' : State d) (t : ℝ) :
    e1 D a.φ a'.φ a.Dφ a'.Dφ t + e1 D a.σ a'.σ a.Dσ a'.Dσ t + e1 D a.z a'.z a.Dz a'.Dz t =
      ∑ p, n2 (om D) (fun x => xk_c a p t x - xk_c a' p t x) ^ 2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_option]
  rfl

section dist
variable {c : Ctx d} {l : ℝ} {a a' : State d}

private lemma xk_sub_mem (h : Inp c a) (h' : Inp c a') (p) :
    MemLp (uncurry fun t x => xk_c a p t x - xk_c a' p t x) 2 (Qm c.P.dom c.P.T) :=
  (xk_mem h p).sub (xk_mem h' p)

private lemma xk_int (h : Inp c a) (h' : Inp c a') : Integrable (fun t =>
    ∑ p, n2 (om c.P.dom) (fun x => xk_c a p t x - xk_c a' p t x) ^ 2) (tm c.P.T) :=
  integrable_finsetSum _ fun p _ => n2_sq_integrable (xk_sub_mem h h' p)

private lemma xk_int' (hl : 0 < l) (h : Inp c a) (h' : Inp c a') : Integrable (fun t =>
    Real.exp (-(l * t)) * ∑ p, n2 (om c.P.dom) (fun x => xk_c a p t x - xk_c a' p t x) ^ 2)
    (tm c.P.T) := by
  refine (xk_int h h').bdd_mul (c := 1) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [ht.1]

/-- the distance is controlled by the norms of the components -/
private lemma xk_dst_le (hl : 0 < l) (h : Inp c a) (h' : Inp c a') : dst c l a a' ≤
    ∑ p, n2 (Qm c.P.dom c.P.T) (fun y => xk_c a p y.1 y.2 - xk_c a' p y.1 y.2) ^ 2 := by
  have h1 (p) : n2 (Qm c.P.dom c.P.T) (fun y => xk_c a p y.1 y.2 - xk_c a' p y.1 y.2) ^ 2 =
      ∫ t in Ioo 0 c.P.T, n2 (om c.P.dom) (fun x => xk_c a p t x - xk_c a' p t x) ^ 2 :=
    n2_sq_int (F := fun t x => xk_c a p t x - xk_c a' p t x) (xk_sub_mem h h' p)
  simp only [h1]
  rw [← integral_finsetSum _ fun p _ => n2_sq_integrable (xk_sub_mem h h' p), dst]
  simp only [xk_e1]
  refine setIntegral_mono_on (xk_int' hl h h') (xk_int h h') measurableSet_Ioo fun t ht => ?_
  refine mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  rw [Real.exp_le_one_iff]
  nlinarith [ht.1]

/-- the distance controls the norms of the components -/
private lemma xk_le_dst (hl : 0 < l) (h : Inp c a) (h' : Inp c a') (p) :
    n2 (Qm c.P.dom c.P.T) (fun y => xk_c a p y.1 y.2 - xk_c a' p y.1 y.2) ^ 2 ≤
      Real.exp (l * c.P.T) * dst c l a a' := by
  have h1 : n2 (Qm c.P.dom c.P.T) (fun y => xk_c a p y.1 y.2 - xk_c a' p y.1 y.2) ^ 2 =
      ∫ t in Ioo 0 c.P.T, n2 (om c.P.dom) (fun x => xk_c a p t x - xk_c a' p t x) ^ 2 :=
    n2_sq_int (F := fun t x => xk_c a p t x - xk_c a' p t x) (xk_sub_mem h h' p)
  rw [h1, dst, ← integral_const_mul]
  simp only [xk_e1]
  refine setIntegral_mono_on (n2_sq_integrable (xk_sub_mem h h' p))
    ((xk_int' hl h h').const_mul _) measurableSet_Ioo fun t ht => ?_
  rw [← mul_assoc, ← Real.exp_add]
  have h2 : n2 (om c.P.dom) (fun x => xk_c a p t x - xk_c a' p t x) ^ 2 ≤
      ∑ p, n2 (om c.P.dom) (fun x => xk_c a p t x - xk_c a' p t x) ^ 2 :=
    Finset.single_le_sum (f := fun p =>
      n2 (om c.P.dom) (fun x => xk_c a p t x - xk_c a' p t x) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ p)
  refine h2.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
  rw [Real.one_le_exp_iff]
  nlinarith [ht.2]

private lemma xk_dst_nonneg : 0 ≤ dst c l a a' := by
  refine integral_nonneg fun t => ?_
  simp only [xk_e1]
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end dist

private lemma xk_ssol_congr {y₀ : E d → ℝ} {F F' y yt : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (h : SSol D T y₀ F y yt Dy) (hF : ∀ᵐ q ∂Qm D T, F q.1 q.2 = F' q.1 q.2) :
    SSol D T y₀ F' y yt Dy := by
  refine ⟨h.prim, h.mem, h.der, ?_⟩
  filter_upwards [h.eq, ae_slice hF] with t h1 h2 η hη
  rw [h1 η hη]
  congr 1
  refine integral_congr_ae (h2.mono fun x hx => ?_)
  simp only at hx ⊢
  rw [hx]

/-- almost all times in `(0,T)` are almost all times in `(0,t]` -/
private lemma xk_ae_Ioc {p : ℝ → Prop} (h : ∀ᵐ r ∂tm T, p r) {t : ℝ} (ht : t ≤ T) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 t), p r := by
  rw [tm, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) h

private lemma xk_psol_congr {κ : ℝ} {N : Fin d → E d → ℝ} {y₀ : E d → ℝ} {F F' y : ℝ → E d → ℝ}
    {F₁ Dy : Fin d → ℝ → E d → ℝ} (h : PSol D T κ N y₀ F F₁ y Dy)
    (hF : ∀ᵐ q ∂Qm D T, F q.1 q.2 = F' q.1 q.2) : PSol D T κ N y₀ F' F₁ y Dy := by
  refine ⟨h.mem, h.memD, h.h1, h.slice, fun t ht η Dη hη => ?_⟩
  rw [h.eq t ht η Dη hη]
  refine integral_congr_ae ((xk_ae_Ioc (ae_slice hF) ht.2).mono fun r hr => ?_)
  refine integral_congr_ae (hr.mono fun x hx => ?_)
  simp only at hx ⊢
  rw [hx]

private lemma xk_disp_congr {A : Fin d → Fin d → Fin d → Fin d → ℝ} {Mb Bf B₀ : ℝ}
    {b b' : Fin d → Fin d → Fin d → Fin d → ℝ → E d → ℝ} {f : Fin d → ℝ → E d → ℝ}
    {u₀ : Fin d → E d → ℝ} {Du₀ : Fin d → Fin d → E d → ℝ} {w : Fin d → ℝ → E d → ℝ}
    {Dw : Fin d → Fin d → ℝ → E d → ℝ} (h : Disp D T A Mb Bf B₀ b f u₀ Du₀ w Dw)
    (hb : ∀ᵐ q ∂Qm D T, ∀ α i k l, b α i k l q.1 q.2 = b' α i k l q.1 q.2) :
    Disp D T A Mb Bf B₀ b' f u₀ Du₀ w Dw := by
  refine ⟨fun α i k l => (h.b_meas α i k l).congr (hb.mono fun q hq => hq α i k l),
    fun α i k l => ?_, h.f_mem, h.f_bd, h.u0_ap, h.u0_bd, h.w_mem, h.Dw_mem, h.w_ap, ?_⟩
  · filter_upwards [h.b_bdd α i k l, hb] with q h1 h2
    rwa [← h2]
  · filter_upwards [h.eq, ae_slice hb] with t h1 h2 η hη
    rw [h1 η hη]
    congr 1
    refine integral_congr_ae (h2.mono fun x hx => ?_)
    simp only at hx ⊢
    simp only [hx]

/-- the input of a step may be changed on a null set -/
private lemma xk_step_congr {c : Ctx d} {a a' b : State d} (h : Step c a b)
    (e : ∀ᵐ q ∂Qm c.P.dom c.P.T, a.φ q.1 q.2 = a'.φ q.1 q.2 ∧ a.σ q.1 q.2 = a'.σ q.1 q.2 ∧
      a.z q.1 q.2 = a'.z q.1 q.2) : Step c a' b where
  φ := xk_ssol_congr h.φ (e.mono fun q hq => by simp only [gφ, hq.1, hq.2.1, hq.2.2])
  σ := xk_psol_congr h.σ (e.mono fun q hq => by simp only [gσ, hq.1, hq.2.1, hq.2.2])
  z := xk_ssol_congr h.z (e.mono fun q hq => by simp only [gz, hq.1, hq.2.2])
  disp := xk_disp_congr h.disp (e.mono fun q hq α i k l => by simp only [hq.1, hq.2.2])
  u_eq := h.u_eq
  Du_eq := h.Du_eq
  Du_mem := h.Du_mem

/-- the zero state is admissible -/
private lemma xk_zero (c : Ctx d) : Inp c (xk_st fun _ _ _ => 0) := by
  have h0 : MemLp (uncurry fun (_ : ℝ) (_ : E d) => (0 : ℝ)) 2 (Qm c.P.dom c.P.T) :=
    MemLp.zero
  have h1 (i) : c.P.dom.IsSliceDeriv c.P.T i (fun _ _ => 0) fun _ _ => 0 :=
    sliceDeriv_iff.mpr ⟨h0, h0, .of_forall fun t ψ hψ => by simp⟩
  exact ⟨h0, h0, h0, h1, h1, h1⟩

/-- the iteration -/
private lemma xk_iter (c : Ctx d) (hc : c.Ok) : ∃ s : ℕ → State d, s 0 = xk_st (fun _ _ _ => 0) ∧
    (∀ n, Inp c (s n)) ∧ ∀ n, Step c (s n) (s (n + 1)) := by
  let S : ℕ → {a // Inp c a} := fun n => Nat.rec ⟨_, xk_zero c⟩
    (fun _ a => ⟨(step_exists c hc a.2).choose, Step.inp hc (step_exists c hc a.2).choose_spec⟩) n
  exact ⟨fun n => (S n).1, rfl, fun n => (S n).2, fun n => (step_exists c hc (S n).2).choose_spec⟩

/-- the tail of the iteration has uniform bounds of the displacement gradient -/
private lemma xk_tail (c : Ctx d) (hc : c.Ok) : ∃ (C : ℝ) (r : ℕ → State d), 0 ≤ C ∧
    (∀ n, Inp c (r n)) ∧ (∀ n, Step c (r n) (r (n + 1))) ∧ ∀ n, U4 c C (r n) := by
  obtain ⟨s, s0, hi, hs⟩ := xk_iter c hc
  obtain ⟨C, l, hC, hl, h1⟩ := step_R1 c hc
  obtain ⟨C₁, hC₁, h1⟩ := h1 0 le_rfl
  obtain ⟨C₂, hC₂, h2⟩ := step_G4 c hc hC₁
  obtain ⟨C₃, hC₃, h3⟩ := step_U4 c hc hC₂
  have a1 : ∀ n, ∫ t in Ioo 0 c.P.T, Real.exp (-(l * t)) * (n2 (om c.P.dom) ((s n).σ t) ^ 2 +
      ∑ i, n2 (om c.P.dom) ((s n).Dσ i t) ^ 2) ≤ C + 0 := by
    intro n
    induction n with
    | zero =>
      have e (t : ℝ) : (xk_st fun _ _ _ => (0 : ℝ) : State d).σ t = fun _ => 0 := rfl
      have e' (i) (t : ℝ) : (xk_st fun _ _ _ => (0 : ℝ) : State d).Dσ i t = fun _ => 0 := rfl
      simp only [s0, e, e', n2_zero]
      simpa using hC
    | succ n ih => exact (h1 _ _ (hi n) (hs n) ih).1
  have a2 (n) : R1 c C₁ (s (n + 1)) := (h1 _ _ (hi n) (hs n) (a1 n)).2
  have a3 (n) : G4 c C₂ (s (n + 2)) := h2 _ _ (hi _) (hs _) (a2 n) (a2 (n + 1))
  have a4 (n) : U4 c C₃ (s (n + 3)) := h3 _ _ (hi _) (hs _) (a3 n)
  exact ⟨C₃, fun n => s (n + 3), hC₃, fun n => hi _, fun n => hs _, a4⟩

private lemma exists_fixed (c : Ctx d) (hc : c.Ok) : ∃ s, Inp c s ∧ Step c s s := by
  obtain ⟨C, r, hC, hi, hs, hU⟩ := xk_tail c hc
  obtain ⟨l, K, hl, -, hK⟩ := step_contract c hc hC
  have hd : ∀ n, dst c l (r n) (r (n + 1)) ≤ dst c l (r 0) (r 1) * (1 / 4) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (hK _ _ _ _ (hi n) (hi (n + 1)) (hs n) (hs (n + 1)) (hU (n + 2))).1
      rw [pow_succ]
      linarith
  set M := √(Real.exp (l * c.P.T) * dst c l (r 0) (r 1)) with hM
  have hL (p) : ∃ g, L2Lim (Qm c.P.dom c.P.T) (fun n => uncurry (xk_c (r n) p)) g := by
    refine xk_limit (fun n => xk_mem (hi n) p) (C := M) fun n => ?_
    refine (sq_le_sq₀ (n2_nonneg _) (by positivity)).mp ?_
    refine (xk_le_dst hl (hi n) (hi (n + 1)) p).trans ?_
    rw [mul_pow, hM, Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le xk_dst_nonneg), mul_assoc,
      ← pow_mul, mul_comm n 2, pow_mul]
    norm_num only
    exact mul_le_mul_of_nonneg_left (by simpa using hd n) (Real.exp_pos _).le
  choose g hg using hL
  let G : Fin 3 × Option (Fin d) → ℝ → E d → ℝ := fun p t x => g p (t, x)
  have hG (p) : L2Lim (Qm c.P.dom c.P.T) (fun n => uncurry (xk_c (r n) p))
      (uncurry (G p)) := hg p
  have ha : Inp c (xk_st G) := xk_inp hi hG
  obtain ⟨b, hb⟩ := step_exists c hc ha
  have hbi := Step.inp hc hb
  have t0 : Tendsto (fun n => dst c l (xk_st G) (r n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => xk_dst_nonneg) (fun n => xk_dst_le hl ha (hi n)) ?_
    have : Tendsto (fun n => ∑ p, n2 (Qm c.P.dom c.P.T)
        (fun y => xk_c (r n) p y.1 y.2 - G p y.1 y.2) ^ 2) atTop
        (𝓝 (∑ _p : Fin 3 × Option (Fin d), 0 ^ 2)) :=
      tendsto_finsetSum _ fun p _ => (hG p).lim.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at this
    refine this.congr fun n => Finset.sum_congr rfl fun p _ => ?_
    rw [xk_c_st, n2_sub_comm]
  have t1 : Tendsto (fun n => dst c l b (r (n + 1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => xk_dst_nonneg)
      (fun n => (hK _ _ _ _ ha (hi n) hb (hs n) (hU (n + 1))).1) ?_
    have := t0.const_mul (1 / 4)
    rwa [mul_zero] at this
  have t2 (p) : (fun y : ℝ × E d => G p y.1 y.2) =ᵐ[Qm c.P.dom c.P.T]
      fun y => xk_c b p y.1 y.2 := by
    have m1 := xk_mem hbi p
    have u1 : Tendsto (fun n => n2 (Qm c.P.dom c.P.T)
        (fun y => xk_c b p y.1 y.2 - xk_c (r (n + 1)) p y.1 y.2)) atTop (𝓝 0) := by
      have v1 := (t1.const_mul (Real.exp (l * c.P.T))).sqrt
      rw [mul_zero, Real.sqrt_zero] at v1
      refine squeeze_zero (fun n => n2_nonneg _) (fun n => ?_) v1
      exact Real.le_sqrt_of_sq_le (xk_le_dst hl hbi (hi (n + 1)) p)
    have u2 : L2Lim (Qm c.P.dom c.P.T) (fun n => uncurry (xk_c (r (n + 1)) p))
        (uncurry (xk_c b p)) :=
      ⟨fun n => xk_mem (hi _) p, m1, u1.congr fun n => n2_sub_comm _ _⟩
    have u3 := tendsto_nhds_unique ((hG p).comp (tendsto_add_atTop_nat 1)).toLp u2.toLp
    exact (MemLp.toLp_eq_toLp_iff _ _).mp u3
  refine ⟨b, hbi, xk_step_congr hb ?_⟩
  filter_upwards [t2 (0, none), t2 (1, none), t2 (2, none)] with q h1 h2 h3
  exact ⟨h1, h2, h3⟩

end FixedPointPart

/-! ### Weak solutions are fixed points

The choice of the fixed data, the step of a weak solution to itself, and the uniqueness. -/

section FromWeakPart

variable {d : ℕ} {D : C2Domain d} {T : ℝ}

private lemma exists_ctx {P : Model d} (hP : P.Hypotheses) {R : ℝ}
    {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} (hχ : P.ControlBound R χ)
    (h0 : ∀ᵐ y ∂Qm P.dom P.T, 0 ≤ χ.2 y.1 y.2) : ∃ c : Ctx d, c.Ok ∧ c.P = P ∧ c.χ = χ := by
  obtain ⟨N, cS, hN⟩ := exists_NF P.dom (by rcases hP.dim with h | h <;> omega)
  obtain ⟨Γ₀, Γ₁, hΓ0, hΓ1, hΓ⟩ := bdry_data hN (T := P.T) hP.σΓ_memLp
  obtain ⟨Du₀, -, hDu₀, -⟩ := u0_data hP
  obtain ⟨Bf, hBf, hf, hfB⟩ := force_facts hP
  obtain ⟨Mb, hMb⟩ := hP.B_bounded
  obtain ⟨l, u, hl, hlu, hu, hsep⟩ :=
    WantedExt.Biology.CancerGenomics.LactateDamageControlWanted.weakSolution_damage_separation
      P hP R
  obtain ⟨a, b, ha, hb, hab⟩ := hP.z₀_bounds
  obtain ⟨A, hA⟩ := hP.Ψ_bounded
  obtain ⟨L, hL⟩ := hP.perturb_lipschitz
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hL.continuous.continuousOn
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (eLpNorm_exponent_top hP.ι_memLp_top.aestronglyMeasurable ▸ hP.ι_memLp_top.eLpNorm_lt_top)
  rw [cyl_eq, eventually_map] at hC
  obtain ⟨r, h3, h1, h2⟩ := ((hP.beta_tendsto_zero.eventually_lt_atBot (-(C + A + B))).and
    (Ioo_mem_nhdsGT (lt_min hl ha))).exists
  obtain ⟨q, h6, h4, h5⟩ := ((hP.beta_tendsto_one.eventually_gt_atTop (C + A + B)).and
    (Ioo_mem_nhdsLT (max_lt hu hb))).exists
  rw [lt_min_iff] at h2
  rw [max_lt_iff] at h4
  have hK : ∀ᵐ y ∂Qm P.dom P.T, ∀ φ e, 0 ≤ P.ι y.1 y.2 - P.Ψ (y.2, φ, e) - bπ P r ∧
      P.ι y.1 y.2 - P.Ψ (y.2, φ, e) - bπ P q ≤ 0 := by
    filter_upwards [hC, mem_dom_ae P.dom P.T] with y k1 k2 φ e
    have k1 := abs_le.mp (show |P.ι y.1 y.2| ≤ C from k1)
    have k3 := abs_le.mp (hA (y.2, φ, e) ⟨k2.2, mem_univ _⟩)
    have k4 := abs_le.mp (hB r ⟨h1.le, by linarith⟩)
    have k5 := abs_le.mp (hB q ⟨by linarith, h5.le⟩)
    simp only [bπ]
    constructor <;> linarith
  exact ⟨⟨P, χ, R, r, q, N, cS, Γ₀, Γ₁, Du₀, |Mb|, Bf⟩, ⟨hP, hχ, h0, hN, hΓ0, hΓ1, hΓ, h1, h5,
    by linarith, hab.mono fun x h => ⟨h2.2.le.trans h.1, h.2.trans h4.2.le⟩,
    hK.mono fun y h φ e => (h φ e).1, hK.mono fun y h φ e => (h φ e).2,
    fun s hs => cyl_eq P.dom P.T ▸ (hsep χ s hχ hs).mono fun y h =>
      ⟨h2.1.le.trans h.1, h.2.trans h4.1.le⟩,
    hDu₀, abs_nonneg _, fun a b i j k l => (hMb a b i j k l).trans (le_abs_self _), hBf, hf, hfB⟩,
    rfl, rfl⟩

/-- the functional with data in `L²(Q)` is integrable in time -/
private lemma xl_pF_int {F₀ : ℝ → E d → ℝ} {F₁ : Fin d → ℝ → E d → ℝ} {η : E d → ℝ}
    {Dη : Fin d → E d → ℝ}
    (h0 : MemLp (uncurry F₀) 2 (Qm D T))
    (h1 : ∀ i, MemLp (uncurry (F₁ i)) 2 (Qm D T)) (hη : MemLp η 2 (om D))
    (hD : ∀ i, MemLp (Dη i) 2 (om D)) :
    Integrable (fun t => pF D (F₀ t) (fun i => F₁ i t) η Dη) (tm T) :=
  ((imul h0 (memLp_snd hη)).add (integrable_finsetSum Finset.univ fun i _ =>
    imul (h1 i) (memLp_snd (hD i)))).integral_prod_left.congr
      (.of_forall fun r => by simp [pF, uncurry])

/-- the form is integrable in time -/
private lemma xl_aF_int {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {y : ℝ → E d → ℝ}
    {Dy : Fin d → ℝ → E d → ℝ} {η : E d → ℝ} {Dη : Fin d → E d → ℝ}
    (h0 : MemLp (uncurry y) 2 (Qm D T))
    (h1 : ∀ i, MemLp (uncurry (Dy i)) 2 (Qm D T)) (hη : MemLp η 2 (om D))
    (hD : ∀ i, MemLp (Dη i) 2 (om D)) :
    Integrable (fun t => aF D 1 N (y t) (fun i => Dy i t) η Dη) (tm T) := by
  simp only [xcb_aF_eq]
  exact xl_pF_int (F₀ := fun t x => xb_c0 1 N (y t x) (fun i => Dy i t x) x)
    (F₁ := fun i t x => xb_c1 1 N (y t x) (fun i => Dy i t x) i x)
    (xb_c0_mem (xb_Bd_Q D T) hN.c1 h0 h1) (xb_c1_mem (xb_Bd_Q D T) hN.c1 h0 h1) hη hD

/-- the density of the boundary form is integrable -/
private lemma xl_bI_int {cS : ℝ} {N : Fin d → E d → ℝ} (hN : NF D N cS) {u v : E d → ℝ}
    {Du Dv : Fin d → E d → ℝ} (hu : H1 D u Du) (hv : MemLp v 2 (om D))
    (hD : ∀ i, MemLp (Dv i) 2 (om D)) : Integrable (bI N u Du v Dv) (om D) := by
  refine (integrable_finsetSum Finset.univ fun i _ =>
    (imul ((hu.mul_C1 (hN.c1 i)).memD i) hv).add (imul (hu.mul_C1 (hN.c1 i)).mem (hD i))).congr
      (.of_forall fun x => ?_)
  simp only [bI, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- the lactate of a weak solution -/
private lemma xl_σ (c : Ctx d) (hc : c.Ok) {s : State d} (h : c.P.IsWeakSolution c.χ s)
    (hi : Inp c s) :
    PSol c.P.dom c.P.T 1 c.N c.P.σ₀ (fun t x => gσ c s t x + c.Γ₀ t x) c.Γ₁ s.σ s.Dσ := by
  have := hc.nf.fin
  obtain ⟨k, hk⟩ := hc.hyp.k₁_bounds
  obtain ⟨S, hS⟩ := hc.hyp.S_bounds
  obtain ⟨hq, -⟩ := sg_of_weak hc.hyp hk hS hc.ctrl h
  obtain ⟨Cg, -, hg⟩ := gσ_mem c hc
  have hg := (hg s hi).1
  have hF : MemLp (uncurry fun t x => gσ c s t x + c.Γ₀ t x) 2 (Qm c.P.dom c.P.T) :=
    hg.add hc.Γ₀_mem
  refine PSol.of_test hc.nf hc.hyp.σ₀_memLp hF hc.Γ₁_mem hq.mem hq.memD hq.h1 hq.slice
    fun t ht η hη => sub_eq_zero.mp (Eq.trans ?_ (hq.eq t ht η hη))
  have hη := C1c.of_test hη
  have hH := H1.of_smooth (D := c.P.dom) hη.smooth
  have hle := ta_restrict_le (T := c.P.T) le_rfl ht.2
  rw [add_sub_assoc, ← integral_sub ((xl_aF_int hc.nf hq.mem hq.memD hH.mem hH.memD).mono_measure
    hle) ((xl_pF_int hF hc.Γ₁_mem hH.mem hH.memD).mono_measure hle)]
  congr 1
  refine integral_congr_ae (ae_mono hle ?_)
  obtain ⟨M, hM⟩ := hq.bdd
  filter_upwards [hq.h1, slice_memLp hq.memg, slice_memLp hF, slice_memLp hc.Γ₀_mem,
    ae_all_iff.mpr fun i => slice_memLp (hc.Γ₁_mem i), hq.trace, sg_slice hq.memb,
    sg_slice hq.memΓ, hc.Γ_eq, ae_slice hM] with r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have iG := integrable_finsetSum Finset.univ fun i _ => imul (h5 i) (hH.memD i)
  have iS := integrable_finsetSum Finset.univ fun i _ => imul (h1.memD i) (hH.memD i)
  have iB := xl_bI_int hc.nf h1 hH.mem hH.memD
  have i4 := (imul h4 hH.mem).add iG
  have e := (sg_trace hc.nf.c1 hc.nf.one h1.mem h1.memD h7 h6 hη).trans
    (integral_congr_ae (g := bI c.N (s.σ r) (fun i => s.Dσ i r) η fun i => partialDeriv i η)
      (.of_forall fun x => by
        simp only [bI, divF, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring))
  simp only [sub_mul]
  rw [integral_sub (imul h7 (hη.memLp _)) (imul h8 (hη.memLp _)), h9 η hη, e, aF, pF, pF]
  refine (integral_sub ((iS.add (imul h1.mem hH.mem)).add (iB.const_mul 1))
    ((imul h3 hH.mem).add iG)).symm.trans (.trans (integral_congr_ae (h10.mono fun x hx => ?_))
      ((integral_add (iS.add (imul h2 hH.mem)) (iB.sub i4)).trans
        (congrArg _ (integral_sub iB i4))))
  simp only [gσ, sgG, max_eq_left hx.1, Pi.add_apply, Pi.sub_apply]
  ring

private lemma step_of_weak (c : Ctx d) (hc : c.Ok) {s : State d} (h : c.P.IsWeakSolution c.χ s) :
    Inp c s ∧ Step c s s ∧ ∃ C, 0 ≤ C ∧ R1 c C s := by
  have hi : Inp c s := ⟨IsWS.φ_mem hc.hyp h, IsWS.σ_mem hc.hyp h, IsWS.z_mem hc.hyp h, h.φ_grad,
    h.σ_grad, h.z_grad⟩
  obtain ⟨hd, hDu⟩ := disp_of_sol hc.hyp hc.f_mem hc.f_le hc.Mb_le hc.du₀ h
  obtain ⟨M, hM⟩ := h.σ_bounds
  rw [cyl_eq] at hM
  refine ⟨hi, ⟨xk_ssol_congr (F := fun t x => Fs c.P c.χ s t x + s.φ t x) ⟨h.φ_time, hi.φ_mem,
    h.φ_grad, by simpa only [add_sub_cancel_right] using φ_neq hc.hyp hc.ctrl h⟩ ?_,
    xl_σ c hc h hi, xk_ssol_congr (F := fun t x => Γs c.P s t x - bπ c.P (s.z t x) + s.z t x)
    ⟨h.z_time, hi.z_mem, h.z_grad, by simpa only [add_sub_cancel_right] using (z_neq hc.hyp h).2⟩
    ?_, hd, fun t ht α => (h.u_time α).2 t ht, hDu, IsWS.Du_mem h⟩, ?_⟩
  · filter_upwards [IsWS.φ_bd h, hM] with y h1 h2
    simp only [Fs, gφ, pr, min_eq_left h1.2, max_eq_right h1.1, max_eq_left h2.1]
  · filter_upwards [hc.sep s h] with y h1
    simp only [Γs, gz, pr, min_eq_left h1.2, max_eq_right h1.1]
  have p (F : ℝ → E d → ℝ) := n2_nonneg (μ := Qm c.P.dom c.P.T) (uncurry F)
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => n2 (Qm c.P.dom c.P.T) (uncurry (s.Dφ i)) +
    n2 (Qm c.P.dom c.P.T) (uncurry (s.Dσ i)) +
    n2 (Qm c.P.dom c.P.T) (uncurry (s.Dz i)) +
    n2 (Qm c.P.dom c.P.T) (uncurry s.φt) + n2 (Qm c.P.dom c.P.T) (uncurry s.zt)
  have k (i) := And.intro (hC i) (And.intro (p (s.Dφ i)) (And.intro (p (s.Dσ i)) (p (s.Dz i))))
  have h1 := p s.φt
  have h2 := p s.zt
  have k0 := k ⟨0, dim_pos hc.hyp⟩
  refine ⟨C, by linarith, fun i => ?_, fun i => ?_, fun i => ?_, fun t h0 hT =>
    (prim_diffquot_le h.φ_time hi.φ_mem h0 hT).trans (mul_le_mul_of_nonneg_left ?_ h0.le),
    fun t h0 hT => (prim_diffquot_le h.z_time hi.z_mem h0 hT).trans
      (mul_le_mul_of_nonneg_left ?_ h0.le)⟩
  iterate 3 linarith [k i]
  iterate 2 linarith

private lemma weak_unique_state (c : Ctx d) (hc : c.Ok) {s s' : State d}
    (h : c.P.IsWeakSolution c.χ s)
    (h' : c.P.IsWeakSolution c.χ s') : ∀ᵐ y ∂Qm c.P.dom c.P.T, s.φ y.1 y.2 = s'.φ y.1 y.2 ∧
      s.σ y.1 y.2 = s'.σ y.1 y.2 ∧ s.u y.1 y.2 = s'.u y.1 y.2 ∧ s.z y.1 y.2 = s'.z y.1 y.2 := by
  obtain ⟨hi, hs, -⟩ := step_of_weak c hc h
  obtain ⟨hi', hs', C, hC, hR⟩ := step_of_weak c hc h'
  obtain ⟨C₁, hC₁, h1⟩ := step_G4 c hc hC
  obtain ⟨C₂, hC₂, h2⟩ := step_U4 c hc hC₁
  obtain ⟨l, K, hl, -, h3⟩ := step_contract c hc hC₂
  obtain ⟨h4, h5⟩ := h3 s s' s s' hi hi' hs hs' (h2 s' s' hi' hs' (h1 s' s' hi' hs' hR hR))
  have h0 : dst c l s s' = 0 := by linarith [xk_dst_nonneg (c := c) (l := l) (a := s) (a' := s')]
  have z {f g : ℝ → E d → ℝ} {K : ℝ} (hf : MemLp (uncurry f) 2 (Qm c.P.dom c.P.T))
      (hg : MemLp (uncurry g) 2 (Qm c.P.dom c.P.T))
      (h : n2 (Qm c.P.dom c.P.T) (fun y => f y.1 y.2 - g y.1 y.2) ^ 2 ≤ K * dst c l s s') :
      ∀ᵐ y ∂Qm c.P.dom c.P.T, f y.1 y.2 = g y.1 y.2 := by
    rw [h0, mul_zero] at h
    exact (ae_eq_zero_of_n2 (hf.sub hg) (pow_eq_zero_iff two_ne_zero |>.mp
      (h.antisymm (sq_nonneg _)))).mono fun y => sub_eq_zero.mp
  have e (p) := z (xk_mem hi p) (xk_mem hi' p) (xk_le_dst hl hi hi' p)
  have eD (α i) := ae_slice (z (hs.disp.Dw_mem α i) (hs'.disp.Dw_mem α i) (h5 α i))
  obtain ⟨Cp, -, hp⟩ := poincare c.P.dom (dim_pos hc.hyp)
  have ew (α) : ∀ᵐ x ∂om c.P.dom, ∀ᵐ r ∂tm c.P.T, s.w r x α = s'.w r x α := by
    refine Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (ae_of_slice_eq (F := fun t x => s.w t x α) (G := fun t x => s'.w t x α)
        (hs.disp.w_mem α) (hs'.disp.w_mem α) ?_))
    filter_upwards [hs.disp.w_ap, hs'.disp.w_ap, ae_all_iff.mpr (eD α)] with t k1 k2 k3
    have k4 := (k1 α).sub (k2 α)
    have k5 := hp _ _ k4
    simp only [n2_congr ((k3 _).mono fun x => sub_eq_zero.mpr), n2_zero, Finset.sum_const_zero,
      mul_zero] at k5
    exact (ae_eq_zero_of_n2 k4.h1.mem (k5.antisymm (n2_nonneg _))).mono fun x => sub_eq_zero.mp
  have eu (α) : ∀ᵐ y ∂Qm c.P.dom c.P.T, s.u y.1 y.2 α = s'.u y.1 y.2 α := by
    refine ae_of_slice_eq (sliceDeriv_iff.mp (h.u_grad α α)).1
      (sliceDeriv_iff.mp (h'.u_grad α α)).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht := Ioo_subset_Icc_self ht
    filter_upwards [(h.u_time α).2 t ht, (h'.u_time α).2 t ht, ew α] with x h2 h3 h4
    rw [h2, h3, integral_congr_ae (ae_mono (ta_restrict_le le_rfl ht.2) h4)]
  filter_upwards [e (0, none), e (1, none), e (2, none), ae_all_iff.mpr eu] with q k1 k2 k3 k4
  exact ⟨k1, k2, funext k4, k3⟩

end FromWeakPart

/-! ### A fixed point gives a weak solution

The truncations do not act on a fixed point, and the remaining derivatives and the trace
complete it to a weak solution. -/

section ToWeakPart

open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn MemH10On)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (apply4 contract)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- the weak equation and the second derivatives of a strong solution -/
private lemma xw_ssol {y₀ : E d → ℝ} {F y yt : ℝ → E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) (h : SSol D T y₀ F y yt Dy) :
    (∀ᵐ t ∂tm T, ∀ η, IsTestFunctionOn univ η →
      Integrable (fun x => yt t x * η x + ∑ i, Dy i t x * partialDeriv i η x) (om D) ∧
      ∫ x in D.carrier, (yt t x * η x + ∑ i, Dy i t x * partialDeriv i η x) =
        ∫ x in D.carrier, (F t x - y t x) * η x) ∧
    ∀ i j, ∃ G, D.IsSliceDeriv T j (Dy i) G := by
  have ht := h.prim.1
  rw [cyl_eq] at ht
  have hg : MemLp (uncurry fun t x => F t x - y t x - yt t x) 2 (Qm D T) :=
    (hF.sub h.mem).sub ht
  have h1 := slice_H1 h.der h.mem
  constructor
  · filter_upwards [h.eq, slice_memLp hg, slice_memLp ht, h1] with t h1 h2 h4 h5 η hη
    have hc := C1c.of_test hη
    have e := h1 η hc
    simp only [zero_mul, Finset.sum_const_zero, integral_zero, add_zero] at e
    have i1 := integrable_finsetSum Finset.univ fun i _ => imul (h5.memD i) (hc.memLp_pd i _)
    have i0 := imul h4 (hc.memLp _)
    refine ⟨i0.add i1, ?_⟩
    rw [integral_add i0 i1, e, ← integral_add i0 (imul h2 (hc.memLp _))]
    congr 1; ext x; ring
  · intro i j
    obtain ⟨C, -, hH⟩ := neumannH2 D
    have hD (i) := (sliceDeriv_iff.mp (h.der i)).2.1
    obtain ⟨G, hG, -⟩ := joint_deriv (hD i) j
      (((sum_slice hD).1.add (n2_slice_memLp hg)).const_mul C) (by
        filter_upwards [h.eq, h1, slice_memLp hg] with t h1 h2 h3
        obtain ⟨E, k1, k2⟩ := hH _ _ _ (fun _ _ => 0) (fun _ _ _ => 0) h2 h3 (fun _ => H1.zero) h1
        exact ⟨E i j, (k1 i).memD j, (k2 i j).trans_eq (by simp [n2_zero]), (k1 i).weak j⟩)
    exact ⟨G, hG⟩

/-- limits of `C¹` functions with compact support in the domain lie in `H¹₀` -/
private lemma xw_H10 {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : Approx D D.carrier u Du) :
    MemH10On D.carrier u := by
  have h1 := h.h1
  obtain ⟨η, e1, e2, e3⟩ := h
  have hk (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  choose ξ k1 k2 using fun k => (e1 k).exists_smooth D.isOpen
  choose n hb using fun k => (k2 k _ (hk k)).exists
  have hc := fun k => C1c.of_test (k1 k (n k))
  have small {f g : ℕ → E d → ℝ} {v : E d → ℝ} (hf : ∀ k, MemLp (f k) 2 (om D))
      (hg : L2Lim (om D) g v) (hfg : ∀ k x, |f k x - g k x| ≤ 1 / ((k : ℝ) + 1)) :=
    ((L2Lim.of_unif (fun k => (hf k).sub (hg.mem k)) MemLp.zero' fun ε hε =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε)).mono fun k hk x => by
        simpa using (hfg k x).trans hk).add hg).congr (f' := f) (g' := v)
      (fun k => .of_forall fun x => by simp) (.of_forall fun x => by simp)
  exact ⟨h1.mem, Du, fun i => ⟨h1.memD i, h1.weak i⟩, _, fun k => k1 k (n k),
    (small (fun k => (hc k).memLp _) e2 fun k x => (hb k x).1).eLpNorm, fun i =>
    (small (fun k => (hc k).memLp_pd i _) (e3 i) fun k x => (hb k x).2 i).eLpNorm⟩

/-- the boundary density is integrable -/
private lemma xw_bI {N : Fin d → E d → ℝ} (hN : ∀ i, ContDiff ℝ 1 (N i)) {u η : E d → ℝ}
    {Du : Fin d → E d → ℝ} (hu : H1 D u Du) (hη : ContDiff ℝ 1 η) :
    Integrable (bI N u Du η fun i => partialDeriv i η) (om D) := by
  have m {f : E d → ℝ} (hf : Continuous f) := cont_memLp D hf
  refine (integrable_finsetSum Finset.univ fun i _ =>
    ((imul (hu.memD i) (m ((hN i).continuous.mul hη.continuous))).add
      (imul hu.mem (m ((hN i).continuous.mul (pd_cont hη i))))).add
      (imul hu.mem (m (hη.continuous.mul (pd_cont (hN i) i))))).congr (.of_forall fun x =>
    Finset.sum_congr rfl fun i _ => ?_)
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

private lemma weak_of_step (c : Ctx d) (hc : c.Ok) {s : State d} (hi : Inp c s) (h : Step c s s) :
    ∃ s', c.P.IsWeakSolution c.χ s' := by
  have hP := hc.hyp
  have hN := hP.N_pos
  have hT := hP.T_pos
  obtain ⟨_, -, F1⟩ := gφ_mem c hc
  obtain ⟨_, -, F2⟩ := gσ_mem c hc
  obtain ⟨_, -, F3⟩ := gz_mem c hc
  replace F1 := (F1 s hi).1
  replace F2 := (F2 s hi).1
  replace F3 := (F3 s s hi h.Du_mem).1
  have rφ := (ssol_ge hc.nf hT hP.φ₀_mem.1 F1 h.φ (k := 0) (hP.φ₀_bounds.mono fun _ hx => hx.1)
    (.of_forall fun q hq => by
      simp [gφ, pr, min_eq_left (hq.le.trans hN.le), hq.le, Model.source_zero])).and
    (ssol_le hc.nf hT hP.φ₀_mem.1 F1 h.φ (k := c.P.N) (hP.φ₀_bounds.mono fun _ hx => hx.2)
      (.of_forall fun q hq => by
        obtain ⟨g, -, hg⟩ := hP.g_bounds
        have := mul_nonneg hN.le (hg (max (s.σ q.1 q.2) 0) (s.z q.1 q.2)).1
        rw [gφ, pr, min_eq_right hq.le, max_eq_right hN.le, Model.source_carrying _ hN.ne']
        linarith))
  have rz : ∀ᵐ y ∂Qm c.P.dom c.P.T, s.z y.1 y.2 ∈ Icc c.r₁ c.r₂ :=
    (ssol_ge hc.nf hT hP.z₀_mem.1 F3 h.z (hc.z₀_mem.mono fun _ hx => hx.1)
      (hc.lo.mono fun q h0 hq => by
        rw [gz, pr, min_eq_left (hq.le.trans hc.r_le), max_eq_left hq.le]
        linarith [h0 (s.φ q.1 q.2) (strain s.Du q.1 q.2)])).and
    (ssol_le hc.nf hT hP.z₀_mem.1 F3 h.z (hc.z₀_mem.mono fun _ hx => hx.2)
      (hc.hi.mono fun q h0 hq => by
        rw [gz, pr, min_eq_right hq.le, max_eq_right hc.r_le]
        linarith [h0 (s.φ q.1 q.2) (strain s.Du q.1 q.2)]))
  obtain ⟨S₀, hS⟩ := hP.S_bounds
  obtain ⟨_, hK⟩ := hP.k₁_bounds
  obtain ⟨_, _, ha, hL⟩ := hP.k₂_bounds
  have hχ := hc.ctrl.2.2
  rw [cyl_eq] at hχ
  obtain ⟨M, hM⟩ := sigma_le c hc F2 h.σ (k := |c.R| * S₀)
    (mul_nonneg (abs_nonneg _) ((hS 0 0).1.trans (hS 0 0).2)) (by
    filter_upwards [hχ] with q hq
    have h2 := mul_le_mul ((le_abs_self _).trans (hq.2.trans (le_abs_self _))) (hS (s.φ q.1 q.2)
      (s.z q.1 q.2)).2
      (hS _ _).1 (abs_nonneg _)
    rw [gσ]
    linarith [(c.P.uptake_mem_Icc (hK (s.φ q.1 q.2) (s.z q.1 q.2)).1 (hK _ _).2
      (ha.trans_le (hL _ _).1) (le_max_right (s.σ q.1 q.2) 0)).1])
  have rσ := (sigma_nonneg c hc F2 h.σ (hc.nonneg.mono fun q hq hlt => by
    have := mul_nonneg hq (hS (s.φ q.1 q.2) (s.z q.1 q.2)).1
    simp only [gσ, max_eq_right hlt.le, Model.uptake, mul_zero, zero_div]
    linarith)).and hM
  have src : ∀ᵐ y ∂Qm c.P.dom c.P.T,
      gφ c s y.1 y.2 - s.φ y.1 y.2 =
        c.P.source (s.φ y.1 y.2) (s.σ y.1 y.2) (s.z y.1 y.2) (c.χ.1 y.1 y.2) ∧
      gσ c s y.1 y.2 - s.σ y.1 y.2 = c.χ.2 y.1 y.2 * c.P.S (s.φ y.1 y.2) (s.z y.1 y.2) -
        c.P.uptake (s.φ y.1 y.2) (s.σ y.1 y.2) (s.z y.1 y.2) ∧
      gz c s s y.1 y.2 - s.z y.1 y.2 = c.P.ι y.1 y.2 -
        c.P.Ψ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2) - bπ c.P (s.z y.1 y.2) := by
    filter_upwards [rφ, rz, rσ] with y h1 h2 h3
    simp only [gφ, gσ, gz, pr, min_eq_left h1.2, max_eq_right h1.1, min_eq_left h2.2,
      max_eq_right h2.1, max_eq_left h3.1, add_sub_cancel_right, and_self]
  have cz {g : ℝ → ℝ} (hg : ContinuousOn g (Icc c.r₁ c.r₂)) :
      MemLp (uncurry fun t x => g (s.z t x)) 2 (Qm c.P.dom c.P.T) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine memLp_of_bdd ((hg.domRestrict.Icc_extend' (h := hc.r_le)).comp_aestronglyMeasurable
      hi.z_mem.aestronglyMeasurable |>.congr ?_) (rz.mono fun y hy => hC _ hy)
    filter_upwards [rz] with y hy using IccExtend_of_mem hc.r_le _ hy
  have hr : Icc c.r₁ c.r₂ ⊆ Ioo 0 1 := fun _ hr =>
    ⟨hc.r₁_pos.trans_le hr.1, hr.2.trans_lt hc.r₂_lt⟩
  have hβ := (beta_cont hP).mono hr
  obtain ⟨_, hL⟩ := hP.perturb_lipschitz
  -- bounded gradients
  obtain ⟨C, l, hC, -, h1⟩ := step_R1 c hc
  obtain ⟨C₁, h0, h1⟩ := h1 _ (abs_nonneg (∫ t in Ioo 0 c.P.T, Real.exp (-(l * t)) *
    (n2 (om c.P.dom) (s.σ t) ^ 2 + ∑ i, n2 (om c.P.dom) (s.Dσ i t) ^ 2)))
  replace h1 := (h1 s s hi h ((le_abs_self _).trans (le_add_of_nonneg_left hC))).2
  obtain ⟨C₂, -, hG⟩ := step_G4 c hc h0
  replace hG := hG s s hi h h1 h1
  have gb {i : Fin d} {f g : ℝ → E d → ℝ} (hf : c.P.dom.IsSliceDeriv c.P.T i f g)
      (h : ∀ᵐ t ∂tm c.P.T, MemLp (fun x => g t x ^ 2) 2 (om c.P.dom) ∧
        n2 (om c.P.dom) (fun x => g t x ^ 2) ≤ C₂) : c.P.dom.linftyL2 c.P.T g < ⊤ := by
    refine (linfty_le (C := √(C₂ * n2 (om c.P.dom) fun _ => 1)) ?_).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [h, slice_memLp (sliceDeriv_iff.mp hf).2.1] with t k1 k2
    refine ⟨k2, Real.le_sqrt_of_sq_le ?_⟩
    have := abs_integral_mul_le k1.1 (memLp_const (1 : ℝ))
    simp only [mul_one, ← n2_sq k2] at this
    exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_right k1.2 (n2_nonneg _)))
  -- the displacement
  have ub {t} (ht : t ≤ c.P.T) (α) : Approx c.P.dom c.P.dom.carrier
      (fun x => c.P.u₀ x α + ∫ r in Ioc 0 t, s.w r x α)
      fun i x => c.Du₀ α i x + ∫ r in Ioc 0 t, s.Dw α i r x :=
    (hc.du₀ α).add (Kc_time_integral (F := fun q : Fin d × Option (Fin d) =>
      q.2.elim (fun t x => s.w t x q.1) (s.Dw q.1)) (by
        rintro ⟨β, _ | i⟩
        exacts [h.disp.w_mem β, h.disp.Dw_mem β i]) h.disp.w_ap ht α)
  have hI := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := c.P.T))
  have ua : ∀ᵐ t ∂tm c.P.T, ∀ α, Approx c.P.dom c.P.dom.carrier
      (fun x => c.P.u₀ x α + ∫ r in Ioc 0 t, s.w r x α) fun i => s.Du α i t := by
    filter_upwards [h.Du_eq, hI] with t h1 ht α
    have := ub ht.2.le α
    exact this.congr_grad (this.h1.congr .rfl fun k => (h1 α k).symm)
  obtain ⟨c₀, Cp, hF⟩ := model_form hP
  obtain ⟨C, -, hD⟩ := disp_first hF hT hc.Mb0 hc.Bf0 (nA_nonneg (D := c.P.dom) c.Du₀)
  obtain ⟨d1, d2⟩ := hD _ _ _ _ _ _ h.disp
  have bd {v : Fin d → ℝ → E d → ℝ} {V : Fin d → Fin d → ℝ → E d → ℝ}
      (h1 : ∀ᵐ t ∂tm c.P.T, ∀ α, Approx c.P.dom c.P.dom.carrier (v α t) fun i => V α i t)
      (h2 : ∀ᵐ t ∂tm c.P.T, nA c.P.dom (fun α i => V α i t) ≤ C) (i : Fin d) :
      c.P.dom.linftyL2 c.P.T (v i) < ⊤ ∧ ∀ j, c.P.dom.linftyL2 c.P.T (V i j) < ⊤ := by
    refine ⟨(linfty_le (C := Cp * C) ?_).trans_lt ENNReal.ofReal_lt_top, fun j =>
      (linfty_le (C := C) ?_).trans_lt ENNReal.ofReal_lt_top⟩ <;>
    filter_upwards [h1, h2] with t k1 k2
    · exact ⟨(k1 i).h1.mem, (hF.poinc _ _ (k1 i)).trans (mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (f := fun α => ∑ j, n2 (om c.P.dom) (V α j t)) (fun _ _ =>
          Finset.sum_nonneg fun _ _ => n2_nonneg _) (Finset.mem_univ i)).trans k2) hF.Cp_nonneg)⟩
    · exact ⟨(k1 i).h1.memD j, (n2_le_nA (fun α i => V α i t) i j).trans k2⟩
  have bu := bd ua (by
    filter_upwards [h.Du_eq, hI] with t h1 ht
    refine le_of_eq_of_le ?_ (d2 t ht.2.le)
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => n2_congr (h1 α i))
  have bw := bd h.disp.w_ap d1
  obtain ⟨eφ, hφ⟩ := xw_ssol F1 h.φ
  obtain ⟨ez, hz⟩ := xw_ssol F3 h.z
  choose D2φ hφ using hφ
  choose D2z hz using hz
  obtain ⟨σb, b1, b2, b3⟩ := trace_exists hc.nf h.σ.mem h.σ.memD h.σ.h1
  have up i := prim_of_integral (hc.du₀ i).h1.mem (h.disp.w_mem i)
  refine ⟨{ s with
    D2φ := D2φ, D2z := D2z, σb := σb, u := fun t x α => c.P.u₀ x α + ∫ r in Ioc 0 t, s.w r x α },
    { φ_time := h.φ.prim
      φ_grad := hi.φ_D
      φ_grad_bounded := fun i => gb (hi.φ_D i) (hG.mono fun _ k => (k i).1)
      φ_hess := hφ
      φ_bounds := by rwa [cyl_eq]
      φ_eq := ?_
      σ_grad := hi.σ_D
      σ_slice := h.σ.slice
      σ_bounds := ⟨M, by rwa [cyl_eq]⟩
      σb_memLp := b1
      σb_trace := b2
      σ_eq := fun t ht η hη => ?_
      u_time := fun i => (up i).1
      u_grad := fun i j => sliceDeriv_iff.mpr
        ⟨(up i).2, h.Du_mem i j, ua.mono fun _ k => (k i).h1.weak j⟩
      w_grad := fun i j => sliceDeriv_iff.mpr
        ⟨h.disp.w_mem i, h.disp.Dw_mem i j, h.disp.w_ap.mono fun _ k => (k i).h1.weak j⟩
      u_bounded := fun i => ⟨(bu i).1, (bw i).1, fun j => ⟨(bu i).2 j, (bw i).2 j⟩⟩
      w_dirichlet := h.disp.w_ap.mono fun _ ht i => xw_H10 (ht i)
      u_eq := ?_
      z_time := h.z.prim
      z_grad := hi.z_D
      z_grad_bounded := fun i => gb (hi.z_D i) (hG.mono fun _ k => (k i).2)
      z_hess := hz
      z_bounds := by
        rw [cyl_eq]
        exact rz.mono fun y hy => hr hy
      beta_memLp := by
        rw [cyl_eq]
        exact cz hβ
      z_eq := ?_ }⟩
  · filter_upwards [eφ, ae_slice src] with t h1 h2 η hη
    refine (h1 η hη).2.trans (integral_congr_ae (h2.mono fun x hx => ?_))
    simp only [hx.1]
  · have := hc.nf.fin
    have hη' := C1c.of_test hη
    have m := hη'.memLp (om c.P.dom)
    have m' i := hη'.memLp_pd i (om c.P.dom)
    have ms := hη'.memLp c.P.dom.surface
    have hle : volume.restrict (Ioc 0 t) ≤ tm c.P.T := ta_restrict_le le_rfl ht.2
    have e := h.σ.eq t ht η _ (H1.of_smooth hη'.smooth)
    have ea : ∀ᵐ r ∂tm c.P.T, aF c.P.dom 1 c.N (s.σ r) (fun i => s.Dσ i r) η
        (fun i => partialDeriv i η) = (∑ i, ∫ x in c.P.dom.carrier, s.Dσ i r x *
          partialDeriv i η x) + (∫ x in c.P.dom.carrier, s.σ r x * η x) +
          ∫ x, σb r x * η x ∂c.P.dom.surface := by
      filter_upwards [b3, h.σ.h1] with r h1 h2
      have i1 := integrable_finsetSum Finset.univ fun i _ => imul (h2.memD i) (m' i)
      have e := integral_add (i1.add (imul h2.mem m)) (xw_bI hc.nf.c1 h2 hη'.smooth)
      simp only [Pi.add_apply] at e
      simp only [aF, one_mul]
      rw [h1 η hη', bF, ← integral_finsetSum _ fun i _ => imul (h2.memD i) (m' i),
        ← integral_add i1 (imul h2.mem m), e]
    have ep : ∀ᵐ r ∂tm c.P.T, pF c.P.dom (fun x => gσ c s r x + c.Γ₀ r x) (fun i => c.Γ₁ i r) η
        (fun i => partialDeriv i η) = (∫ x in c.P.dom.carrier, gσ c s r x * η x) +
          ∫ x, c.P.σΓ r x * η x ∂c.P.dom.surface := by
      filter_upwards [hc.Γ_eq, slice_memLp F2, slice_memLp hc.Γ₀_mem,
        ae_all_iff.mpr fun i => slice_memLp (hc.Γ₁_mem i)] with r h1 h2 h3 h4
      rw [h1 η hη']
      refine Eq.trans ?_ (integral_add (imul h2 m) ((imul h3 m).add
        (integrable_finsetSum Finset.univ fun i _ => imul (h4 i) (m' i))))
      rw [pF]
      congr 1; ext x; ring
    have bd {g : ℝ → E d → ℝ} (hg : MemLp (uncurry g) 2 ((tm c.P.T).prod c.P.dom.surface))
        := (imul hg (sg_snd ms)).integral_prod_left
    have ia := (((integrable_finsetSum Finset.univ fun i _ => integrable_slice_mul (h.σ.memD i)
      (memLp_snd (m' i))).add (integrable_slice_mul h.σ.mem (memLp_snd m))).add (bd b1)).congr
      (ea.mono fun _ h => h.symm)
    have ip := ((integrable_slice_mul F2 (memLp_snd m)).add (bd hP.σΓ_memLp)).congr
      (ep.mono fun _ h => h.symm)
    rw [(integral_congr_ae (ae_Ioc ?_ ht.2)).trans
      (integral_sub (ia.mono_measure hle) (ip.mono_measure hle))]
    · linarith
    filter_upwards [ae_slice src, h.σ.h1, slice_memLp F2, sg_slice b1, sg_slice hP.σΓ_memLp, ea,
      ep] with r k1 k2 k3 k6 k7 k8 k9
    have i1 := integrable_finsetSum Finset.univ fun i _ => imul (k2.memD i) (m' i)
    have es := integral_sub (imul k6 ms) (imul k7 ms)
    have eg := integral_sub (i1.add (imul k2.mem m)) (imul k3 m)
    have e1 := integral_add i1 (imul k2.mem m)
    rw [integral_finsetSum _ fun i _ => imul (k2.memD i) (m' i)] at e1
    simp only [sub_mul, Pi.add_apply] at *
    rw [k8, k9, es, integral_congr_ae (k1.mono fun x hx => ?_), eg, e1]
    · ring
    linear_combination η x * hx.2.1
  · filter_upwards [h.disp.eq, h.disp.w_ap, hI, h.Du_eq, ae_all_iff.mpr fun α => ae_all_iff.mpr
      fun i => ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => slice_aesm (h.disp.b_meas α i k l)]
      with t h1 h2 h4 h5 h3 η hη
    have hη' α := C1c.of_test (hη α)
    have hp (α i) := (hη' α).memLp_pd i (om c.P.dom)
    have e1 := h1 η hη'
    have g2 := integral_sub (pair_integrable (fl_memLp c.P.A fun α => (h2 α).h1.memD) hp)
      (pair_integrable (stress_bound hc.Mb0 h3 (fun α i k l => .of_forall fun x =>
        hc.Mb_le _ _ _ _ _ _) fun α => (ub h4.2.le α).h1.memD).1 hp)
    rw [integral_congr_ae ((ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => h5 k l).mono
      fun x hx => ?_), g2, e1, add_sub_cancel_right]
    have s1 : strain s.Dw t x = symPart fun i j => s.Dw i j t x := rfl
    have s2 : strain s.Du t x = symPart fun i j => s.Du i j t x := rfl
    simp only [← hx, ← Finset.sum_sub_distrib]
    rw [s1, s2, contract_symPart fun i j => by simp only [Pi.add_apply,
      apply4_symm hP.A_symm _ i j, apply4_symm (hP.B_symm _ _) _ i j]]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, Pi.add_apply, apply4_symPart hP.A_symm, apply4_symPart (hP.B_symm _ _), fl]
    ring
  · filter_upwards [ez, ae_slice src, slice_memLp F3, slice_memLp hi.z_mem,
      slice_memLp (cz (g := bπ c.P) (hβ.add hL.continuous.continuousOn))] with t h1 h2 h3 h4 h5 η hη
    have hm := (C1c.of_test hη).memLp (om c.P.dom)
    obtain ⟨i1, e1⟩ := h1 η hη
    have i2 := imul h5 hm
    refine Eq.trans ?_ (((integral_add i1 i2).trans (congrArg (· + _) e1)).trans
      ((integral_add (imul (h3.sub h4) hm) i2).symm.trans
        (integral_congr_ae (h2.mono fun x hx => ?_))))
    · congr 1; ext x; rw [bπ]; ring
    · simp only [Pi.sub_apply]
      linear_combination η x * hx.2.2

end ToWeakPart

/-! ### Assembly

The fixed point gives existence, and the contraction estimate gives uniqueness. -/

section MainAssemblyPart

variable {d : ℕ}

/-- existence and uniqueness, with the cylinder measure written as a product -/
private lemma existsUnique_main (P : Model d) (hP : P.Hypotheses)
    (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (hχ : P.IsControl χ)
    (hχ₂ : ∀ᵐ y ∂Qm P.dom P.T, 0 ≤ χ.2 y.1 y.2) :
    (∃ s : State d, P.IsWeakSolution χ s) ∧
      ∀ s s' : State d, P.IsWeakSolution χ s → P.IsWeakSolution χ s' →
        ∀ᵐ y ∂Qm P.dom P.T,
          s.φ y.1 y.2 = s'.φ y.1 y.2 ∧ s.σ y.1 y.2 = s'.σ y.1 y.2 ∧
            s.u y.1 y.2 = s'.u y.1 y.2 ∧ s.z y.1 y.2 = s'.z y.1 y.2 := by
  obtain ⟨R, hR⟩ := hχ
  obtain ⟨c, hc, rfl, rfl⟩ := exists_ctx hP hR hχ₂
  obtain ⟨s, hi, hs⟩ := exists_fixed c hc
  exact ⟨weak_of_step c hc hi hs, fun s s' h h' => weak_unique_state c hc h h'⟩

end MainAssemblyPart

end Helpers

/-- **Existence and uniqueness of weak solutions of the lactate–damage system** (Cavalleri and
Miranville, Theorem 2.6 (i)). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`), and let `χ = (χ₁, χ₂)` be a control in
`U = [L²(0, T; H¹(Ω)) ∩ L^∞(Q)] × L^∞(Q)` (`Model.IsControl`) with `χ₂ ≥ 0` almost everywhere in
`Q`. Then the state system has a weak solution `s` (`Model.IsWeakSolution`, the source's
Definition 2.5, which includes `0 ≤ σ ≤ M` for some constant `M` and `β(z) ∈ L²(Q)`), and any two
weak solutions for `χ` have the same tumour density `φ`, lactate `σ`, displacement `u` and damage
`z` almost everywhere in `Q`.

The hypothesis `χ₂ ≥ 0` is added to the printed wording of Theorem 2.6 (i), "For every `χ ∈ U`,
the state system admits a unique solution in the sense of Definition 2.5". The lactate bound of
`Model.IsWeakSolution` asks for some constant `M`; Definition 2.5 reads `0 ≤ σ ≤ M` with
`M = M(M₀, S*)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Theorem 2.6 (i) and Definition 2.5. -/
public theorem existsUnique_weakSolution {d : ℕ} (P : Model d) (hP : P.Hypotheses)
    (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (hχ : P.IsControl χ)
    (hχ₂ : ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), 0 ≤ χ.2 y.1 y.2) :
    (∃ s : State d, P.IsWeakSolution χ s) ∧
      ∀ s s' : State d, P.IsWeakSolution χ s → P.IsWeakSolution χ s' →
        ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)),
          s.φ y.1 y.2 = s'.φ y.1 y.2 ∧ s.σ y.1 y.2 = s'.σ y.1 y.2 ∧
            s.u y.1 y.2 = s'.u y.1 y.2 ∧ s.z y.1 y.2 = s'.z y.1 y.2 := by
  have hm := cyl_eq P.dom P.T
  rw [hm] at hχ₂ ⊢
  exact existsUnique_main P hP χ hχ hχ₂

end WantedExt.Biology.CancerGenomics.LactateDamageControlWanted
