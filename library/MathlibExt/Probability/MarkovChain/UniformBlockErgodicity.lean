/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TotalVariationLimit
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.Analysis.SpecificLimits.Normed

/-!
**Ergodicity from one contracting time block.** If the Dobrushin coefficient of a transition
kernel at time $d$ is at most $q<1$, then $n$ complete blocks contract distances by $q^n$.
The stationary probability is constructed as the total variation limit of the block iterates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open MathlibExt.Probability.TotalVariationDistance MathlibExt.InformationTheory.DobrushinContraction

namespace ProbabilityTheory.Kernel

variable {T X : Type*} [AddCommMonoid T] [MeasurableSpace X]
variable (P : T → Kernel X X) [∀ t, IsMarkovKernel (P t)]

/-- **Uniform ergodicity over blocks.** A law $\pi$ is invariant at all times and is the only such
probability law. For any initial probability laws $\mu,\nu$, any $n\ge0$ and remaining time $r$,
$d_{TV}(\mu P_{nd+r},\nu P_{nd+r})\le q^n d_{TV}(\mu,\nu)$ and
$d_{TV}(\mu P_{nd+r},\pi)\le q^n$.

Source: the block formulation is defined here to express the convergence in [S. Habenschuss,
Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit models*
(Methods, Lemmas 2–3)][habenschuss2013stochastic] (not read; unverified). -/
def UniformBlockLimit (d : T) (q : ℝ) (π : ProbabilityMeasure X) : Prop :=
  (∀ t, (P t).Invariant π.toMeasure) ∧
  (∀ ν : ProbabilityMeasure X, (∀ t, (P t).Invariant ν.toMeasure) → ν = π) ∧
  (∀ (n : ℕ) (r : T) (μ ν : ProbabilityMeasure X),
    totalVariationDist (P (n • d + r) ∘ₘ μ.toMeasure) (P (n • d + r) ∘ₘ ν.toMeasure) ≤
      q ^ n * totalVariationDist μ.toMeasure ν.toMeasure) ∧
  ∀ (n : ℕ) (r : T) (μ : ProbabilityMeasure X),
    totalVariationDist (P (n • d + r) ∘ₘ μ.toMeasure) π.toMeasure ≤ q ^ n

variable {P} (hadd : ∀ s t, P (s + t) = P s ∘ₖ P t)

include hadd

private theorem block_bound {d : T} {q : ℝ} (hc : dobrushinCoeff (P d) ≤ q) (n : ℕ) (r : T)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalVariationDist (P (n • d + r) ∘ₘ μ) (P (n • d + r) ∘ₘ ν) ≤
      q ^ n * totalVariationDist μ ν := by
  induction n with
  | zero => simpa using totalVariationDist_comp_le_self (P r) μ ν
  | succ n ih =>
    simp only [succ_nsmul', add_assoc, hadd d (n • d + r), ← Measure.comp_assoc, pow_succ',
      mul_assoc]
    exact (totalVariationDist_comp_le _ _ _).trans (mul_le_mul hc ih totalVariationDist_nonneg
      ((dobrushinCoeff_mem_Icc _).1.trans hc))

/-- **One contracting block yields a unique stationary probability.** On a nonempty measurable
space let $P_{s+t}=P_s P_t$ be Markov kernels. If
$\sup_{x,y}d_{TV}(P_d(x),P_d(y))\le q<1$, a unique stationary probability $\pi$ exists and
all initial probabilities satisfy the contraction and convergence bounds with factor $q^n$
at time $nd+r$. No countability or topology is required of the state space.

Source: the general kernel result is derived here by a uniform limit on events; the spiking-network
application is [S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical
microcircuit models* (Methods, Lemmas 2–3)][habenschuss2013stochastic] (not read; unverified). -/
theorem exists_uniformBlockLimit [Nonempty X] {d : T} {q : ℝ}
    (hc : dobrushinCoeff (P d) ≤ q) (hq : q < 1) :
    ∃ π : ProbabilityMeasure X, UniformBlockLimit P d q π := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set μ := Measure.dirac x with hμ
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set u : ℕ → ProbabilityMeasure X := fun n ↦ ⟨P (n • d) ∘ₘ μ, inferInstance⟩ with hu
  have hq0 := (dobrushinCoeff_mem_Icc _).1.trans hc
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
  have hbound (n : ℕ) (a b : Measure X) [IsProbabilityMeasure a] [IsProbabilityMeasure b] :
      totalVariationDist (P (n • d) ∘ₘ a) (P (n • d) ∘ₘ b) ≤ q ^ n := by
    simpa only [add_zero, mul_one] using (block_bound hadd hc n 0 a b).trans
      (mul_le_mul_of_nonneg_left totalVariationDist_le_one (pow_nonneg hq0 n))
  obtain ⟨π, hπ⟩ := ProbabilityMeasure.exists_totalVariationLimit u _ hlim (by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    change totalVariationDist (P (n • d) ∘ₘ μ) (P ((n + k) • d) ∘ₘ μ) ≤ q ^ n
    simpa only [add_nsmul, hadd (n • d) (k • d), ← Measure.comp_assoc] using
      hbound n μ (P (k • d) ∘ₘ μ))
  have hstat (t : T) : (P t).Invariant π.toMeasure := by
    apply totalVariationDist_eq_zero_iff.mp
    apply le_antisymm _ totalVariationDist_nonneg
    apply ge_of_tendsto' (show Tendsto (fun n : ℕ ↦ q ^ n + q ^ n + q ^ n) atTop (𝓝 0) by
      simpa using (hlim.add hlim).add hlim)
    intro n
    have hmove : P t ∘ₘ (u n).toMeasure = P (n • d) ∘ₘ (P t ∘ₘ μ) := by
      change P t ∘ₘ (P (n • d) ∘ₘ μ) = _
      rw [Measure.comp_assoc, Measure.comp_assoc, ← hadd, ← hadd, add_comm]
    have hnear := totalVariationDist_comp_le_self (P t) π.toMeasure (u n).toMeasure
    rw [totalVariationDist_comm (μ := π.toMeasure)] at hnear
    have hmiddle : totalVariationDist (P t ∘ₘ (u n).toMeasure) (u n).toMeasure ≤ q ^ n := by
      simp only [hmove]
      exact hbound n _ _
    linarith [totalVariationDist_triangle (μ := P t ∘ₘ π.toMeasure)
      (ν := P t ∘ₘ (u n).toMeasure) (ρ := π.toMeasure),
      totalVariationDist_triangle (μ := P t ∘ₘ (u n).toMeasure) (ν := (u n).toMeasure)
        (ρ := π.toMeasure), hπ n]
  have hconv (n : ℕ) (r : T) (ν : ProbabilityMeasure X) :
      totalVariationDist (P (n • d + r) ∘ₘ ν.toMeasure) π.toMeasure ≤ q ^ n := by
    simpa only [(hstat (n • d + r)).def, mul_one] using
      (block_bound hadd hc n r ν.toMeasure π.toMeasure).trans
        (mul_le_mul_of_nonneg_left totalVariationDist_le_one (pow_nonneg hq0 n))
  refine ⟨π, hstat, ?_, fun n r μ' ν ↦ block_bound hadd hc n r _ _, hconv⟩
  intro ν hν
  apply Subtype.ext
  change ν.toMeasure = π.toMeasure
  apply totalVariationDist_eq_zero_iff.mp
  apply le_antisymm _ totalVariationDist_nonneg
  apply ge_of_tendsto' hlim fun n ↦ ?_
  simpa only [(hν (n • d + 0)).def] using hconv n 0 ν

end ProbabilityTheory.Kernel
