/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.UniformConvergenceERM
import CSLibExt.MachineLearning.PACLearning.CountableUnionNonuniform
import Mathlib.Tactic.Linarith

/-!
# Approximate empirical risk minimization

The type `C` is the hypothesis class itself. A rule with codomain `C` returns a class member
on every sample, including samples of probability zero. Only the representative event in
the uniform convergence bound is required to be measurable.
-/

public section

open MeasureTheory Set Cslib.MachineLearning.PACLearning
open CSLibExt.MachineLearning.GeneralizationBounds (empiricalRisk risk)

namespace ApproximateERM

variable {C Z : Type*} [Nonempty C]

/-- **Simultaneous approximate selection for a lower-bounded loss.** Let $C$ be nonempty and
let the real loss $L$ on $C\times Z$ have a common lower bound $b$. For every positive sample
size $m$ and every $\eta>0$, one map $A:Z^m\to C$ has empirical risk at most the empirical
risk of any competitor plus $\eta$ on each sample. -/
theorem exists_rule_of_lower_bound (L : C → Z → ℝ) {b : ℝ} (hb : ∀ h z, b ≤ L h z)
    (m : ℕ) [NeZero m] (η : ℝ) (hη : 0 < η) :
    ∃ A : (Fin m → Z) → C, ∀ S h, empiricalRisk L S (A S) ≤ empiricalRisk L S h + η := by
  refine Classical.axiomOfChoice (r := fun (S : Fin m → Z) (g : C) =>
    ∀ h, empiricalRisk L S g ≤ empiricalRisk L S h + η) ?_
  intro S
  -- Use the full class at every index, with no structural penalty.
  obtain ⟨p, _, hp⟩ := exists_isApproxSRM L (fun _ => univ) (fun _ _ _ => 0) (fun _ => 0)
    hb (fun _ _ _ => le_rfl) ⟨0, univ_nonempty⟩ 0 hη S
  exact ⟨p.2, fun h => by simpa only [add_zero] using hp 0 h (mem_univ h)⟩

/-- **Existence of approximate empirical risk minimizers on all samples.** Let $C$ be a
nonempty hypothesis class, $Z$ a measurable space and $L$ a nonnegative real loss. For each
$m\ge 1$ and $\eta>0$, there is a single rule $A:Z^m\to C$ with
$L_S(A(S))\le L_S(h)+\eta$ for every sample $S$ and every $h\in C$. It does not depend on
the data distribution. Neither measurability of the rule nor attainment of the infimum is
required. The measurable structure on $Z$ specifies the setting but is not used in selection. -/
theorem exists_rule [_mZ : MeasurableSpace Z] (L : C → Z → ℝ) (hnn : ∀ h z, 0 ≤ L h z)
    (m : ℕ) [NeZero m] (η : ℝ) (hη : 0 < η) :
    ∃ A : (Fin m → Z) → C, ∀ S h, empiricalRisk L S (A S) ≤ empiricalRisk L S h + η :=
  exists_rule_of_lower_bound L hnn m η hη

/-- **Approximate minimization with a signed loss.** Let $C$ be a nonempty hypothesis class
and $Z$ a measurable space. Suppose the real loss $L$ has uniform convergence bound $N$.
Take $\varepsilon/2,\delta\in(0,1)$, real $\eta$ and positive $m\ge N(\varepsilon/2,\delta)$.
If $A:Z^m\to C$ satisfies $L_S(A(S))\le L_S(h)+\eta$ for every $S,h$, then for every
probability law $D$ all class members and all outputs have integrable loss. The outer
probability under $D^m$ that the output risk exceeds the class infimum by more than
$\varepsilon+\eta$ is at most $\delta$. -/
theorem failure_bound_of_uniform_convergence [MeasurableSpace Z] (L : C → Z → ℝ)
    (N : ℝ → ℝ → ℕ) (hN : IsUniformConvergenceBound L N) {ε δ η : ℝ}
    (hε : ε / 2 ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) {m : ℕ} [NeZero m]
    (hm : N (ε / 2) δ ≤ m) (A : (Fin m → Z) → C)
    (hA : ∀ S h, empiricalRisk L S (A S) ≤ empiricalRisk L S h + η) :
    ∀ (D : Measure Z) [IsProbabilityMeasure D],
      (∀ h, Integrable (L h) D) ∧ (∀ S, Integrable (L (A S)) D) ∧
      (Measure.pi fun _ : Fin m => D)
        {S | (⨅ h, risk L D h) + ε + η < risk L D (A S)} ≤ ENNReal.ofReal δ := by
  intro D _
  -- One representative sample supplies integrability for the entire class.
  have hprob := (hN (ε / 2) δ hε hδ D m hm).2
  obtain ⟨S₀, hS₀⟩ := nonempty_of_measureReal_ne_zero ((sub_pos.mpr hδ.2).trans_le hprob).ne'
  have hint (h : C) : Integrable (L h) D := (hS₀ h).1
  refine ⟨hint, fun S => hint (A S), ?_⟩
  refine (measure_mono ?_).trans
    (measure_nonRepresentative_le_of_isUniformConvergenceBound L N hε hδ D hN hm)
  intro S hfail hrep
  change (⨅ h, risk L D h) + ε + η < risk L D (A S) at hfail
  apply hfail.not_ge
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply le_ciInf
  intro h
  linarith only [neg_le_of_abs_le (hrep (A S)).2, hA S h, le_of_abs_le (hrep h).2]

/-- **Failure bound for approximate empirical risk minimization.** Let $C$ be nonempty,
$Z$ a measurable space and $L$ a nonnegative real loss with uniform convergence bound $N$.
Take $\varepsilon,\delta\in(0,1)$, $\eta\ge 0$ and a positive sample size
$m\ge N(\varepsilon/2,\delta)$. Suppose $A:Z^m\to C$ satisfies
$L_S(A(S))\le L_S(h)+\eta$ for every sample $S$ and competitor $h$. For every probability
law $D$, all class losses are integrable, including the loss of every output even on null
samples. The outer probability under $D^m$ of
$L_D(A(S))>\inf_{h\in C} L_D(h)+\varepsilon+\eta$ is at most $\delta$. The rule and failure
set need not be measurable, and no minimizer of the risk is assumed. Nonnegativity of the
loss and tolerance specifies the learning problem; the comparison itself uses no sign bound. -/
theorem failure_bound [MeasurableSpace Z] (L : C → Z → ℝ) (N : ℝ → ℝ → ℕ)
    (hN : IsUniformConvergenceBound L N) (_hnn : ∀ h z, 0 ≤ L h z) {ε δ η : ℝ}
    (hε : ε ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) (_hη : 0 ≤ η) {m : ℕ} [NeZero m]
    (hm : N (ε / 2) δ ≤ m) (A : (Fin m → Z) → C)
    (hA : ∀ S h, empiricalRisk L S (A S) ≤ empiricalRisk L S h + η) :
    ∀ (D : Measure Z) [IsProbabilityMeasure D],
      (∀ h, Integrable (L h) D) ∧ (∀ S, Integrable (L (A S)) D) ∧
      (Measure.pi fun _ : Fin m => D)
        {S | (⨅ h, risk L D h) + ε + η < risk L D (A S)} ≤ ENNReal.ofReal δ :=
  failure_bound_of_uniform_convergence L N hN
    ⟨half_pos hε.1, (half_lt_self hε.1).trans hε.2⟩ hδ hm A hA

end ApproximateERM
