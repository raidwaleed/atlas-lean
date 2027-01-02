/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SymmetricMahlerVolume.SymmetricMahlerVolumeBound
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Strong convergence below the exponent of weak convergence

Let $A$ be a measurable subset of $\mathbb R^n$ of finite measure and $1 < q < p < \infty$. A
sequence in the real space $L^p(A)$ that converges to $f \in L^p(A)$ weakly and almost everywhere on
$A$ converges to $f$ in $L^q(A)$.

The norms of a weakly convergent sequence in $L^p$ are bounded. For $1 < q < p < \infty$, a bound in
$L^p$ gives uniform integrability in $L^q$ by Hölder's inequality, and then, on a set of finite
measure, convergence almost everywhere gives convergence in $L^q$ by Vitali's theorem.

For a proof by truncation, the Markov bound on the level sets of $|u_j - f|^p$ is
`MathlibExt.Probability.Martingale.measure_ge_le_ofReal_integral_div` from `RealizedQV`.
-/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

-- The norms along a weakly convergent sequence are bounded, by the uniform boundedness principle.
private theorem exists_norm_le_of_weak_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {u : ℕ → E} {f : E} (h : ∀ ℓ : StrongDual ℝ E, Tendsto (fun j => ℓ (u j)) atTop (𝓝 (ℓ f))) :
    ∃ C : ℝ, ∀ j, ‖u j‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun j => NormedSpace.inclusionInDoubleDualLi ℝ (u j))
    fun ℓ => by
      obtain ⟨C, hC⟩ := (h ℓ).norm.bddAbove_range
      exact ⟨C, fun j => hC ⟨j, rfl⟩⟩
  exact ⟨C, fun j => by simpa only [LinearIsometry.norm_map] using hC j⟩

-- Hölder's inequality on small sets: a bound in `L^p` gives uniform integrability in `L^q`,
-- for `1 < q < p < ∞`.
private theorem unifIntegrable_of_eLpNorm_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} (hq : 1 < q) (hqp : q < p) (hp : p < ∞) {g : ι → α → ℝ}
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) {C : ℝ≥0} (hC : ∀ i, eLpNorm (g i) p μ ≤ C) :
    UnifIntegrable g q μ := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' (hqp.trans hp).ne
  have hr : 0 < 1 / q.toReal - 1 / p.toReal :=
    sub_pos.2 (one_div_lt_one_div_of_lt hq0 ((ENNReal.toReal_lt_toReal (hqp.trans hp).ne hp.ne).2
      hqp))
  have hlim : Tendsto (fun ε : ℝ≥0∞ => (C : ℝ≥0∞) * ε ^ (1 / q.toReal - 1 / p.toReal)) (𝓝 0)
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
      ((ENNReal.continuous_rpow_const (y := 1 / q.toReal - 1 / p.toReal)).tendsto 0)
      (.inr ENNReal.coe_ne_top)
    rwa [ENNReal.zero_rpow_of_pos hr, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun ε => iSup_le fun i => iSup₂_le fun s hs => ?_
  calc eLpNorm (g i) q (μ.restrict s)
      ≤ eLpNorm (g i) p (μ.restrict s) *
          μ.restrict s Set.univ ^ (1 / q.toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp.le (hg i).restrict
    _ ≤ C * ε ^ (1 / q.toReal - 1 / p.toReal) := by
        rw [Measure.restrict_apply_univ]
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC i)

set_option linter.unusedVariables false in
/-- Let $A \subseteq \mathbb R^n$ be Lebesgue measurable and of finite measure, and let
$1 < p < \infty$. Suppose a sequence $(u_j)$ in the real space $L^p(A)$ converges to
$f \in L^p(A)$ both against every continuous linear functional and pointwise almost everywhere
on $A$. Then $\|u_j - f\|_{L^q(A)}$ tends to zero for every $q$ with $1 < q < p$.

Source: [Juha Kinnunen, *Real Analysis* (Aalto University, 2026, §5.4, Theorem 5.29,
pp. 142–143)][kinnunen2026real] (not read; unverified). -/
theorem tendsto_eLpNorm_sub_of_weak_tendsto_of_ae_tendsto
    {n : ℕ} {A : Set (Fin n → ℝ)} (hA : NullMeasurableSet A volume)
    (hAfin : OpenProblem30000631.euclideanVolume A < ∞)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p < ∞)
    {u : ℕ → Lp ℝ p (volume.restrict A)} {f : Lp ℝ p (volume.restrict A)}
    (hweak : letI hp₁ : Fact (1 ≤ p) := ⟨hp.le⟩
      ∀ ℓ : StrongDual ℝ (Lp ℝ p (volume.restrict A)),
        Tendsto (fun j => ℓ (u j)) atTop (𝓝 (ℓ f)))
    (hae : ∀ᵐ x ∂volume.restrict A, Tendsto (fun j => u j x) atTop (𝓝 (f x))) :
    ∀ q : ℝ≥0∞, 1 < q → q < p →
      Tendsto (fun j => eLpNorm (fun x => u j x - f x) q (volume.restrict A)) atTop (𝓝 0) := by
  intro q hq hqp
  have : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin⟩
  let hp₁ : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC⟩ := exists_norm_le_of_weak_tendsto hweak
  have hbound (j : ℕ) : eLpNorm (u j) p (volume.restrict A) ≤ C.toNNReal := by
    rw [← ENNReal.ofReal_toReal (Lp.memLp (u j)).eLpNorm_ne_top, ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal (hC j)
  exact tendsto_Lp_finite_of_tendsto_ae hq.le (hqp.trans hp_top).ne
    (fun j => Lp.aestronglyMeasurable (u j)) ((Lp.memLp f).mono_exponent hqp.le)
    (unifIntegrable_of_eLpNorm_le hq hqp hp_top (fun j => Lp.aestronglyMeasurable (u j)) hbound) hae

end MeasureTheory
