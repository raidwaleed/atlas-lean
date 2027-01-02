/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DecisionMaking.StructuredObservations
import Mathlib.Tactic

/-!
# A product over the rounds of a run whose factors have mean at most one

Along a run of decision making with structured observations, suppose that each round carries a
nonnegative factor, read from the rounds already played and from the decision and the outcome of
that round, whose mean over the decision and the outcome is at most one after every history.
What is the mean of the product of those factors over a run?

* `lintegral_prod_le_one`: the mean of the product over the rounds is at most one.

**Reading.** A factor of mean at most one costs nothing on average, whatever the history before
it, so a run of such factors costs nothing either: this is the exponential-moment argument of
sequential estimation, with no martingale machinery.

## Conventions

Rounds are numbered from $0$; the factor of round $t$ reads the first $t$ rounds of the history.
The integrals are Lebesgue integrals of extended nonnegative reals, so they need no
integrability hypothesis.

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2, Section 7.4, where such a product bounds the
  estimation error of a finite class.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.MachineLearning.DecisionMaking

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

/-- **A product of factors of mean at most one has mean at most one.** Let $M$ be a model, $p$ a
learner and, for each round $t$, let $g_t$ be a nonnegative factor read from the history of the
first $t$ rounds and from the decision and the outcome of round $t$, measurable in the three
together. Suppose that after every history of $t$ rounds

$$
\mathbb E_{\pi \sim p_t}\,\mathbb E_{z \sim M(\pi)}\big[g_t\big] \le 1 .
$$

Then for every number $T$ of rounds the law of the history gives

$$
\mathbb E\Big[\prod_{t < T} g_t\Big] \le 1 ,
$$

each factor being read at the first $t$ rounds of the history and at the decision and the
outcome of round $t$.

Source: derived here, the induction behind the exponential moment of sequential estimation. -/
theorem lintegral_prod_le_one (M : Model D O) (p : Learner D O)
    (g : (t : ℕ) → History D O t → D → (ℝ × O) → ℝ≥0∞)
    (hg : ∀ t, Measurable fun q : (History D O t × D) × (ℝ × O) ↦ g t q.1.1 q.1.2 q.2)
    (hone : ∀ (t : ℕ) (h : History D O t),
      ∫⁻ π, ∫⁻ z, g t h π z ∂(M.kernel π) ∂(p.kernel t h) ≤ 1) (T : ℕ) :
    ∫⁻ h, ∏ t : Fin T, g t (fun i ↦ h (Fin.castLE t.isLt.le i)) (h t).1 (h t).2
      ∂(historyLaw M p T) ≤ 1 := by
  induction T with
  | zero =>
    simp [historyLaw]
  | succ T ih =>
    have hsnoc := measurable_snoc (D := D) (O := O) T
    have hpre : ∀ (h : History D O T) (π : D) (z : ℝ × O) (t : Fin T) (i : Fin t),
        (Fin.snoc h (π, z) : History D O (T + 1))
            (Fin.castLE (Fin.castSucc t).isLt.le i) = h (Fin.castLE t.isLt.le i) := by
      intro h π z t i
      have hcast : (Fin.castLE (Fin.castSucc t).isLt.le i : Fin (T + 1)) =
          Fin.castSucc (Fin.castLE t.isLt.le i) := by
        apply Fin.ext
        simp
      rw [hcast, Fin.snoc_castSucc]
    have hlast : ∀ (h : History D O T) (π : D) (z : ℝ × O),
        (fun i ↦ (Fin.snoc h (π, z) : History D O (T + 1))
          (Fin.castLE (Fin.last T).isLt.le i)) = h := by
      intro h π z
      funext i
      have hcast : (Fin.castLE (Fin.last T).isLt.le i : Fin (T + 1)) = Fin.castSucc i := by
        apply Fin.ext
        simp
      rw [hcast, Fin.snoc_castSucc]
    have hfac : ∀ (h : History D O T) (π : D) (z : ℝ × O),
        (∏ t : Fin (T + 1), g t (fun i ↦ (Fin.snoc h (π, z) : History D O (T + 1))
            (Fin.castLE t.isLt.le i)) ((Fin.snoc h (π, z) : History D O (T + 1)) t).1
            ((Fin.snoc h (π, z) : History D O (T + 1)) t).2) =
          (∏ t : Fin T, g t (fun i ↦ h (Fin.castLE t.isLt.le i)) (h t).1 (h t).2) *
            g T h π z := by
      intro h π z
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine prod_congr rfl fun t _ ↦ ?_
        have h1 : (fun i ↦ (Fin.snoc h (π, z) : History D O (T + 1))
            (Fin.castLE (Fin.castSucc t).isLt.le i)) = fun i ↦ h (Fin.castLE t.isLt.le i) := by
          funext i
          exact hpre h π z t i
        rw [h1, Fin.snoc_castSucc]
        rfl
      · rw [hlast h π z, Fin.snoc_last]
        rfl
    -- the integrand of the next round, as a function of the history, the decision and the outcome
    have hGmeas : ∀ (t : ℕ), Measurable fun h : History D O t ↦
        ∏ s : Fin t, g s (fun i ↦ h (Fin.castLE s.isLt.le i)) (h s).1 (h s).2 := by
      intro t
      refine Finset.measurable_prod _ fun s _ ↦ ?_
      have hmap : Measurable fun h : History D O t ↦
          (((fun i ↦ h (Fin.castLE s.isLt.le i) : History D O s), (h s).1), (h s).2) := by
        refine ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply _).prodMk
          ((measurable_pi_apply s).fst)).prodMk ((measurable_pi_apply s).snd)
      exact (hg s).comp hmap
    have hFmeas : Measurable fun h : History D O (T + 1) ↦
        ∏ t : Fin (T + 1), g t (fun i ↦ h (Fin.castLE t.isLt.le i)) (h t).1 (h t).2 :=
      hGmeas (T + 1)
    have hcomp : Measurable fun q : (History D O T × D) × (ℝ × O) ↦
        (∏ t : Fin T, g t (fun i ↦ q.1.1 (Fin.castLE t.isLt.le i)) (q.1.1 t).1 (q.1.1 t).2) *
          g T q.1.1 q.1.2 q.2 :=
      ((hGmeas T).comp (measurable_fst.comp measurable_fst)).mul (hg T)
    have hinner : Measurable fun q : History D O T × D ↦
        ∫⁻ z, (∏ t : Fin T, g t (fun i ↦ q.1 (Fin.castLE t.isLt.le i)) (q.1 t).1 (q.1 t).2) *
          g T q.1 q.2 z ∂(Kernel.prodMkLeft (History D O T) M.kernel q) :=
      hcomp.lintegral_kernel_prod_right'
    have hsnocF : Measurable fun a : (History D O T × D) × (ℝ × O) ↦
        ∏ t : Fin (T + 1), g t (fun i ↦ (Fin.snoc a.1.1 (a.1.2, a.2) : History D O (T + 1))
            (Fin.castLE t.isLt.le i))
          ((Fin.snoc a.1.1 (a.1.2, a.2) : History D O (T + 1)) t).1
          ((Fin.snoc a.1.1 (a.1.2, a.2) : History D O (T + 1)) t).2 :=
      hFmeas.comp hsnoc
    have hrw : ∀ a : (History D O T × D) × (ℝ × O),
        (∏ t : Fin (T + 1), g t (fun i ↦ (Fin.snoc a.1.1 (a.1.2, a.2) : History D O (T + 1))
            (Fin.castLE t.isLt.le i))
          ((Fin.snoc a.1.1 (a.1.2, a.2) : History D O (T + 1)) t).1
          ((Fin.snoc a.1.1 (a.1.2, a.2) : History D O (T + 1)) t).2) =
          (∏ t : Fin T, g t (fun i ↦ a.1.1 (Fin.castLE t.isLt.le i)) (a.1.1 t).1 (a.1.1 t).2) *
            g T a.1.1 a.1.2 a.2 := fun a ↦ hfac a.1.1 a.1.2 a.2
    rw [historyLaw, lintegral_map hFmeas hsnoc, lintegral_congr hrw,
      Measure.lintegral_compProd hcomp, Measure.lintegral_compProd hinner]
    refine le_trans (lintegral_mono fun h ↦ ?_) ih
    have hmeas_z : ∀ π : D, Measurable fun z ↦ g T h π z := fun π ↦ by
      have := (hg T).comp (((measurable_const (a := h)).prodMk
        (measurable_const (a := π))).prodMk measurable_id)
      exact this
    have hmeas_π : Measurable fun π ↦ ∫⁻ z, g T h π z ∂(M.kernel π) := by
      have hpair : Measurable fun q : D × (ℝ × O) ↦ g T h q.1 q.2 :=
        (hg T).comp (((measurable_const (a := h)).prodMk measurable_fst).prodMk measurable_snd)
      exact hpair.lintegral_kernel_prod_right'
    calc ∫⁻ π, ∫⁻ z, (∏ t : Fin T, g t (fun i ↦ h (Fin.castLE t.isLt.le i)) (h t).1 (h t).2) *
            g T h π z ∂(Kernel.prodMkLeft (History D O T) M.kernel (h, π)) ∂(p.kernel T h)
        = (∏ t : Fin T, g t (fun i ↦ h (Fin.castLE t.isLt.le i)) (h t).1 (h t).2) *
            ∫⁻ π, ∫⁻ z, g T h π z ∂(M.kernel π) ∂(p.kernel T h) := by
          rw [← lintegral_const_mul _ hmeas_π]
          refine lintegral_congr fun π ↦ ?_
          rw [Kernel.prodMkLeft_apply, ← lintegral_const_mul _ (hmeas_z π)]
      _ ≤ (∏ t : Fin T, g t (fun i ↦ h (Fin.castLE t.isLt.le i)) (h t).1 (h t).2) * 1 :=
          by gcongr; exact hone T h
      _ = ∏ t : Fin T, g t (fun i ↦ h (Fin.castLE t.isLt.le i)) (h t).1 (h t).2 := mul_one _

end Cslib.MachineLearning.DecisionMaking
