/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.Process.Basic

/-! # Brownian motion started at a point of Euclidean space -/

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A Brownian motion in positive dimension `d` started at `x`. The coordinate processes are
independent on arbitrary finite observation sets. Each starts at the specified coordinate
almost surely, has independent centred normal increments of variance the elapsed time and
has almost surely continuous paths.

Source: P. Mörters and Y. Peres, *Brownian Motion*, Cambridge Series in Statistical and
Probabilistic Mathematics 30, Cambridge University Press (2010), Definition 2.1 (p. 36),
with linear Brownian motion as in Definition 1.1 (p. 7) and independence of processes as
defined on p. 37.

Source: [R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press
(2019), Section 7.1, the paragraph on multidimensional Brownian motion][durrett2019probability]. -/
@[expose] public def IsBrownianVector (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop :=
  0 < d ∧ (∀ (I : Finset (Fin d)) (T : I → Finset ℝ≥0),
    iIndepFun (fun i ω (t : T i) ↦ B t ω i) P) ∧
  ∀ i : Fin d, (∀ᵐ ω ∂P, B 0 ω i = x i) ∧
    HasIndepIncrements (fun t ω ↦ B t ω i) P ∧
    (∀ t h : ℝ≥0, 0 < h → HasLaw (fun ω ↦ B (t + h) ω i - B t ω i) (gaussianReal 0 h) P) ∧
    ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω i)

/-- In positive dimension the finite observation tests for Brownian motion started at `x`
are equivalent to independence of the full coordinate processes and the standard real
Brownian property for each coordinate after subtracting its starting value. -/
public theorem isBrownianVector_iff [NeZero d] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {P : Measure Ω} :
    IsBrownianVector B x P ↔ iIndepFun (fun i ω t ↦ B t ω i) P ∧
      ∀ i, IsBrownianReal (fun t ω ↦ B t ω i - x i) P := by
  rw [IsBrownianVector, and_iff_right (NeZero.pos d)]
  constructor
  · rintro ⟨hind, h⟩
    have hb (i : Fin d) : IsBrownianReal (fun t ω ↦ B t ω i - x i) P := by
      obtain ⟨h₀, hi, hl, hc⟩ := h i
      refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t ↦ ?_) ?_,
        hc.mono fun _ hω ↦ hω.sub continuous_const⟩
      · rcases eq_or_ne t 0 with rfl | ht
        · have := (hl 0 1 zero_lt_one).isProbabilityMeasure
          rw [gaussianReal_zero_var]
          exact hasLaw_dirac_of_ae_eq (h₀.mono fun _ hω ↦ sub_eq_zero.mpr hω)
        apply (hl 0 t (pos_of_ne_zero ht)).congr
        filter_upwards [h₀] with ω hω using by simp [hω]
      · intro n t ht
        simpa only [sub_sub_sub_cancel_right] using hi n t ht
    refine ⟨iIndepFun.iIndepFun_process₀ (X := fun i t ω ↦ B t ω i) ?_ hind, hb⟩
    intro i t
    simpa using ((hb i).aemeasurable t).add_const (x i)
  · rintro ⟨hind, h⟩
    refine ⟨fun I T ↦ (hind.restrict I).comp (fun i f (t : T i) ↦ f t)
      (fun i ↦ Measurable.of_eval fun t ↦ measurable_pi_apply _), fun i ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [sub_eq_zero] using (h i).eval_zero_ae_eq_zero
    · intro n t ht
      simpa only [sub_sub_sub_cancel_right] using (h i).hasIndepIncrements n t ht
    · intro t u _
      have hd : nnDist (t + u).val t.val = u := by
        apply NNReal.eq
        rw [coe_nnDist, Real.dist_eq]
        change |(t : ℝ) + (u : ℝ) - (t : ℝ)| = (u : ℝ)
        rw [add_sub_cancel_left]
        exact abs_of_nonneg u.2
      simpa only [Pi.sub_def, sub_sub_sub_cancel_right, hd] using (h i).hasLaw_sub (t + u) t
    · filter_upwards [(h i).cont] with ω hω
      simpa only [Pi.add_def, sub_add_cancel] using hω.add (continuous_const (y := x i))

end ProbabilityTheory
