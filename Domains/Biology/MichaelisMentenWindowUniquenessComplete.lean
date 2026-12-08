/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.MichaelisMenten.QSSAContract

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniqueness of Michaelis–Menten solutions on a time window -/

@[expose] public section

namespace WantedExt.Biology.MichaelisMentenWindowUniquenessWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- Two Michaelis–Menten window solutions with the same total enzyme and initial substrate
and complex agree throughout the closed window `[0, t₁]`, including `t₁ = 0`. Rates, total
enzyme and initial concentrations are arbitrary real numbers.

Sources: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies
in Mathematics 140, American Mathematical Society (2012), Theorem 2.2 and the opening uniqueness
argument of Section 2.6, pp. 38 and 50–51 in the author's preliminary version,
https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf.
Model: J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady state
approximation of the Michaelis–Menten reaction mechanism at low enzyme concentrations",
Nonlinear Analysis: Real World Applications 78 (2024), 104088,
https://doi.org/10.1016/j.nonrwa.2024.104088; arXiv:2305.12602v2, Section 1, Eq. (1). -/
public theorem eq_of_initial (k₁ kb k₂ e₀ t₁ : ℝ) (ht₁ : 0 ≤ t₁)
    (s c s' c' : ℝ → ℝ)
    (h : IsSolutionOn k₁ kb k₂ e₀ t₁ s c)
    (h' : IsSolutionOn k₁ kb k₂ e₀ t₁ s' c')
    (hs : s 0 = s' 0) (hc : c 0 = c' 0) :
    ∀ t ∈ Set.Icc 0 t₁, s t = s' t ∧ c t = c' t := by
  have hc_cont : ContinuousOn c (Set.Icc 0 t₁) := fun t ht =>
    (h.hasDerivAt_complex t ht).continuousAt.continuousWithinAt
  have hs'_cont : ContinuousOn s' (Set.Icc 0 t₁) := fun t ht =>
    (h'.hasDerivAt_substrate t ht).continuousAt.continuousWithinAt
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  obtain ⟨Ms', hMs'⟩ := isCompact_Icc.exists_bound_of_continuousOn hs'_cont
  let M : ℝ := max (max Mc Ms') 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMc_le : ∀ t ∈ Set.Icc 0 t₁, |c t| ≤ M := fun t ht =>
    le_trans (by simpa [Real.norm_eq_abs] using hMc t ht)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMs'_le : ∀ t ∈ Set.Icc 0 t₁, |s' t| ≤ M := fun t ht =>
    le_trans (by simpa [Real.norm_eq_abs] using hMs' t ht)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  let L : ℝ := |k₁| * (|e₀| + M) + |k₁| * M + |kb| + |k₂|
  have hL0 : 0 ≤ L := by positivity
  let K : ℝ := 4 * L
  let u : ℝ → ℝ := fun t => s t - s' t
  let v : ℝ → ℝ := fun t => c t - c' t
  let E : ℝ → ℝ := fun t => (u t) ^ 2 + (v t) ^ 2
  let g : ℝ → ℝ := fun t => E t * Real.exp (-K * t)
  have hg_deriv : ∀ t ∈ Set.Icc 0 t₁,
      ∃ g', HasDerivAt g g' t ∧ g' ≤ 0 := by
    intro t ht
    have hu : HasDerivAt u
        (substrateRate k₁ kb (s t) (c t) (e₀ - c t) -
          substrateRate k₁ kb (s' t) (c' t) (e₀ - c' t)) t :=
      (h.hasDerivAt_substrate t ht).sub (h'.hasDerivAt_substrate t ht)
    have hv : HasDerivAt v
        (complexRate k₁ kb k₂ (s t) (c t) (e₀ - c t) -
          complexRate k₁ kb k₂ (s' t) (c' t) (e₀ - c' t)) t :=
      (h.hasDerivAt_complex t ht).sub (h'.hasDerivAt_complex t ht)
    set du := substrateRate k₁ kb (s t) (c t) (e₀ - c t) -
      substrateRate k₁ kb (s' t) (c' t) (e₀ - c' t)
    set dv := complexRate k₁ kb k₂ (s t) (c t) (e₀ - c t) -
      complexRate k₁ kb k₂ (s' t) (c' t) (e₀ - c' t)
    have hdu_eq : du = (-k₁ * (e₀ - c t)) * u t + (k₁ * s' t + kb) * v t := by
      dsimp [du, u, v, substrateRate]
      ring
    have hdv_eq : dv = (k₁ * (e₀ - c t)) * u t - (k₁ * s' t + kb + k₂) * v t := by
      dsimp [dv, u, v, complexRate]
      ring
    have hcoef1 : |k₁ * (e₀ - c t)| ≤ L := by
      rw [abs_mul]
      have h1 : |e₀ - c t| ≤ |e₀| + M := by
        linarith [abs_sub e₀ (c t), hMc_le t ht]
      have h2 : |k₁| * |e₀ - c t| ≤ |k₁| * (|e₀| + M) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg k₁)
      have h3 : 0 ≤ |k₁| * M + |kb| + |k₂| := by positivity
      dsimp [L]
      linarith
    have hcoef2 : |k₁ * s' t + kb| ≤ L := by
      have hmul : |k₁| * |s' t| ≤ |k₁| * M :=
        mul_le_mul_of_nonneg_left (hMs'_le t ht) (abs_nonneg k₁)
      have h1 : |k₁ * s' t + kb| ≤ |k₁| * M + |kb| := by
        calc |k₁ * s' t + kb| ≤ |k₁ * s' t| + |kb| := abs_add_le _ _
          _ = |k₁| * |s' t| + |kb| := by rw [abs_mul]
          _ ≤ |k₁| * M + |kb| := by linarith
      have h2 : 0 ≤ |k₁| * (|e₀| + M) := by positivity
      have h3 : 0 ≤ |k₂| := abs_nonneg k₂
      dsimp [L]
      linarith
    have hcoef3 : |k₁ * s' t + kb + k₂| ≤ L := by
      have hmul : |k₁| * |s' t| ≤ |k₁| * M :=
        mul_le_mul_of_nonneg_left (hMs'_le t ht) (abs_nonneg k₁)
      have h1 : |k₁ * s' t + kb + k₂| ≤ |k₁| * M + |kb| + |k₂| := by
        calc |k₁ * s' t + kb + k₂| ≤ |k₁ * s' t + kb| + |k₂| := abs_add_le _ _
          _ ≤ |k₁ * s' t| + |kb| + |k₂| := by linarith [abs_add_le (k₁ * s' t) kb]
          _ = |k₁| * |s' t| + |kb| + |k₂| := by rw [abs_mul]
          _ ≤ |k₁| * M + |kb| + |k₂| := by linarith
      have h2 : 0 ≤ |k₁| * (|e₀| + M) := by positivity
      dsimp [L]
      linarith
    have hdu_bd : |du| ≤ L * (|u t| + |v t|) := by
      rw [hdu_eq]
      calc |(-k₁ * (e₀ - c t)) * u t + (k₁ * s' t + kb) * v t|
          ≤ |(-k₁ * (e₀ - c t)) * u t| + |(k₁ * s' t + kb) * v t| := abs_add_le _ _
        _ = |k₁ * (e₀ - c t)| * |u t| + |k₁ * s' t + kb| * |v t| := by
            simp only [abs_mul, abs_neg]
        _ ≤ L * |u t| + L * |v t| :=
            add_le_add (mul_le_mul_of_nonneg_right hcoef1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hcoef2 (abs_nonneg _))
        _ = L * (|u t| + |v t|) := by ring
    have hdv_bd : |dv| ≤ L * (|u t| + |v t|) := by
      rw [hdv_eq]
      calc |(k₁ * (e₀ - c t)) * u t - (k₁ * s' t + kb + k₂) * v t|
          ≤ |(k₁ * (e₀ - c t)) * u t| + |(k₁ * s' t + kb + k₂) * v t| := abs_sub _ _
        _ = |k₁ * (e₀ - c t)| * |u t| + |k₁ * s' t + kb + k₂| * |v t| := by
            simp only [abs_mul]
        _ ≤ L * |u t| + L * |v t| :=
            add_le_add (mul_le_mul_of_nonneg_right hcoef1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hcoef3 (abs_nonneg _))
        _ = L * (|u t| + |v t|) := by ring
    have hE : HasDerivAt E (2 * u t * du + 2 * v t * dv) t := by
      have hu2 : HasDerivAt (fun x => (u x) ^ 2) (2 * u t * du) t := by
        have hsq : (fun x => (u x) ^ 2) = fun x => u x * u x := by funext x; ring
        rw [hsq]
        convert hu.mul hu using 1
        ring
      have hv2 : HasDerivAt (fun x => (v x) ^ 2) (2 * v t * dv) t := by
        have hsq : (fun x => (v x) ^ 2) = fun x => v x * v x := by funext x; ring
        rw [hsq]
        convert hv.mul hv using 1
        ring
      exact hu2.add hv2
    have hexp : HasDerivAt (fun x => Real.exp (-K * x)) (-K * Real.exp (-K * t)) t := by
      have hlin : HasDerivAt (fun x => -K * x) (-K) t := by
        simpa using (hasDerivAt_id t).const_mul (-K)
      simpa [mul_comm] using hlin.exp
    refine ⟨(2 * u t * du + 2 * v t * dv - K * E t) * Real.exp (-K * t), ?_, ?_⟩
    · convert hE.mul hexp using 1
      ring
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt (Real.exp_pos _))
      have h1 : 2 * u t * du + 2 * v t * dv ≤ 2 * (|u t| * |du| + |v t| * |dv|) := by
        have ha : u t * du ≤ |u t| * |du| := by rw [← abs_mul]; exact le_abs_self _
        have hb : v t * dv ≤ |v t| * |dv| := by rw [← abs_mul]; exact le_abs_self _
        linarith
      have h2 : |u t| * |du| + |v t| * |dv| ≤ L * (|u t| + |v t|) ^ 2 := by
        have ha := mul_le_mul_of_nonneg_left hdu_bd (abs_nonneg (u t))
        have hb := mul_le_mul_of_nonneg_left hdv_bd (abs_nonneg (v t))
        nlinarith
      have h3 : (|u t| + |v t|) ^ 2 ≤ 2 * E t := by
        have : 0 ≤ (|u t| - |v t|) ^ 2 := sq_nonneg _
        dsimp [E]
        nlinarith [sq_abs (u t), sq_abs (v t)]
      dsimp [K]
      nlinarith
  have hg_anti : AntitoneOn g (Set.Icc 0 t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
      (fun t ht => by
        obtain ⟨g', hg', _⟩ := hg_deriv t ht
        exact hg'.continuousAt.continuousWithinAt)
      (fun t ht => by
        obtain ⟨g', hg', _⟩ := hg_deriv t (interior_subset ht)
        exact hg'.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨g', hg', hle⟩ := hg_deriv t (interior_subset ht)
        rw [hg'.deriv]
        exact hle)
  intro t ht
  have hg_le : g t ≤ g 0 := hg_anti ⟨le_rfl, ht₁⟩ ht ht.1
  have hg0 : g 0 = 0 := by
    simp [g, E, u, v, hs, hc]
  rw [hg0] at hg_le
  have hE_nonneg : 0 ≤ E t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE_le : E t ≤ 0 := by
    have hpos : 0 < Real.exp (-K * t) := Real.exp_pos _
    nlinarith
  have hE0 : (u t) ^ 2 + (v t) ^ 2 = 0 := le_antisymm hE_le hE_nonneg
  have hu0 : u t = 0 := by nlinarith [sq_nonneg (u t), sq_nonneg (v t)]
  have hv0 : v t = 0 := by nlinarith [sq_nonneg (u t), sq_nonneg (v t)]
  exact ⟨sub_eq_zero.mp hu0, sub_eq_zero.mp hv0⟩

end WantedExt.Biology.MichaelisMentenWindowUniquenessWanted
