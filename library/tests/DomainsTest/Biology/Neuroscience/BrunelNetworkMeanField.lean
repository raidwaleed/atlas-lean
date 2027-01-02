/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.BrunelNetworkMeanField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Checks for Brunel's model A and its delayed mean-field system

The threshold rate is positive; the noise is positive when the external rate is (the page's
remark); a constant rate gives the refractory fraction $\nu_0 \tau_{rp}$ and constant drift and
noise; a quiet network, with no external events, no spikes and depolarizations decaying from
below the threshold, follows the dynamics of model A; and so does a small network in which one
neuron spikes once and, with no refractory period, is reset at once. -/

open MeasureTheory Set
open Domains.Biology.Neuroscience.BrunelNetworkMeanField

namespace DomainsTest.Biology.Neuroscience.BrunelNetworkMeanField

-- The threshold rate `θ / (C_E J τ)` is positive.
example (p : ModelAParams) : 0 < thresholdRate p := by
  have hθ := p.θ_pos
  have hJ := p.J_pos
  have hτ := p.τ_pos
  have hCE : (0 : ℝ) < p.CE := by exact_mod_cast p.CE_pos
  unfold thresholdRate
  positivity

-- With a positive external rate the input variance is positive at every time.
example (p : ModelAParams) (hext : 0 < p.νext) (ν : PopulationRate) (t : ℝ) :
    0 < inputVariance p ν t := by
  have hJ := p.J_pos
  have hτ := p.τ_pos
  have hCE : (0 : ℝ) < p.CE := by exact_mod_cast p.CE_pos
  have hγ : 0 ≤ inhibitoryRatio p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : 0 ≤ (1 + inhibitoryRatio p * p.g ^ 2) * ν.toFun (t - p.D) :=
    mul_nonneg (by positivity) (ν.nonneg _)
  unfold inputVariance
  exact mul_pos (by positivity) (by linarith)

-- A constant rate `ν₀` gives the refractory fraction `ν₀ τ_rp`.
example (p : ModelAParams) (ν₀ : ℝ) (hν₀ : 0 ≤ ν₀) (t : ℝ) :
    refractoryFraction p ⟨fun _ => ν₀, fun _ => hν₀, locallyIntegrable_const ν₀⟩ t =
      ν₀ * p.τrp := by
  simp only [refractoryFraction, intervalIntegral.integral_const, smul_eq_mul]
  ring

-- An asynchronous solution has constant drift and noise.
example (p : ModelAParams) (ν : PopulationRate) (P : ℝ → ℝ → ℝ)
    (h : IsAsynchronousSolution p ν P) (t t' : ℝ) :
    meanInput p ν t = meanInput p ν t' ∧ inputVariance p ν t = inputVariance p ν t' := by
  obtain ⟨-, r, hr⟩ := h
  simp only [meanInput, inputVariance, hr, and_self]

-- A quiet network follows the dynamics of model A: no external events, no spikes, and
-- depolarizations `V₀ i e^{-t/τ}` decaying from initial values below the threshold.
example (p : ModelAParams) (c : Connectivity p) (V₀ : Neuron p → ℝ) (hV₀ : ∀ i, V₀ i < p.θ) :
    IsModelATrajectory p c (fun _ _ => ∅) (fun _ => ∅)
      (fun i t => V₀ i * Real.exp (-t / p.τ)) := by
  have hτ := p.τ_pos
  have hθ := p.θ_pos
  have hinput : ∀ i a u, filteredInput p c (fun _ _ => ∅) (fun _ => ∅) i a u = 0 := by
    intro i a u
    simp [filteredInput]
  refine ⟨fun i => by simpa using hV₀ i, fun _ => empty_subset _, fun _ _ => by simp,
    fun _ _ => empty_subset _, fun _ _ _ => by simp, fun _ s hs => absurd hs (notMem_empty s),
    fun i => ⟨fun u hu _ => ?_, fun s hs => absurd hs (notMem_empty s)⟩,
    fun _ s hs => absurd hs (notMem_empty s)⟩
  simp only [hinput, add_zero, neg_zero, zero_div, Real.exp_zero, mul_one, and_true]
  have hexp : Real.exp (-u / p.τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)
  rcases le_or_gt (V₀ i) 0 with h | h
  · nlinarith [Real.exp_pos (-u / p.τ)]
  · nlinarith [Real.exp_pos (-u / p.τ), hV₀ i]

/-! A spiking witness: two excitatory neurons and one inhibitory neuron, every neuron connected to
both excitatory neurons and to the inhibitory one, $\theta = 1$, $V_r = 0$, no refractory period,
unit delay and $J = 1/2$. The first excitatory neuron receives one external event on each of its
two external synapses at time $1$; both arrive at time $2$ and carry it to the threshold, so it
spikes at time $2$ and is reset to $0$. Its spike reaches every neuron at time $3$ with efficacy
$1/2$, below the threshold, and no other neuron spikes. -/

private noncomputable abbrev pW : ModelAParams where
  NE := 2
  NI := 1
  CE := 2
  CI := 1
  ε := 1
  τ := 1
  θ := 1
  Vr := 0
  τrp := 0
  D := 1
  J := 1 / 2
  g := 0
  νext := 0
  NE_pos := by norm_num
  NI_pos := by norm_num
  ε_pos := by norm_num
  ε_le_one := le_rfl
  CE_eq := by norm_num
  CI_eq := by norm_num
  CE_pos := by norm_num
  CI_pos := by norm_num
  τ_pos := by norm_num
  θ_pos := by norm_num
  Vr_lt_θ := by norm_num
  τrp_nonneg := le_rfl
  D_pos := by norm_num
  J_pos := by norm_num
  g_nonneg := le_rfl
  νext_nonneg := le_rfl

private noncomputable def cW : Connectivity pW := fun _ => (![0, 1], ![0])

private noncomputable def EW : Neuron pW → Fin pW.CE → Set ℝ :=
  fun i _ => if i = Sum.inl 0 then {1} else ∅

private noncomputable def SW : Neuron pW → Set ℝ := fun i => if i = Sum.inl 0 then {2} else ∅

private noncomputable def VW : Neuron pW → ℝ → ℝ :=
  fun _ u => if u < 3 then 0 else 1 / 2 * Real.exp (-(u - 3))

private lemma finsum_singleton_inter (c : ℝ) (s : Set ℝ) [Decidable (c ∈ s)] (f : ℝ → ℝ) :
    ∑ᶠ t ∈ ({c} : Set ℝ) ∩ s, f t = if c ∈ s then f c else 0 := by
  split_ifs with h
  · rw [singleton_inter_of_mem h, finsum_mem_singleton]
  · rw [singleton_inter_eq_empty.mpr h, finsum_mem_empty]

private lemma filteredInput_W (i : Neuron pW) (a u : ℝ) :
    filteredInput pW cW EW SW i a u =
      (if (2 : ℝ) ∈ Ioc (a - 1) (u - 1) then 1 / 2 * Real.exp (-(u - 3)) else 0) +
        if i = Sum.inl 0 ∧ (1 : ℝ) ∈ Ioc (a - 1) (u - 1) then Real.exp (-(u - 2)) else 0 := by
  rcases i with i | i <;> fin_cases i <;>
    simp (config := {decide := true}) only [filteredInput, cW, SW, EW, Fin.sum_univ_two,
      Fin.sum_univ_one, Sum.inl.injEq, reduceCtorEq, ite_true, ite_false, empty_inter,
      finsum_mem_empty, finsum_singleton_inter, true_and, false_and, Fin.isValue] <;>
    split_ifs <;> simp <;> ring_nf

private lemma filteredInput_W_lt (i : Neuron pW) {u : ℝ} (hu : u < 2) :
    filteredInput pW cW EW SW i 0 u = 0 := by
  rw [filteredInput_W, ite_eq_right (fun h => by rw [mem_Ioc] at h; linarith [h.2]),
    ite_eq_right (fun h => by rw [mem_Ioc] at h; linarith [h.2.2]), add_zero]

private lemma filteredInput_W_other (i : Neuron pW) (hi : i ≠ Sum.inl 0) (u : ℝ) :
    filteredInput pW cW EW SW i 0 u = if u < 3 then 0 else 1 / 2 * Real.exp (-(u - 3)) := by
  rw [filteredInput_W, ite_eq_right
    (show ¬(i = Sum.inl 0 ∧ (1 : ℝ) ∈ Ioc (0 - 1) (u - 1)) from fun h => hi h.1), add_zero]
  by_cases h3 : u < 3
  · rw [ite_eq_right (fun h => by rw [mem_Ioc] at h; linarith [h.2]), ite_eq_left h3]
  · rw [ite_eq_left (by rw [mem_Ioc]; constructor <;> linarith), ite_eq_right h3]

private lemma filteredInput_W_spike : filteredInput pW cW EW SW (Sum.inl 0) 0 2 = 1 := by
  rw [filteredInput_W, ite_eq_right (fun h => by rw [mem_Ioc] at h; linarith [h.2]),
    ite_eq_left ⟨rfl, by rw [mem_Ioc]; constructor <;> norm_num⟩]
  norm_num

private lemma filteredInput_W_reset (u : ℝ) :
    filteredInput pW cW EW SW (Sum.inl 0) 2 u =
      if u < 3 then 0 else 1 / 2 * Real.exp (-(u - 3)) := by
  rw [filteredInput_W, ite_eq_right (show ¬((Sum.inl 0 : Neuron pW) = Sum.inl 0 ∧
    (1 : ℝ) ∈ Ioc (2 - 1) (u - 1)) from fun h => by rw [mem_Ioc] at h; linarith [h.2.1]), add_zero]
  by_cases h3 : u < 3
  · rw [ite_eq_right (fun h => by rw [mem_Ioc] at h; linarith [h.2]), ite_eq_left h3]
  · rw [ite_eq_left (by rw [mem_Ioc]; constructor <;> linarith), ite_eq_right h3]

private lemma bound_W (u : ℝ) : (if u < 3 then (0 : ℝ) else 1 / 2 * Real.exp (-(u - 3))) < 1 := by
  split_ifs with h
  · norm_num
  · have : Real.exp (-(u - 3)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith

-- The witness follows the dynamics of model A, with a spike and an immediate reset.
example : IsModelATrajectory pW cW EW SW VW := by
  have hθ : pW.θ = 1 := rfl
  have hVr : pW.Vr = 0 := rfl
  have hrp : pW.τrp = 0 := rfl
  have hV0 : ∀ i, VW i 0 = 0 := fun i => by simp [VW]
  refine ⟨fun i => by rw [hV0, hθ]; norm_num, fun i x hx => ?_, fun i T => ?_,
    fun i k x hx => ?_, fun i k T => ?_, fun i s hs s' hs' hss' => ?_,
    fun i => ⟨fun u hu hS => ?_, fun s hs _ => ?_⟩, fun i s hs => ?_⟩
  · simp only [SW] at hx
    split_ifs at hx
    · rw [mem_singleton_iff.mp hx]; simp
    · exact absurd hx (notMem_empty x)
  · simp only [SW]
    split_ifs
    · exact (finite_singleton _).inter_of_left _
    · simp
  · simp only [EW] at hx
    split_ifs at hx
    · rw [mem_singleton_iff.mp hx]; simp
    · exact absurd hx (notMem_empty x)
  · simp only [EW]
    split_ifs
    · exact (finite_singleton _).inter_of_left _
    · simp
  · simp only [SW] at hs hs'
    split_ifs at hs hs'
    · rw [mem_singleton_iff.mp hs, mem_singleton_iff.mp hs'] at hss'
      exact absurd hss' (lt_irrefl _)
    · exact absurd hs (notMem_empty s)
  · -- before the first spike
    rw [hV0, zero_mul, zero_add, hθ]
    by_cases hi : i = Sum.inl 0
    · subst hi
      have hu2 : u < 2 := hS 2 (by simp [SW])
      rw [filteredInput_W_lt _ hu2]
      simp only [VW, ite_eq_left (by linarith : u < 3)]
      norm_num
    · rw [filteredInput_W_other i hi u]
      exact ⟨bound_W u, rfl⟩
  · -- the first spike reaches the threshold
    by_cases hi : i = Sum.inl 0
    · subst hi
      have hs2 : s = 2 := by simpa [SW] using hs
      subst hs2
      rw [hV0, zero_mul, zero_add, filteredInput_W_spike, hθ]
    · simp [SW, hi] at hs
  · -- after the spike and the immediate reset
    by_cases hi : i = Sum.inl 0
    · subst hi
      have hs2 : s = 2 := by simpa [SW] using hs
      subst hs2
      refine ⟨fun u hu _ => ?_, fun s' hs' hss' _ => ?_⟩
      · rw [hrp, add_zero] at hu ⊢
        rw [hVr, zero_mul, zero_add, filteredInput_W_reset u, hθ]
        exact ⟨bound_W u, rfl⟩
      · have : s' = 2 := by simpa [SW] using hs'
        linarith
    · simp [SW, hi] at hs

end DomainsTest.Biology.Neuroscience.BrunelNetworkMeanField
