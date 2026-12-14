/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CurrentFluctuationBoundComplete

/-!
# Tests for current fluctuation bounds and thermodynamic uncertainty relation

Tests all three theorems (`meanCurrent_mul_force`, `generalizedRate_le`, `uncertainty_relation`)
on a concrete nonzero 3-state biased ring with forward rate $2$, backward rate $1$, uniform
stationary law $\pi = (1/3, 1/3, 1/3)$, edge current $j^\pi(0, 1) = 1/3$, and total entropy
production rate $\Sigma^\pi = \ln 2 > 0$, plus a genuine negative boundary test dropping only
the nonzero-mean-current hypothesis $j_d^\pi \ne 0$ (using a nonzero canceling weight
$d(0, 1) = d(0, 2) = 1$ on the same valid `Setting`), where $x = 1$ is infeasible and
`generalizedRate r d 1 = ⊤`.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.CurrentFluctuationBoundComplete

open Finset Filter Topology
open scoped ENNReal
open WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

/-- Transition rates of a 3-state biased ring: forward rate `2` along `0 → 1 → 2 → 0` and
backward rate `1` along `0 ← 1 ← 2 ← 0`. -/
def ringRates (y z : Fin 3) : ℝ :=
  if (y = 0 ∧ z = 1) ∨ (y = 1 ∧ z = 2) ∨ (y = 2 ∧ z = 0) then 2
  else if (y = 1 ∧ z = 0) ∨ (y = 2 ∧ z = 1) ∨ (y = 0 ∧ z = 2) then 1
  else 0

/-- Uniform stationary distribution $\pi \equiv 1/3$ on the 3-state ring. -/
noncomputable def ringPi (_ : Fin 3) : ℝ := 1 / 3

/-- Single-edge weight selecting edge `(0, 1)`. -/
def edgeWeight (y z : Fin 3) : ℝ := if y = 0 ∧ z = 1 then 1 else 0

/-- Nonzero canceling weight `d(0, 1) = d(0, 2) = 1` with `j_d^π = 0`. -/
def cancelWeight (y z : Fin 3) : ℝ := if (y = 0 ∧ z = 1) ∨ (y = 0 ∧ z = 2) then 1 else 0

private lemma ring_edges :
    edges ringRates = {(0, 1), (0, 2), (1, 2)} := by
  ext ⟨a, b⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> norm_num [ringRates]

private lemma ring_setting : Setting ringRates ringPi where
  r_nonneg y z := by fin_cases y <;> fin_cases z <;> norm_num [ringRates]
  r_symm_pos y z h := by
    fin_cases y <;> fin_cases z <;>
      simp [ringRates] at h ⊢
  irreducible y z := by
    have h01 : 0 < ringRates 0 1 := by norm_num [ringRates]
    have h12 : 0 < ringRates 1 2 := by norm_num [ringRates]
    have h20 : 0 < ringRates 2 0 := by norm_num [ringRates]
    have h10 : 0 < ringRates 1 0 := by norm_num [ringRates]
    have h21 : 0 < ringRates 2 1 := by norm_num [ringRates]
    have h02 : 0 < ringRates 0 2 := by norm_num [ringRates]
    fin_cases y <;> fin_cases z
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h02
    · exact Relation.ReflTransGen.single h10
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h12
    · exact Relation.ReflTransGen.single h20
    · exact Relation.ReflTransGen.single h21
    · exact Relation.ReflTransGen.refl
  π_pos _ := by norm_num [ringPi]
  sum_π := by simp [ringPi]
  stationary z := by
    fin_cases z <;> simp [Fin.sum_univ_three, ringPi, ringRates] <;> norm_num
  current_ne_zero e he := by
    rw [ring_edges] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> norm_num [meanCurrent, ringPi, ringRates]

private lemma ring_entropyRate : entropyRate ringRates ringPi = Real.log 2 := by
  rw [entropyRate, ring_edges]
  simp only [Finset.sum_insert (by decide : ((0 : Fin 3), (1 : Fin 3)) ∉
      ({((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3))),
    Finset.sum_insert (by decide : ((0 : Fin 3), (2 : Fin 3)) ∉
      ({((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3))),
    Finset.sum_singleton]
  have h01 : meanCurrent ringRates ringPi 0 1 * force ringRates ringPi 0 1 =
      (1 / 3 : ℝ) * Real.log 2 := by
    simp only [meanCurrent, force, ringPi, ringRates]
    norm_num
  have h02 : meanCurrent ringRates ringPi 0 2 * force ringRates ringPi 0 2 =
      (1 / 3 : ℝ) * Real.log 2 := by
    simp only [meanCurrent, force, ringPi, ringRates]
    norm_num
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have h12 : meanCurrent ringRates ringPi 1 2 * force ringRates ringPi 1 2 =
      (1 / 3 : ℝ) * Real.log 2 := by
    simp only [meanCurrent, force, ringPi, ringRates]
    norm_num
  rw [h01, h02, h12]
  ring

private lemma ring_edgeWeight_mean :
    generalizedCurrent ringRates edgeWeight (meanCurrent ringRates ringPi) = 1 / 3 := by
  rw [generalizedCurrent, ring_edges]
  simp [edgeWeight, meanCurrent, ringPi, ringRates]
  norm_num

/-- Positive nonzero tests for `meanCurrent_mul_force`, `generalizedRate_le`, and
`uncertainty_relation` on the 3-state biased ring. -/
theorem ring_positive_tests :
    (meanCurrent ringRates ringPi 0 1 * force ringRates ringPi 0 1 =
      2 * meanCurrent ringRates ringPi 0 1 *
        Real.arsinh (meanCurrent ringRates ringPi 0 1 / traffic ringRates ringPi 0 1)) ∧
    generalizedRate ringRates edgeWeight 1 ≤ ENNReal.ofReal (Real.log 2) ∧
    (∀ (c : ℝ), 0 < c →
      (∀ᶠ x in 𝓝 (1 / 3 : ℝ),
        DifferentiableAt ℝ (fun y => (generalizedRate ringRates edgeWeight y).toReal) x) →
      HasDerivAt (deriv fun y => (generalizedRate ringRates edgeWeight y).toReal) c (1 / 3) →
      c ≤ (9 / 2) * Real.log 2) := by
  have hset := ring_setting
  have hmean := ring_edgeWeight_mean
  have hmean_ne : generalizedCurrent ringRates edgeWeight (meanCurrent ringRates ringPi) ≠ 0 := by
    rw [hmean]; norm_num
  refine ⟨meanCurrent_mul_force ringRates ringPi hset 0 1 (by norm_num [ringRates]), ?_, ?_⟩
  · have hle := generalizedRate_le ringRates ringPi hset edgeWeight hmean_ne 1
    rw [hmean, ring_entropyRate] at hle
    have heq : (1 - (1 / 3 : ℝ)) ^ 2 * Real.log 2 / (4 * (1 / 3 : ℝ) ^ 2) = Real.log 2 := by
      ring
    rwa [heq] at hle
  · intro c hc hdiff h2
    have hdiff' : ∀ᶠ x in 𝓝 (generalizedCurrent ringRates edgeWeight
        (meanCurrent ringRates ringPi)),
        DifferentiableAt ℝ (fun y => (generalizedRate ringRates edgeWeight y).toReal) x := by
      rwa [hmean]
    have h2' : HasDerivAt (deriv fun y => (generalizedRate ringRates edgeWeight y).toReal) c
        (generalizedCurrent ringRates edgeWeight (meanCurrent ringRates ringPi)) := by
      rwa [hmean]
    have hur := uncertainty_relation ringRates ringPi hset edgeWeight hmean_ne hdiff' c hc h2'
    rw [hmean, ring_entropyRate] at hur
    have hmul : 2 * c ≤ 9 * Real.log 2 := by
      have h1 : 1 / c * Real.log 2 / (1 / 3 : ℝ) ^ 2 = 9 * Real.log 2 / c := by ring
      rw [h1] at hur
      exact (le_div_iff₀ hc).mp hur
    linarith

/-- Genuine negative boundary test: on the same valid 3-state ring `Setting`, dropping only
`hd : j_d^π ≠ 0` by choosing the nonzero canceling weight `cancelWeight` (`d(0, 1) = d(0, 2) = 1`,
so `j_d^π = 1/3 + (-1/3) = 0`), every conservative current satisfies `j(0, 1) + j(0, 2) = 0`, so
`x = 1` is infeasible, `generalizedRate ringRates cancelWeight 1 = ⊤`, and the quadratic upper
bound of `generalizedRate_le` genuinely fails. -/
theorem ring_cancelWeight_infeasible_boundary :
    generalizedCurrent ringRates cancelWeight (meanCurrent ringRates ringPi) = 0 ∧
    generalizedRate ringRates cancelWeight 1 = ⊤ ∧
    ¬ (generalizedRate ringRates cancelWeight 1 ≤
      ENNReal.ofReal ((1 - generalizedCurrent ringRates cancelWeight
        (meanCurrent ringRates ringPi)) ^ 2 * entropyRate ringRates ringPi /
        (4 * generalizedCurrent ringRates cancelWeight (meanCurrent ringRates ringPi) ^ 2))) := by
  have hmean0 : generalizedCurrent ringRates cancelWeight (meanCurrent ringRates ringPi) = 0 := by
    rw [generalizedCurrent, ring_edges]
    simp [cancelWeight, meanCurrent, ringPi, ringRates]
  have htop : generalizedRate ringRates cancelWeight 1 = ⊤ := by
    rw [generalizedRate]
    refine iInf_eq_top.mpr fun j => iInf_eq_top.mpr fun ⟨hcons, hcur⟩ => ?_
    exfalso
    have h00 : j 0 0 = 0 := hcons.2.1 0 0 (by norm_num [ringRates])
    have hdiv0 : j 0 0 + j 0 1 + j 0 2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hcons.2.2 0
    have hgc : generalizedCurrent ringRates cancelWeight j = j 0 1 + j 0 2 := by
      rw [generalizedCurrent, ring_edges]
      simp [cancelWeight]
    linarith
  refine ⟨hmean0, htop, ?_⟩
  rw [htop, hmean0]
  simp

end DomainsTest.Biology.Biophysics.CurrentFluctuationBoundComplete
