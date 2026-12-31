/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SingleCrossoverRecombination
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests for the explicit solution of single-crossover recombination

Throughout: `ρ A ≥ 0` is the rate of the partition `A` of the sites, and `rates ρ` is the matrix of
the partitioning process, in which each block `B` of the current partition is replaced, at the rate
`ρ A`, by the nonempty intersections of `B` with the blocks of `A`; nothing changes if `B` lies in
one of them.

* For two sites, when only the partition into single sites may have a positive rate `ρ`, the
  probability that the sites are in different blocks at the time `t ≥ 0`, starting from one block,
  is `1 - exp (-t ρ)`.
* For three sites and the rate `1` of the partition `{{0, 2}, {1}}` alone, which is not a partition
  into intervals, this partition does not have the probability `0` at every time `t ≥ 0`. So the
  hypothesis that only partitions with a single cut have a positive rate cannot be dropped.
-/

open Finset ProbabilityTheory
open WantedExt.Biology.SingleCrossoverRecombinationWanted

local notation "𝓟[" n "]" => Finpartition (univ : Finset (Fin (n + 1)))

open Classical in
/-- The rate matrix of the partitioning process on `n + 1` sites, as in the theorem. -/
private noncomputable def rates {n : ℕ} (ρ : 𝓟[n] → ℝ) : Matrix 𝓟[n] 𝓟[n] ℝ :=
  Matrix.of fun P T => ∑ B ∈ P.parts, ∑ A : 𝓟[n], ρ A *
    ((if T.parts = P.parts.erase B ∪ (A.restrict (subset_univ B)).parts then 1 else 0) -
      (if T = P then 1 else 0))

example (ρ : 𝓟[1] → ℝ) (hρ : ∀ A, 0 ≤ ρ A) (h : ∀ A, 0 < ρ A → A = ⊥) {t : ℝ} (ht : 0 ≤ t) :
    ctmcTransition (rates ρ) t ⊤ ⊥ = 1 - Real.exp (-(t * ρ ⊥)) := by
  classical
  -- one law on the types, with one allele at each site
  let p₀ : Convexity.StdSimplex ℝ (Fin 2 → Unit) := Convexity.StdSimplex.single fun _ => ()
  obtain ⟨e, h1, h2⟩ := explicit_solution_of_single_crossover (n := 1) (X := fun _ => Unit) p₀
  beta_reduce at h1 h2
  have hbot : ∀ B ∈ (⊥ : 𝓟[1]).parts, Set.OrdConnected (B : Set (Fin 2)) := by
    intro B hB
    obtain ⟨i, -, rfl⟩ := Finpartition.mem_bot_iff.1 hB
    rw [coe_singleton]
    exact Set.ordConnected_singleton
  have hpart : ∀ i : Fin 2, (⊥ : 𝓟[1]).part i = {i} := fun i =>
    Finpartition.part_eq_of_mem _ (Finpartition.mem_bot_iff.2 ⟨i, mem_univ i, rfl⟩)
      (mem_singleton_self i)
  have hG : e {0} = ⟨⊥, hbot⟩ := by
    have h3 : e (e.symm ⟨⊥, hbot⟩) = ⟨⊥, hbot⟩ := e.apply_symm_apply _
    have h4 := h1 (e.symm ⟨⊥, hbot⟩)
    rw [h3] at h4
    have h5 : e.symm ⟨⊥, hbot⟩ = {0} := by
      rw [← h4]
      ext k
      fin_cases k
      simp [hpart]
    rw [← h5, h3]
  have h6 := (h2 ρ hρ fun A hA => ⟨0, by rw [h A hA, hG]⟩).2 t ht
  have h7 := h6.1 ⊥
  rw [ite_eq_left hbot] at h7
  have h8 := h1 {0}
  rw [hG] at h8
  dsimp only at h7 h8
  rw [h8, ite_eq_left (empty_subset _)] at h7
  refine h7.trans ?_
  have h9 : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
  rw [h9, prod_empty, mul_one, sdiff_empty, prod_singleton, hG]

/-- The partition `{{0, 2}, {1}}` of three sites. -/
private def gapped : 𝓟[2] where
  parts := {{0, 2}, {1}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

open Classical in
example : ¬ ∀ t : ℝ, 0 ≤ t →
    ctmcTransition (rates fun A => if A = gapped then 1 else 0) t ⊤ gapped = 0 := by
  intro h
  set Q := rates (n := 2) fun A => if A = gapped then 1 else 0 with hQ
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_ctmcTransition_backward Q 0) ⊤) gapped
  have h2 : HasDerivWithinAt (fun t => ctmcTransition Q t ⊤ gapped) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr (fun t ht => h t ht)
      (h 0 le_rfl)
  have h3 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1.hasDerivWithinAt h2
  rw [ctmcTransition_zero, mul_one] at h3
  have hne : gapped ≠ (⊤ : 𝓟[2]) := by decide
  have htop : (⊤ : 𝓟[2]).parts = {univ} := by decide
  have h4 : gapped.parts = (gapped.restrict (subset_univ univ)).parts := by decide
  have h5 : Q ⊤ gapped = 1 := by
    simp only [hQ, rates, Matrix.of_apply, htop, sum_singleton, hne, ite_false, sub_zero, ite_mul,
      one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [ite_eq_left]
    rw [h4]
    simp
  rw [h5] at h3
  exact one_ne_zero h3
