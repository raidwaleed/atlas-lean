/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PatchPayoffs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Set
open Domains.Biology.Ecology.IdealFreeDistribution
open MathlibExt.Analysis.Convex.ConstrainedOptimization

-- Neither payoff has a zero on the nonnegative half-line. At density two, the empty patch
-- ties the occupied one at -3, so the boundary point is optimal.
example :
    let V := fun (i : Fin 2) (x : ℝ) ↦ -1 - 2 * i.val - x
    let p := ![(1 : ℝ), 0]
    IsMaxOn (fun q : Fin 2 → ℝ ↦ ∑ i, ∫ s in (0 : ℝ)..q i, V i (2 * s)) (simplex 2) p := by
  intro V p
  have hV (i) : ContinuousOn (V i) (Ici 0) ∧ StrictAntiOn (V i) (Ici 0) := by
    refine ⟨by unfold V; fun_prop, ?_⟩
    intro x _ y _ hxy
    exact sub_lt_sub_left hxy _
  have hp : p ∈ simplex 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by norm_num [p, Fin.sum_univ_two]⟩
  have hpay (i : Fin 2) : V i (2 * p i) = -3 := by fin_cases i <;> norm_num [V, p]
  apply ((cumulative_payoff_maximization 2 (by decide) 2 (by norm_num) V hV).2.2.1 p hp).mpr
  intro i _
  simp only [hpay, Finset.sup'_const]

-- With one patch the full-prefix clause gives strict inequality at the last patch.
example (V : Fin 1 → ℝ → ℝ)
    (hV : ∀ i, ContinuousOn (V i) (Ici 0) ∧ StrictAntiOn (V i) (Ici 0)) :
    ∃ p, IsIFD 1 V p ∧ 0 < p 0 ∧ V 0 (1 * p 0) < V 0 0 := by
  have hs : Antitone (fun i ↦ V i 0) := fun i j _ ↦ by rw [Subsingleton.elim i j]
  obtain ⟨⟨p, hp, _⟩, h⟩ := ideal_free_occupied_prefix 1 le_rfl 1 zero_lt_one V hV hs
  obtain ⟨c, hpay, k, hk, heq, _, _, _, hfull⟩ := h p hp
  have hlast : c < V 0 0 := hfull (le_antisymm hk.2 hk.1)
  have hp0 : 0 < p 0 := (Set.ext_iff.mp heq 0).mpr hlast
  exact ⟨p, hp, hp0, (hpay 0 hp0).trans_lt hlast⟩
