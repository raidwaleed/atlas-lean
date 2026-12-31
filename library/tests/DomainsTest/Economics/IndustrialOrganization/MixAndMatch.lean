/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.MixAndMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for compatible and incompatible components

Throughout: a loss is the distance, that is, `t = 1`.

* If all prices are `0`, the consumer `(1/4, 3/4)` buys component `0` of firm `0` when components
  are compatible, and either system when they are not.
* With compatible components, all prices `1` are a Nash equilibrium, each firm earns `1`, and all
  prices `2` are not a Nash equilibrium.
* With incompatible components, system prices of `1` are a Nash equilibrium, each firm earns `1/2`,
  and system prices of `2` are not a Nash equilibrium.
-/

namespace DomainsTest.Economics.IndustrialOrganization.MixAndMatch

open Domains.Economics.MixAndMatch Set

noncomputable def consumer : Fin 2 → ℝ := ![1 / 4, 3 / 4]

theorem consumer_mem : consumer ∈ Icc 0 1 := by
  constructor <;> intro k <;> fin_cases k <;> norm_num [consumer]

example : consumer ∈ compatibleBuyers 1 0 0 0 := by
  refine ⟨consumer_mem, ![0, 1], rfl, fun s => ?_⟩
  rcases Fin.exists_fin_two.1 ⟨s 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.1 ⟨s 1, rfl⟩ with h1 | h1 <;>
    norm_num [componentCost, consumer, Fin.sum_univ_two, h0, h1, abs_of_nonneg, abs_of_nonpos]

example (i : Fin 2) : consumer ∈ incompatibleBuyers 1 0 i := by
  refine ⟨consumer_mem, fun j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [componentCost, consumer, Fin.sum_univ_two, abs_of_nonneg, abs_of_nonpos]

example : (compatibleGame 1).IsNash (fun _ _ => 1) ∧
    (∀ i, (compatibleGame 1).payoff i (fun _ _ => 1) = 1) ∧
    ¬ (compatibleGame 1).IsNash fun _ _ => 2 := by
  have h := (isNash_compatible_and_incompatible one_pos).1
  refine ⟨(h.1 _).2 rfl, h.2, fun h1 => ?_⟩
  have h2 := congrFun (congrFun ((h.1 _).1 h1) 0) 0
  norm_num at h2

example : (incompatibleGame 1).IsNash (fun _ => 1) ∧
    (∀ i, (incompatibleGame 1).payoff i (fun _ => 1) = 1 / 2) ∧
    ¬ (incompatibleGame 1).IsNash fun _ => 2 := by
  have h := (isNash_compatible_and_incompatible one_pos).2
  refine ⟨(h.1 _).2 rfl, h.2, fun h1 => ?_⟩
  have h2 := (h.1 _).1 h1
  norm_num at h2

end DomainsTest.Economics.IndustrialOrganization.MixAndMatch
