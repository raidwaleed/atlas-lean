/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.LernerSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Lerner's symmetry theorem

* One production plan `(2, 0)`, world prices `1` and `1`, utility `min x m` and the rate `1`: the
  consumption `(1, 1)` is an equilibrium under the import tariff, and with the theorem under the
  export tax.
* The production plans `(0, 0)` and `(1, 0)`, a constant utility and the rate `-2`: an equilibrium
  under the import tariff that is none under the export tax. So `0 < t` cannot be dropped.
-/

open WantedExt.Economics.LernerSymmetryWanted

example : IsExportTaxEquilibrium {(2, 0)} (fun c => min c.1 c.2) 1 1 1 (2, 0) (1, 1) := by
  refine (lerner_symmetry _ _ 1 1 1 one_pos _ _).1 ⟨rfl, ?_, by norm_num, by norm_num, by norm_num,
    fun c' _ _ hc => ?_, by norm_num⟩
  · rintro y' rfl
    exact le_rfl
  · simp only [min_self] at hc ⊢
    norm_num at hc
    by_contra h
    have h1 := lt_min_iff.1 (not_le.1 h)
    linarith

example : IsTariffEquilibrium {(0, 0), (1, 0)} (fun _ => 0) 1 1 (-2) (1, 0) (1, 0) ∧
    ¬ IsExportTaxEquilibrium {(0, 0), (1, 0)} (fun _ => 0) 1 1 (-2) (1, 0) (1, 0) := by
  refine ⟨⟨Or.inr rfl, ?_, by norm_num, by norm_num, by norm_num, fun _ _ _ _ => le_rfl,
    by norm_num⟩, fun h => ?_⟩
  · rintro y' (rfl | rfl) <;> norm_num
  · have := h.2.1 (0, 0) (Or.inl rfl)
    norm_num at this
