/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralSeriesCommutatorTest
import Mathlib.GroupTheory.Nilpotent

/-!
# Tests for the commutator test for a central series

The upper central series is an ascending central chain and the lower central series a descending
one; both follow from the commutator test.
-/

public section

open Subgroup

variable {G : Type*} [Group G]

/-- The upper central series is an ascending central chain. -/
example : ∀ k, ∃ _ : (upperCentralSeries G k).Normal,
    (upperCentralSeries G (k + 1)).map (QuotientGroup.mk' (upperCentralSeries G k)) ≤
      center (G ⧸ upperCentralSeries G k) :=
  (isCentral_chain_iff_commutator_le (upperCentralSeries G) (⊤ : Subgroup G).lowerCentralSeries
      (upperCentralSeries_zero G) (upperCentralSeries_mono G) (lowerCentralSeries_zero _)
      (lowerCentralSeries_antitone _)).1.mpr fun k =>
    (commutator_comm _ _).le.trans (commutator_upperCentralSeries_top_le G k)

/-- The lower central series is a descending central chain. -/
example : (((⊤ : Subgroup G).lowerCentralSeries 0).Normal ∧
    ∀ k, ∃ _ : ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).Normal,
      ((⊤ : Subgroup G).lowerCentralSeries k).map
          (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))) ≤
        center (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1))) :=
  (isCentral_chain_iff_commutator_le (upperCentralSeries G) (⊤ : Subgroup G).lowerCentralSeries
      (upperCentralSeries_zero G) (upperCentralSeries_mono G) (lowerCentralSeries_zero _)
      (lowerCentralSeries_antitone _)).2.mpr fun k =>
    (commutator_comm _ _).le.trans (lowerCentralSeries_succ _ k).ge
