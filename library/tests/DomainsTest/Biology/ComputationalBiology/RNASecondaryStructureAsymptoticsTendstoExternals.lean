/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsTendstoExternals

/-!
# Tests for the average number of external points
-/

namespace DomainsTest.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsTendstoExternals

open Filter Topology
open WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted
open Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics (S total)

example : ∀ᶠ n in atTop, total 3 n (externals n) / S 3 n ∈ Set.Ioo (1 : ℝ) 3 :=
  (tendsto_externals 3).eventually (Ioo_mem_nhds (by norm_num) (by norm_num))

example : Tendsto (fun n => total 0 n (externals n) / S 0 n / n) atTop (𝓝 0) := by
  exact (tendsto_externals 0).div_atTop tendsto_natCast_atTop_atTop

end DomainsTest.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsTendstoExternals
