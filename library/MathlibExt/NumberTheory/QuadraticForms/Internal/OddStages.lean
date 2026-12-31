/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.InitialRows16
public import MathlibExt.NumberTheory.QuadraticForms.Internal.InitialRows20
public import MathlibExt.NumberTheory.QuadraticForms.Internal.InitialRows26
public import MathlibExt.NumberTheory.QuadraticForms.Internal.InitialRows27
public import MathlibExt.NumberTheory.QuadraticForms.Internal.RangeRows16
public import MathlibExt.NumberTheory.QuadraticForms.Internal.DivisorRows20
public import MathlibExt.NumberTheory.QuadraticForms.Internal.RangeRows26
public import MathlibExt.NumberTheory.QuadraticForms.Internal.RangeRows27

/-!
# The four stages using only odd neighbours

The initial masks cover the small targets. For larger targets, a nonzero
rule index selects a periodic range. The remaining rows use the divisor
calculation, which is needed only for the second of these four stages.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

open LocalBlock Neighbour

def Solved (B : LocalBlock) : Prop :=
  B ∈ blocks → B.keys.stage.T.PosDef → ∀ i < B.keys.count, ∀ m : ℕ,
    Squarefree m → m ∉ exceptions → (B.keys.row i).represents m

private theorem ordinary {B : LocalBlock} {I : InitialData} {R : RangeData}
    (h : (Plan.mk false B.keys.stage.rules).solves B.keys.stage)
    (ho : oddSlots B.keys.stage = true) (hI : I.check B 0 B.keys.count = true)
    (hR : R.check B 0 B.keys.count = true) (hD : BranchData.Covers B R 0 B.keys.count) :
    Solved B := by
  intro hb ht i hi m hm hc
  have hv := LocalBlock.valid_of_mem hb
  have he := (LocalBlock.basic_sound hv.1 (A := B.keys.row i) rfl).2.2.1
  apply odd_represents h ho rfl ht he
  have hi' : i < 0 + B.keys.count := by simpa using hi
  rcases le_or_gt m 5000 with hlo | hlo
  · exact InitialData.sound hb hI (Nat.zero_le i) hi' hm hc hlo
  by_cases hz : R.ruleCode i = 0
  · exact hD hv i (Nat.zero_le _) hi hz m hlo hm
  · exact RangeData.sound hv (RangeData.row_of_check hR (Nat.zero_le i) hi') hz hlo hm hc

theorem ordinary16 : Solved block16 := by
  refine ordinary (B := block16) solves16 (by decide +kernel) InitialData.initial16_0
    RangeData.tail16_0 ?_
  apply BranchData.scan_sound (lo := 0) (k := 199) (n := 0)
  decide +kernel

theorem ordinary20 : Solved block20 :=
  ordinary (B := block20) solves20 (by decide +kernel) InitialData.initial20_0
    RangeData.tail20_0 BranchData.cases20

theorem ordinary26 : Solved block26 := by
  refine ordinary (B := block26) solves26 (by decide +kernel) InitialData.initial26_0
    RangeData.tail26_0 ?_
  apply BranchData.scan_sound (lo := 0) (k := 441) (n := 0)
  decide +kernel

theorem ordinary27 : Solved block27 := by
  refine ordinary (B := block27) solves27 (by decide +kernel) InitialData.initial27_0
    RangeData.tail27_0 ?_
  apply BranchData.scan_sound (lo := 0) (k := 72) (n := 0)
  decide +kernel

end NumberTheory.QuadraticForms.Internal.Sieve
