/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.SharkovskyForcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Simproc.Factors
import Mathlib.Topology.UnitInterval

/-!
# Sharkovsky forcing on a piecewise-linear interval map

The two affine pieces send `0` to `1/2`, `1/2` to `1`, and `1` back to `0`.
The tests use this orbit, not an assumed periodic point.
-/

namespace MathlibExtTest.Dynamics.SharkovskyForcing

open Set Function
open WantedExt.Dynamics.SharkovskyOrder WantedExt.Dynamics.SharkovskyForcingWanted

private noncomputable def tent (x : unitInterval) : unitInterval :=
  ⟨min (x.val + 1 / 2) (2 * (1 - x.val)), by
    obtain ⟨h0, h1⟩ := x.property
    constructor
    · exact le_min (by linarith) (by linarith)
    · rcases le_total x.val (1 / 2) with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)⟩

private theorem tentContinuous : Continuous tent := by
  apply Continuous.subtype_mk
  fun_prop

private theorem zeroPeriod : minimalPeriod tent 0 = 3 := by
  have halfMem : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  set half : unitInterval := ⟨1 / 2, halfMem⟩
  have h0 : tent 0 = half := by apply Subtype.ext; norm_num [tent, half]
  have hh : tent half = 1 := by apply Subtype.ext; norm_num [tent, half]
  have h1 : tent 1 = 0 := by apply Subtype.ext; norm_num [tent]
  have hper : IsPeriodicPt tent 3 0 := by change tent (tent (tent 0)) = 0; rw [h0, hh, h1]
  refine ((Nat.dvd_prime Nat.prime_three).mp hper.minimalPeriod_dvd).resolve_left fun hfix => ?_
  have he := h0.symm.trans (minimalPeriod_eq_one_iff_isFixedPt.mp hfix)
  exact (by norm_num [half] : (half : ℝ) ≠ ((0 : unitInterval) : ℝ)) (congrArg Subtype.val he)

private theorem forceTent (n : ℕ+) (h : sharkovskyGT 3 n) : ∃ p, minimalPeriod tent p = (n : ℕ) :=
  sharkovsky_forcing (I := Icc (0 : ℝ) 1) (hI := inferInstance)
    (hI_nontrivial := ⟨0, by norm_num, 1, by norm_num, zero_ne_one⟩) (f := tent)
    (hf := tentContinuous)
    (m := 3) (hm := ⟨0, zeroPeriod⟩) (n := n) h

example : ∃ p, minimalPeriod tent p = 5 := forceTent 5 (by
  change sharkovskyGT (⟨3, by decide⟩ : ℕ+) ⟨5, by decide⟩
  simp only [sharkovskyGT, twoExp, PNat.mk_coe,
    ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide)

example : ∃ p, minimalPeriod tent p = 6 := forceTent 6 (by
  change sharkovskyGT (⟨3, by decide⟩ : ℕ+) ⟨6, by decide⟩
  simp only [sharkovskyGT, twoExp, PNat.mk_coe,
    ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide)

example : ∃ p, minimalPeriod tent p = 4 := forceTent 4 (by
  change sharkovskyGT (⟨3, by decide⟩ : ℕ+) ⟨4, by decide⟩
  simp only [sharkovskyGT, twoExp, PNat.mk_coe,
    ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide)

example : ∃ p, minimalPeriod tent p = 2 := forceTent 2 (by
  change sharkovskyGT (⟨3, by decide⟩ : ℕ+) ⟨2, by decide⟩
  simp only [sharkovskyGT, twoExp, PNat.mk_coe,
    ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide)

example : ∃ p, minimalPeriod tent p = 1 := forceTent 1 (by
  change sharkovskyGT (⟨3, by decide⟩ : ℕ+) ⟨1, by decide⟩
  simp only [sharkovskyGT, twoExp, PNat.mk_coe,
    ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide)

end MathlibExtTest.Dynamics.SharkovskyForcing
