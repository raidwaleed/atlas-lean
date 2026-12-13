/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ChemicalMasterMomentBoundsComplete
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open WantedExt.Biology.ChemicalMasterMomentBoundsWanted

namespace DomainsTest.Biology.Biophysics.ChemicalMasterMomentBoundsComplete

/-- One-species network with zero reactions (`m = 0`), supported on states `1` and `2`. -/
private def trivialCRN : StochasticCRN (Fin 1) (Fin 0) where
  network := { src := Fin.elim0, prod := Fin.elim0 }
  propensity := Fin.elim0
  propensity_nonneg := fun j => Fin.elim0 j
  propensity_eq_zero := fun j => Fin.elim0 j

/-- Stationary distribution assigning weight `1/2` to count `1` and `1/2` to count `2`. -/
private noncomputable def twoStatePi (x : Fin 1 → ℕ) : ℝ :=
  if x 0 = 1 ∨ x 0 = 2 then (1 / 2 : ℝ) else 0

private def twoStateSet : Set (Fin 1 → ℕ) :=
  {x | x 0 = 1 ∨ x 0 = 2}

private lemma twoStatePi_hasSum : HasSum twoStatePi 1 := by
  let x1 : Fin 1 → ℕ := fun _ => 1
  let x2 : Fin 1 → ℕ := fun _ => 2
  have hne : x1 ≠ x2 := fun h => by
    have := congr_fun h 0; norm_num [x1, x2] at this
  have hsupp : Function.support twoStatePi ⊆ ({x1, x2} : Finset (Fin 1 → ℕ)) := by
    intro x hx
    simp only [Function.mem_support, twoStatePi, ne_eq] at hx
    have h12 : x 0 = 1 ∨ x 0 = 2 := by
      by_contra h; exact hx (by simp [h])
    rcases h12 with h1 | h2
    · exact Finset.mem_insert.mpr (Or.inl (funext fun i => by fin_cases i; exact h1))
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (funext fun i => by fin_cases i; exact h2)))
  have hfin : HasSum twoStatePi (∑ x ∈ ({x1, x2} : Finset (Fin 1 → ℕ)), twoStatePi x) :=
    hasSum_sum_of_ne_finset_zero fun x hx => by
      by_contra hne0
      exact hx (hsupp hne0)
  rw [Finset.sum_pair hne] at hfin
  have hval : twoStatePi x1 + twoStatePi x2 = 1 := by
    simp [twoStatePi, x1, x2]; norm_num
  rwa [hval] at hfin

private lemma twoStatePi_isStationary :
    IsStationarySolution trivialCRN twoStateSet twoStatePi := by
  refine ⟨fun x => ?_, fun x hx => ?_, twoStatePi_hasSum, fun x _ => by simp⟩
  · unfold twoStatePi; split_ifs <;> norm_num
  · simp only [twoStateSet, Set.mem_ofPred_eq] at hx
    simp [twoStatePi, hx]

private lemma twoStatePi_summable (β : Fin 1 → ℕ) :
    Summable fun x => twoStatePi x * (monomialEval x β / polyEval (MvPolynomial.C 1) x) := by
  let x1 : Fin 1 → ℕ := fun _ => 1
  let x2 : Fin 1 → ℕ := fun _ => 2
  refine summable_of_ne_finset_zero (s := ({x1, x2} : Finset (Fin 1 → ℕ))) fun x hx => ?_
  have hnot : ¬ (x 0 = 1 ∨ x 0 = 2) := by
    rintro (h1 | h2)
    · exact hx (Finset.mem_insert.mpr (Or.inl (funext fun i => by fin_cases i; exact h1)))
    · exact hx (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (funext fun i => by fin_cases i; exact h2))))
  simp [twoStatePi, hnot]

private lemma twoStatePi_stationaryAvg_X :
    stationaryAvg twoStatePi (MvPolynomial.X 0) (MvPolynomial.C 1) = 3 / 2 := by
  let x1 : Fin 1 → ℕ := fun _ => 1
  let x2 : Fin 1 → ℕ := fun _ => 2
  have hne : x1 ≠ x2 := fun h => by
    have := congr_fun h 0; norm_num [x1, x2] at this
  unfold stationaryAvg
  rw [tsum_eq_sum (s := ({x1, x2} : Finset (Fin 1 → ℕ)))]
  · rw [Finset.sum_pair hne]
    simp [twoStatePi, polyEval, x1, x2]
    norm_num
  · intro x hx
    have hnot : ¬ (x 0 = 1 ∨ x 0 = 2) := by
      rintro (h1 | h2)
      · exact hx (Finset.mem_insert.mpr (Or.inl (funext fun i => by fin_cases i; exact h1)))
      · exact hx (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (funext fun i => by fin_cases i; exact h2))))
    simp [twoStatePi, hnot]

/-- Positive nonzero test: for `f = X 0`, `s = C 1`, `d_f = 1`, `d = 2`, the SDP bounds tighten
monotonically (`L¹ ≤ L²`, `U² ≤ U¹`) and bracket the nonzero stationary first moment `3 / 2`. -/
example :
    lowerBound trivialCRN.network Fin.elim0 (MvPolynomial.C 1) 0 0 (MvPolynomial.X 0) 1 ≤
      lowerBound trivialCRN.network Fin.elim0 (MvPolynomial.C 1) 0 0 (MvPolynomial.X 0) 2 ∧
    lowerBound trivialCRN.network Fin.elim0 (MvPolynomial.C 1) 0 0 (MvPolynomial.X 0) 2 ≤
      ((3 / 2 : ℝ) : EReal) ∧
    ((3 / 2 : ℝ) : EReal) ≤
      upperBound trivialCRN.network Fin.elim0 (MvPolynomial.C 1) 0 0 (MvPolynomial.X 0) 2 ∧
    upperBound trivialCRN.network Fin.elim0 (MvPolynomial.C 1) 0 0 (MvPolynomial.X 0) 2 ≤
      upperBound trivialCRN.network Fin.elim0 (MvPolynomial.C 1) 0 0 (MvPolynomial.X 0) 1 := by
  have h := monotone_moment_bounds trivialCRN twoStateSet Fin.elim0 (MvPolynomial.C 1)
    0 0 2 twoStatePi (MvPolynomial.X 0) 1
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun _ _ => by simp [polyEval])
    (fun j => Fin.elim0 j) (by simp) (by decide)
    twoStatePi_isStationary (fun β _ => twoStatePi_summable β)
    (fun _ _ _ _ => by simp [gPoly, polyCoeff])
    (by simp [MvPolynomial.totalDegree_X]) (by decide) (by decide)
  have h12 := h.1 1 2 le_rfl (by decide) le_rfl
  have h2 := h.2 2 (by decide) le_rfl
  rw [twoStatePi_stationaryAvg_X] at h2
  exact ⟨h12.1, h2.1, h2.2, h12.2⟩

/-- Genuine negative boundary test: dropping ONLY `f.totalDegree ≤ d_f` (setting `d_f = 0` for
`f = X 0` of degree `1`, while all other hypotheses hold) breaks the upper bound at `d' = 0`:
`dotTrunc` truncates `X 0` to `0`, so `U⁰ ≤ 0 < 3 / 2 = ⟨X 0 / 1⟩_π`. -/
example :
    ¬ ((stationaryAvg twoStatePi (MvPolynomial.X 0) (MvPolynomial.C 1) : EReal) ≤
      upperBound trivialCRN.network Fin.elim0 (MvPolynomial.C 1) 0 0 (MvPolynomial.X 0) 0) := by
  rw [twoStatePi_stationaryAvg_X]
  have hU0 : upperBound trivialCRN.network Fin.elim0 (MvPolynomial.C 1) 0 0
      (MvPolynomial.X 0) 0 ≤ (0 : EReal) := by
    unfold upperBound
    refine sSup_le ?_
    rintro v ⟨y, _, rfl⟩
    have hdot : dotTrunc (fun β => polyCoeff (MvPolynomial.X 0) β) y 0 = 0 := by
      unfold dotTrunc
      refine Finset.sum_eq_zero fun β hβ => ?_
      have h0 : β = 0 := by
        ext i
        have hi : β i ≤ ∑ j : Fin 1, β j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        have hle : ∑ j : Fin 1, β j ≤ 0 := (Finset.mem_filter.mp hβ).2
        simp only [Pi.zero_apply]
        omega
      rw [h0]
      have hcoeff : polyCoeff (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) 0 = 0 := by
        simp only [polyCoeff, MvPolynomial.coeff_X, ite_eq_right_iff]
        intro heq
        have := congr_arg (fun f => f 0) heq
        simp at this
      dsimp only
      rw [hcoeff, zero_mul]
    rw [hdot]
    exact le_rfl
  intro hle
  have hle0 : ((3 / 2 : ℝ) : EReal) ≤ (0 : EReal) := hle.trans hU0
  have hreal : (3 / 2 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp hle0
  linarith

end DomainsTest.Biology.Biophysics.ChemicalMasterMomentBoundsComplete
