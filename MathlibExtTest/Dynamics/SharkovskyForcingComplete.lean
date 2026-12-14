/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SharkovskyForcingComplete
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tests for `SharkovskyForcingComplete`

Positive nonzero evaluations of `sharkovsky_forcing` on the tent map $f(x) = 1 - |2x - 1|$ on
$[0, 1]$ (period $3$ at $x = 2/7$ forcing period $5$) and the reflection $f(x) = 1 - x$ on $[0, 1]$
(period $2$ forcing period $1$), plus a genuine negative boundary test showing that dropping
continuity allows a map on $[0, 1]$ with a period-$3$ orbit and no period-$2$ orbit.
-/

namespace MathlibExtTest.Dynamics.SharkovskyForcingComplete

open WantedExt.Dynamics.SharkovskyForcingWanted
open WantedExt.Dynamics.SharkovskyOrder

private def tentMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - |2 * x.1 - 1|, by
    have h0 : 0 ≤ x.1 := x.2.1
    have h1 : x.1 ≤ 1 := x.2.2
    have habs : |2 * x.1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith [abs_nonneg (2 * x.1 - 1)]⟩⟩

/-- Positive nonzero test: the tent map on $[0, 1]$ has minimal period $3$ at $2/7$, so
`sharkovsky_forcing` yields a point of minimal period $5$ (since $3 \succ_S 5$). -/
example : ∃ y : Set.Icc (0 : ℝ) 1, Function.minimalPeriod tentMap y = 5 := by
  have hcont : Continuous tentMap := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.sub
      (continuous_abs.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const))
  have hnt : (Set.Icc (0 : ℝ) 1).Nontrivial :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩
  have hper3 : ∃ x : Set.Icc (0 : ℝ) 1, Function.minimalPeriod tentMap x = 3 := by
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨2 / 7, by norm_num, by norm_num⟩
    refine ⟨x₀, ?_⟩
    have h1 : tentMap x₀ = ⟨4 / 7, by norm_num, by norm_num⟩ := by
      apply Subtype.ext; simp only [tentMap, x₀]; norm_num
    have h2 : tentMap (tentMap x₀) = ⟨6 / 7, by norm_num, by norm_num⟩ := by
      rw [h1]; apply Subtype.ext; simp only [tentMap]; norm_num
    have h3 : tentMap^[3] x₀ = x₀ := by
      change tentMap (tentMap (tentMap x₀)) = x₀
      rw [h2]; apply Subtype.ext; simp only [tentMap, x₀]; norm_num
    have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd h3
    have hpos : 0 < Function.minimalPeriod tentMap x₀ := by
      rw [Function.minimalPeriod_pos_iff_mem_periodicPts]
      exact ⟨3, by omega, h3⟩
    have hne1 : Function.minimalPeriod tentMap x₀ ≠ 1 := fun h => by
      have hfix : tentMap x₀ = x₀ := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h
      rw [h1] at hfix
      have : (4 / 7 : ℝ) = 2 / 7 := congrArg Subtype.val hfix
      norm_num at this
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hne2 : Function.minimalPeriod tentMap x₀ ≠ 2 := fun h => by
      rw [h] at hdvd; norm_num at hdvd
    omega
  have hgt : sharkovskyGT (⟨3, by decide⟩ : ℕ+) (⟨5, by decide⟩ : ℕ+) := by
    left
    have h3e : twoExp ⟨3, by decide⟩ = 0 := by
      simp [twoExp, Nat.factorization_eq_zero_of_not_dvd]
    have h5e : twoExp ⟨5, by decide⟩ = 0 := by
      simp [twoExp, Nat.factorization_eq_zero_of_not_dvd]
    have h3c : ordCompl[2] (3 : ℕ) = 3 := by
      rw [Nat.factorization_eq_zero_of_not_dvd (by decide), pow_zero, Nat.div_one]
    have h5c : ordCompl[2] (5 : ℕ) = 5 := by
      rw [Nat.factorization_eq_zero_of_not_dvd (by decide), pow_zero, Nat.div_one]
    dsimp only [PNat.mk_coe]
    rw [h3e, h5e, h3c, h5c]
    exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩
  exact sharkovsky_forcing (Set.Icc 0 1) Set.ordConnected_Icc hnt tentMap hcont
    ⟨3, by decide⟩ hper3 ⟨5, by decide⟩ hgt

/-- Positive nonzero test: the reflection $x \mapsto 1 - x$ on $[0, 1]$ has minimal period $2$ at
$0$, so `sharkovsky_forcing` yields a fixed point (minimal period $1$). -/
example : ∃ y : Set.Icc (0 : ℝ) 1,
    Function.minimalPeriod (fun x : Set.Icc (0 : ℝ) 1 =>
      (⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩ : Set.Icc (0 : ℝ) 1)) y = 1 := by
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x => ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  have hcont : Continuous f :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  have hnt : (Set.Icc (0 : ℝ) 1).Nontrivial :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩
  have hper2 : ∃ x : Set.Icc (0 : ℝ) 1, Function.minimalPeriod f x = 2 := by
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    refine ⟨x₀, ?_⟩
    have h2 : f^[2] x₀ = x₀ := by
      change f (f x₀) = x₀; apply Subtype.ext; simp [f, x₀]
    have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd h2
    have hpos : 0 < Function.minimalPeriod f x₀ := by
      rw [Function.minimalPeriod_pos_iff_mem_periodicPts]
      exact ⟨2, by omega, h2⟩
    have hne1 : Function.minimalPeriod f x₀ ≠ 1 := fun h => by
      have hfix : f x₀ = x₀ := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h
      have : (1 - 0 : ℝ) = 0 := congrArg Subtype.val hfix
      norm_num at this
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hgt : sharkovskyGT (⟨2, by decide⟩ : ℕ+) (⟨1, by decide⟩ : ℕ+) := by
    right; right
    have h2e : twoExp ⟨2, by decide⟩ = 1 := by
      simp [twoExp, Nat.Prime.factorization_self Nat.prime_two]
    have h1e : twoExp ⟨1, by decide⟩ = 0 := by simp [twoExp]
    have h2c : ordCompl[2] (2 : ℕ) = 1 := by
      rw [Nat.Prime.factorization_self Nat.prime_two, pow_one, Nat.div_self (by decide)]
    have h1c : ordCompl[2] (1 : ℕ) = 1 := by simp
    dsimp only [PNat.mk_coe]
    rw [h2e, h1e, h2c, h1c]
    exact ⟨rfl, rfl, by omega⟩
  exact sharkovsky_forcing (Set.Icc 0 1) Set.ordConnected_Icc hnt f hcont
    ⟨2, by decide⟩ hper2 ⟨1, by decide⟩ hgt

/-- Negative boundary test: dropping only `Continuous f` allows a map on $[0, 1]$ with a
minimal-period-$3$ cycle ($0 \mapsto 1/2 \mapsto 1 \mapsto 0$, fixing all other points) and no
point of minimal period $2$, even though $3 \succ_S 2$. -/
example : ∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
    (∃ x, Function.minimalPeriod f x = 3) ∧
    ¬ ∃ y, Function.minimalPeriod f y = 2 := by
  classical
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x =>
    if x = p0 then p1 else if x = p1 then p2 else if x = p2 then p0 else x
  have hp01 : p0 ≠ p1 := fun h => by
    have : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h; norm_num at this
  have hp02 : p0 ≠ p2 := fun h => by
    have : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at this
  have hp12 : p1 ≠ p2 := fun h => by
    have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h; norm_num at this
  have hf0 : f p0 = p1 := by simp [f]
  have hf1 : f p1 = p2 := by simp [f, hp01.symm]
  have hf2 : f p2 = p0 := by simp [f, hp02.symm, hp12.symm]
  have hmp0 : Function.minimalPeriod f p0 = 3 := by
    have h3 : f^[3] p0 = p0 := by
      change f (f (f p0)) = p0; rw [hf0, hf1, hf2]
    have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd h3
    have hpos : 0 < Function.minimalPeriod f p0 := by
      rw [Function.minimalPeriod_pos_iff_mem_periodicPts]; exact ⟨3, by omega, h3⟩
    have hne1 : Function.minimalPeriod f p0 ≠ 1 := fun h =>
      hp01 (hf0.symm.trans (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)).symm
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hne2 : Function.minimalPeriod f p0 ≠ 2 := fun h => by
      rw [h] at hdvd; norm_num at hdvd
    omega
  have hp0_per : p0 ∈ Function.periodicPts f := by
    rw [← Function.minimalPeriod_pos_iff_mem_periodicPts, hmp0]; omega
  refine ⟨f, ⟨p0, hmp0⟩, ?_⟩
  rintro ⟨y, hy⟩
  by_cases h0 : y = p0
  · subst h0; omega
  · by_cases h1 : y = p1
    · subst h1
      have hmp1 : Function.minimalPeriod f p1 = 3 := by
        rw [← hf0, Function.minimalPeriod_apply hp0_per, hmp0]
      omega
    · by_cases h2 : y = p2
      · subst h2
        have hfp0_per : f p0 ∈ Function.periodicPts f := by
          rw [← Function.minimalPeriod_pos_iff_mem_periodicPts,
            Function.minimalPeriod_apply hp0_per, hmp0]; omega
        have hmp2 : Function.minimalPeriod f p2 = 3 := by
          rw [← hf1, ← hf0, Function.minimalPeriod_apply hfp0_per,
            Function.minimalPeriod_apply hp0_per, hmp0]
        omega
      · have hfix : f y = y := by simp [f, h0, h1, h2]
        have hmp1 : Function.minimalPeriod f y = 1 :=
          Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
        omega

end MathlibExtTest.Dynamics.SharkovskyForcingComplete
