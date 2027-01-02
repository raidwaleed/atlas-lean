/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Set.Nat
import all MathlibExt.NumberTheory.Digits.ZeckendorfSubcollectionCountAsymptotics

/-! # Tests for the asymptotics of the count of a periodic Zeckendorf subcollection -/

open MetaMathlibExt ZeckendorfCountAsymptotics Filter Topology

/-- Multiplying the argument by `φ̃` keeps the fractional part of `log_φ̃ x`, so it multiplies the
count by `φ̃ ^ γ` in the limit. -/
example (L L' : List ℕ) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length)
    (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {H' : ℕ → ℕ}
    (hmono : StrictMono H') (hpos : ∀ k, 0 < H' k)
    (hbij : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) :
    ∃ γ φ' : ℝ, 0 < γ ∧ γ < 1 ∧ 1 < φ' ∧ Tendsto (fun x : ℝ =>
      (subcollectionCount (periodicZeckendorfCollection L) H' (φ' * x) : ℝ) /
        subcollectionCount (periodicZeckendorfCollection L) H' x) atTop (𝓝 (φ' ^ γ)) := by
  obtain ⟨γ, φ', hγ, hγ', hφ, Φ, -, h, -⟩ :=
    exists_isEquivalent_subcollectionCount L L' hL he hL' he' hsub hmono hpos hbij
  have hφ0 : 0 < φ' := zero_lt_one.trans hφ
  refine ⟨γ, φ', hγ, hγ', hφ, ?_⟩
  have hscale : ∀ᶠ x : ℝ in atTop, (φ' * x) ^ γ * Φ (Int.fract (Real.logb φ' (φ' * x))) =
      φ' ^ γ * (x ^ γ * Φ (Int.fract (Real.logb φ' x))) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.mul_rpow hφ0.le hx.le, Real.logb_mul hφ0.ne' hx.ne', Real.logb_self_eq_one hφ,
      add_comm 1, Int.fract_add_one, mul_assoc]
  -- the zero coefficient function is always counted, so the main term is eventually nonzero
  have hne : ∀ᶠ x : ℝ in atTop, x ^ γ * Φ (Int.fract (Real.logb φ' x)) ≠ 0 := by
    obtain ⟨c, -, hc⟩ := h.exists_eq_mul
    filter_upwards [hc, eventually_gt_atTop 0] with x hx hx0 h0
    have hfin : {n : ℕ | (n : ℝ) < x ∧
        ∃ μ ∈ periodicZeckendorfCollection L, zeckendorfEval H' μ = n}.Finite :=
      (Set.finite_Iio ⌈x⌉₊).subset fun n hn => Nat.lt_ceil.mpr hn.1
    have hpos : 0 < subcollectionCount (periodicZeckendorfCollection L) H' x :=
      (Set.ncard_pos hfin).mpr
        ⟨0, by simpa using hx0, 0, ⟨[], by simp⟩, by simp [zeckendorfEval]⟩
    rw [Pi.mul_apply, h0, mul_zero, Nat.cast_eq_zero] at hx
    exact hpos.ne' hx
  refine ((h.comp_tendsto (tendsto_id.const_mul_atTop hφ0)).div h).symm.tendsto_nhds
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hscale, hne] with x hx hx0
  simp only [Function.comp_apply, id_eq, Pi.div_apply, hx]
  exact (mul_div_cancel_right₀ _ hx0).symm

private theorem dig_one_one (s : ℕ) : dig [1, 1] s = 1 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [dig, h]

private theorem dig_one_zero_le (s : ℕ) : dig [1, 0] s ≤ 1 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [dig, h]

private theorem count_one_one (n s : ℕ) : count (dig [1, 1]) n s = 2 ^ n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [count, ih, ih, dig_one_one, one_mul, pow_succ, mul_two]

private theorem reads_one_one {μ : ℕ → ℕ} {n s t : ℕ} (h : Reads (dig [1, 0]) μ n s) :
    Reads (dig [1, 1]) μ n t := by
  induction n generalizing s t with
  | zero => trivial
  | succ n ih => exact ⟨(h.1.trans (dig_one_zero_le s)).trans (dig_one_one t).ge, ih h.2⟩

/-- The binary expansions with no two adjacent ones form a proper subcollection of all binary
expansions. -/
private theorem one_zero_ssubset :
    periodicZeckendorfCollection [1, 0] ⊂ periodicZeckendorfCollection [1, 1] := by
  refine (Set.ssubset_iff_of_subset fun μ hμ => ?_).mpr
    ⟨Finsupp.single 0 1 + Finsupp.single 1 1, ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := exists_bound μ
    exact mem_of_reads hn (reads_one_one (reads_of_mem (by simp) hμ n hn))
  · refine mem_of_reads (n := 2) (fun i hi => ?_) ?_
    · simp [show (0 : ℕ) ≠ i by omega, show (1 : ℕ) ≠ i by omega]
    · simp [Reads, dig_one_one]
  · have h2 := reads_of_mem (L := [1, 0]) (by simp) h 2 fun i hi => by
      simp [show (0 : ℕ) ≠ i by omega, show (1 : ℕ) ≠ i by omega]
    simp [Reads, dig] at h2

/-- The hypotheses are satisfiable: the number of natural numbers below `x` whose binary expansion
has no two adjacent ones has the asymptotic form of the theorem. -/
example : ∃ γ φ' : ℝ, 0 < γ ∧ γ < 1 ∧ 1 < φ' ∧ ∃ Φ : ℝ → ℝ, Continuous Φ ∧
    Asymptotics.IsEquivalent atTop
      (fun x : ℝ => (subcollectionCount (periodicZeckendorfCollection [1, 0]) (2 ^ ·) x : ℝ))
      (fun x : ℝ => x ^ γ * Φ (Int.fract (Real.logb φ' x))) ∧
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ Φ t := by
  refine exists_isEquivalent_subcollectionCount [1, 0] [1, 1] (by simp) (by simp) (by simp)
    (by simp) one_zero_ssubset (pow_right_strictMono₀ one_lt_two) (fun k => Nat.two_pow_pos k) ?_
  simpa only [count_one_one] using bijOn_count (L := [1, 1]) (by simp)
