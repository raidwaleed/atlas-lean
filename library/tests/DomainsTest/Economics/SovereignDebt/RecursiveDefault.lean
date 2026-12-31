/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SovereignDebt.RecursiveDefault
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open SovereignDebt Set

public noncomputable section

-- A conditional optimizer must exist even in a state where the policy chooses default.
example {E : Economy} (s : Schedule E) (hs : s.IsEquilibrium) (b : E.B) (y : E.Y)
    (hf : (s.feasible b y).Nonempty) (hd : y ∈ s.defaultSet b) :
    s.policy b y = none ∧ ∃ a, s.next b y = some a ∧ s.score b y a < s.exclusion y := by
  obtain ⟨a, ha, hfeas, -, -⟩ := hs.repayment_maximum b y hf
  exact ⟨(s.policy_spec b y (hs.1 b y)).1.mpr hd, a, ha,
    (s.default_iff b y (hs.1 b y)).mp hd a hfeas⟩

-- Each row of the transition matrix is (1/2, 1/2). Exclusion is permanent. At debt
-- five, neither endowment covers the payment, so borrowing five raises no funds.
private def economy : Economy where
  Y := {1, 4}
  nonempty := ⟨1, by simp⟩
  positive := by simp
  B := {-5, 0}
  compact := ((Set.finite_singleton _).insert _).isCompact
  zero := by simp
  prob _ _ := 1 / 2
  nonneg _ _ := by norm_num
  total _ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    norm_num
  β := 1 / 2
  discount := by norm_num
  r := 1
  rate := zero_lt_one
  θ := 0
  entry := ⟨le_rfl, zero_le_one⟩
  h y := y.val
  output y := by
    refine ⟨?_, le_rfl⟩
    have hy := y.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h <;> rw [h] <;> norm_num
  u := Real.sqrt
  continuous := Real.continuous_sqrt.continuousOn
  increasing := Real.strictMonoOn_sqrt
  concave := Real.strictConcaveOn_sqrt

private def zeroBond : economy.B := ⟨0, economy.zero⟩
private def debt : economy.B := ⟨-5, by simp [economy]⟩

private def candidate : Schedule economy where
  q b _ := if b.val = 0 then 1 / 2 else 0
  q_nonneg _ _ := by split <;> norm_num
  access _ y := √y.val + 3 / 2
  exclusion y := √y.val + 3 / 2
  next b _ := if b.val = 0 then some zeroBond else none

-- All feasible offers at zero debt have the same value. The actual policy repays
-- at equality; the nonzero debt instead has value minus infinity and defaults for sure.
example : candidate.IsEquilibrium ∧ ∀ y,
    candidate.repayment zeroBond y = (candidate.exclusion y : EReal) ∧
    candidate.policy zeroBond y = some zeroBond ∧
    candidate.repayment debt y = ⊥ ∧ candidate.policy debt y = none ∧
    candidate.probability debt y = 1 ∧ candidate.q debt y = 0 := by
  have hsum : (∑ z : economy.Y, (1 / 2 : ℝ) * (√z.val + 3 / 2)) = 3 := by
    rw [Finset.sum_coe_sort economy.Y (fun z => (1 / 2 : ℝ) * (√z + 3 / 2))]
    have h4 : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr
      (by norm_num)
    norm_num [economy, h4]
  have hfund (a : economy.B) (y : economy.Y) : candidate.q a y * a.val = 0 := by
    by_cases h : a.val = 0 <;> simp [candidate, h]
  have hscore (a : economy.B) (y : economy.Y) :
      candidate.score zeroBond y a = candidate.exclusion y := by
    rw [Schedule.score, Schedule.consumption, hfund]
    change √(y.val + 0 - 0) + 1 / 2 * (∑ z : economy.Y, 1 / 2 * (√z.val + 3 / 2)) =
      √y.val + 3 / 2
    rw [hsum, add_zero, sub_zero]
    norm_num
  have hnone (y : economy.Y) : candidate.repayment debt y = ⊥ := by
    apply (candidate.repayment_eq_bot_iff debt y).mpr
    rintro ⟨a, ha⟩
    rw [hfund] at ha
    change 0 ≤ y.val + -5 - 0 at ha
    have hy : y.val = 1 ∨ y.val = 4 := by simpa [economy] using y.property
    rcases hy with h | h <;> linarith
  have hopt (y : economy.Y) : candidate.OptimalAt zeroBond y := by
    have hn : candidate.next zeroBond y = some zeroBond := by simp [candidate, zeroBond]
    rw [Schedule.OptimalAt, hn]
    refine ⟨?_, isMaxOn_iff.mpr fun a _ => le_of_eq ((hscore a y).trans (hscore _ y).symm)⟩
    change 0 ≤ y.val + 0 - candidate.q zeroBond y * 0
    simpa using (economy.positive y y.property).le
  have htie (y : economy.Y) : candidate.repayment zeroBond y = (candidate.exclusion y : EReal) := by
    rcases (candidate.optimalAt_iff zeroBond y).mp (hopt y) with ⟨hn, -⟩ | ⟨a, -, -, he⟩
    · simp [candidate, zeroBond] at hn
    · exact he.trans (congrArg (fun x : ℝ => (x : EReal)) (hscore a y))
  have hdef (y : economy.Y) : y ∈ candidate.defaultSet debt := by
    change candidate.repayment debt y < (candidate.exclusion y : EReal)
    rw [hnone]; exact EReal.bot_lt_coe _
  have hrep (y : economy.Y) : y ∉ candidate.defaultSet zeroBond :=
    not_lt_of_ge (htie y).ge
  have hprob (y : economy.Y) : candidate.probability debt y = 1 := by
    simpa only [Schedule.probability, hdef, ite_true] using economy.total y
  have hB (b : economy.B) : b = debt ∨ b = zeroBond := by
    have hb : b.val = -5 ∨ b.val = 0 := by simpa [economy] using b.property
    exact hb.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  constructor
  · rw [candidate.isEquilibrium_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b y
      rcases hB b with rfl | rfl
      · rw [hnone, max_eq_right bot_le]; rfl
      · rw [htie, max_self]; rfl
    · intro b y
      rcases hB b with rfl | rfl
      · exact Or.inl ⟨by norm_num [candidate, debt], hnone y⟩
      · exact (candidate.optimalAt_iff zeroBond y).mp (hopt y)
    · intro y
      rw [← candidate.exclusionReturn_eq]
      change √y.val + 3 / 2 = √y.val + 1 / 2 * (0 * _ +
        (1 - 0) * ∑ z : economy.Y, 1 / 2 * (√z.val + 3 / 2))
      rw [hsum, zero_mul, zero_add, sub_zero, one_mul]
      norm_num
    · intro a y
      rcases hB a with rfl | rfl
      · rw [hprob]; norm_num [candidate, debt]
      · have hp : candidate.probability zeroBond y = 0 := by simp [Schedule.probability, hrep]
        rw [hp]; norm_num [candidate, zeroBond, economy]
  · intro y
    refine ⟨htie y, ?_, hnone y, ?_, hprob y, ?_⟩
    · rw [Schedule.policy, ite_eq_right (hrep y)]; simp [candidate, zeroBond]
    · rw [Schedule.policy, ite_eq_left (hdef y)]
    · norm_num [candidate, debt]
