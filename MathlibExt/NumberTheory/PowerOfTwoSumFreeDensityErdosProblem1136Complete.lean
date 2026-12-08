/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Dense sets with no sum a power of two (Erdős Problem 1136)

Erdős Problem 1136: does there exist `A ⊆ ℕ` with lower density `> 1/3` such that `a + b ≠ 2^k` for
all `a, b ∈ A` and `k ≥ 0`?
-/

module

public import MathlibExt.Data.Set.Density
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1136, https://www.erdosproblems.com/1136 (status
PROVED (LEAN)). UnsolvedMath record UM-30007177 (`EP-1136`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`a = b` is allowed, as in the source (`a, b ∈ A`). Lower density is the repository's
`Set.lowerDensity`. Compared with the formal-conjectures statement `ErdosProblems/1136.lean`
(equivalent; no code imported).
-/

/-- No sum `a + b` of two elements of `A` (equal elements allowed) is a power of two `2 ^ k`,
`k ≥ 0`. -/
def AvoidsPowerOfTwoSums (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, a + b ≠ 2 ^ k

/-- Erdős Problem 1136: some `A ⊆ ℕ` of lower density greater than `1/3` has no two elements
(equal elements allowed) summing to a power of two. -/
def powerOfTwoSumFreeLowerDensityAboveThird : Prop :=
  ∃ A : Set ℕ, 1 / 3 < A.lowerDensity ∧ AvoidsPowerOfTwoSums A

/-- Period-8 witness set `{n | n % 8 ∈ {3, 6, 7}}` (the first two layers `i = 0, 1` of Müller's
construction), which has density `3/8 > 1/3` and avoids all power-of-two sums `a + b = 2^k`. -/
private def witnessSet : Set ℕ :=
  {n | n % 8 = 3 ∨ n % 8 = 6 ∨ n % 8 = 7}

private lemma avoids_witnessSet : AvoidsPowerOfTwoSums witnessSet := by
  intro a ha b hb k hsum
  simp only [witnessSet, Set.mem_ofPred_eq] at ha hb
  by_cases hk : k < 3
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> omega
  · have h8 : 8 ∣ 2 ^ k := by
      have hdecomp : 2 ^ k = 2 ^ 3 * 2 ^ (k - 3) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hdecomp]
      exact dvd_mul_right 8 _
    omega

private lemma witnessSet_ncard_ge (N : ℕ) :
    3 * (N / 8) ≤ ((witnessSet ∩ Set.univ) ∩ Set.Iio N).ncard := by
  let f : Fin (N / 8) × Fin 3 → ℕ :=
    fun p => 8 * p.1.val + if p.2.val = 0 then 3 else if p.2.val = 1 then 6 else 7
  have hf_inj : Function.Injective f := by
    intro ⟨q1, r1⟩ ⟨q2, r2⟩ heq
    have hq : q1.val = q2.val := by
      dsimp only [f] at heq
      split_ifs at heq <;> omega
    have hr : r1.val = r2.val := by
      dsimp only [f] at heq
      have hr1 := r1.isLt
      have hr2 := r2.isLt
      split_ifs at heq <;> omega
    exact Prod.ext (Fin.ext hq) (Fin.ext hr)
  let S : Finset ℕ := Finset.univ.image f
  have hS_card : S.card = 3 * (N / 8) := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hS_sub : (S : Set ℕ) ⊆ (witnessSet ∩ Set.univ) ∩ Set.Iio N := by
    intro x hx
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    rcases hx with ⟨⟨q, r⟩, rfl⟩
    refine ⟨⟨?_, trivial⟩, ?_⟩
    · simp only [witnessSet, Set.mem_ofPred_eq, f]
      split_ifs <;> omega
    · simp only [Set.mem_Iio, f]
      have hq := q.isLt
      split_ifs <;> omega
  have hfin : ((witnessSet ∩ Set.univ) ∩ Set.Iio N).Finite :=
    (Set.finite_Iio N).subset Set.inter_subset_right
  calc
    3 * (N / 8) = S.card := hS_card.symm
    _ = (S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ ((witnessSet ∩ Set.univ) ∩ Set.Iio N).ncard := Set.ncard_le_ncard hS_sub hfin

private lemma partialDensity_witnessSet_ge {N : ℕ} (hN : 128 ≤ N) :
    (17 / 48 : ℝ) ≤ witnessSet.partialDensity Set.univ N := by
  simp only [Set.partialDensity]
  have hden : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have hcoe : (Finset.range N : Set ℕ) = Set.Iio N := by
      ext x; simp
    rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]
  rw [hden]
  have hnum_nat : 3 * (N / 8) ≤ ((witnessSet ∩ Set.univ) ∩ Set.Iio N).ncard :=
    witnessSet_ncard_ge N
  have hineq_nat : 17 * N ≤ 48 * ((witnessSet ∩ Set.univ) ∩ Set.Iio N).ncard := by
    have hdiv : 17 * N ≤ 48 * (3 * (N / 8)) := by omega
    exact le_trans hdiv (Nat.mul_le_mul_left 48 hnum_nat)
  have hineq : (17 : ℝ) * (N : ℝ) ≤ 48 * (((witnessSet ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) := by
    exact_mod_cast hineq_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 48) hNpos]
  linarith

private lemma lowerDensity_witnessSet : (1 / 3 : ℝ) < witnessSet.lowerDensity := by
  have hge : (17 / 48 : ℝ) ≤ witnessSet.lowerDensity := by
    rw [Set.lowerDensity, Filter.liminf_eq]
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro x hx
      rw [Set.mem_ofPred_eq] at hx
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hx
      exact (hN N le_rfl).trans (Set.partialDensity_le_one witnessSet Set.univ N)
    · rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
      exact ⟨128, fun N hN => partialDensity_witnessSet_ge hN⟩
  linarith

/--
Resolved true: Müller showed that the set of integers congruent to `3·2^i` modulo `2^{i+2}` for some
`i ≥ 0` has density `1/2` and contains no `a, b` with `a + b` a power of two (and that `1/2` is
optimal); erdosproblems.com/1136 lists the problem as proved. Source: T. F. Bloom, Erdős Problems,
Problem #1136, https://www.erdosproblems.com/1136 (status PROVED (LEAN)); resolution: H. Müller,
Über ein additiv-zahlentheoretisches Problem von P. Erdős, Mitt. Math. Ges. Hamburg (2011), 75-78,
erdosproblems.com/1136: the integers congruent to 3·2^i modulo 2^{i+2} for some i ≥ 0 have density
1/2 and no two sum to a power of two; density 1/2 is optimal.
-/
public theorem powerOfTwoSumFreeLowerDensityAboveThird_holds :
    powerOfTwoSumFreeLowerDensityAboveThird :=
  ⟨witnessSet, lowerDensity_witnessSet, avoids_witnessSet⟩

end MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted
