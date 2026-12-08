/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GrowthFunctionLocalConvexityKourovka5Problem2Complete
import Mathlib.Data.Int.Interval

namespace MathlibExt.GroupTheory.GrowthFunctionLocalConvexityKourovka5Problem2CompleteTest

open MathlibExt.GroupTheory.GrowthFunctionLocalConvexityKourovka5Problem2Wanted

/-- Positive test: `growthFunctionLocallyConvex_refuted` directly refutes
`growthFunctionLocallyConvex`. -/
example : ¬ growthFunctionLocallyConvex :=
  growthFunctionLocallyConvex_refuted

/-- Positive test: assuming `growthFunctionLocallyConvex` yields a contradiction. -/
example (h : growthFunctionLocallyConvex) : False :=
  growthFunctionLocallyConvex_refuted h

/-- Negative boundary test: local convexity DOES hold for the infinite cyclic group
`Multiplicative ℤ` with its standard single generator (its growth function is `2n + 1`, so
`2 f(n) = f(n - 1) + f(n + 1)` for all `n ≥ 1`), showing that a counterexample requires a
non-cyclic / oscillating group. -/
example :
    ∃ (P : Group.Generators (Multiplicative ℤ) Unit),
      ∀ n ≥ 1, 2 * P.growth n ≤ P.growth (n - 1) + P.growth (n + 1) := by
  let P : Group.Generators (Multiplicative ℤ) Unit :=
    { val := fun _ => Multiplicative.ofAdd (1 : ℤ)
      closure_eq_top := by
        rw [eq_top_iff]
        intro g _
        have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (Set.range fun _ : Unit =>
            Multiplicative.ofAdd (1 : ℤ)) := Subgroup.subset_closure ⟨(), rfl⟩
        have hz := Subgroup.zpow_mem _ hmem (Multiplicative.toAdd g)
        simpa [← ofAdd_zsmul] using hz }
  have hwl : ∀ g : Multiplicative ℤ, P.wordLength g = (Multiplicative.toAdd g).natAbs := by
    intro g
    apply le_antisymm
    · rw [Group.Generators.wordLength_le_iff]
      set z : ℤ := Multiplicative.toAdd g
      by_cases hz : 0 ≤ z
      · refine ⟨List.replicate z.natAbs ((), true), by simp, ?_⟩
        have hprod : ∀ m : ℕ, P.wordProd (List.replicate m ((), true)) =
            Multiplicative.ofAdd (m : ℤ) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [List.replicate_succ, ← List.singleton_append, Group.Generators.wordProd_append,
              Group.Generators.wordProd_singleton, ih]
            simp [P, ← ofAdd_add]
            omega
        rw [hprod, Int.natAbs_of_nonneg hz]
        rfl
      · refine ⟨List.replicate z.natAbs ((), false), by simp, ?_⟩
        have hprod : ∀ m : ℕ, P.wordProd (List.replicate m ((), false)) =
            Multiplicative.ofAdd (-(m : ℤ)) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [List.replicate_succ, ← List.singleton_append, Group.Generators.wordProd_append,
              Group.Generators.wordProd_singleton, ih]
            simp [P, ← ofAdd_neg, ← ofAdd_add]
        rw [hprod]
        have hneg : -(z.natAbs : ℤ) = z := by omega
        rw [hneg]
        rfl
    · obtain ⟨l, hlen, hprod⟩ := (P.wordLength_le_iff g).mp le_rfl
      have hbound : ∀ l : List (Unit × Bool),
          (Multiplicative.toAdd (P.wordProd l)).natAbs ≤ l.length := by
        intro l
        induction l with
        | nil => simp
        | cons p l ih =>
          rw [← List.singleton_append, Group.Generators.wordProd_append,
            Group.Generators.wordProd_singleton, List.length_append, List.length_singleton]
          cases p.2 <;> simp [P] at ih ⊢ <;> omega
      exact (hprod ▸ hbound l).trans hlen
  have hgrowth : ∀ n : ℕ, P.growth n = 2 * n + 1 := by
    intro n
    unfold Group.Generators.growth
    have heq : {g : Multiplicative ℤ // P.wordLength g ≤ n} ≃
        {z : ℤ // z ∈ Finset.Icc (-(n : ℤ)) n} :=
      { toFun := fun ⟨g, hg⟩ => ⟨Multiplicative.toAdd g, by
          rw [hwl] at hg; simp only [Finset.mem_Icc]; omega⟩
        invFun := fun ⟨z, hz⟩ => ⟨Multiplicative.ofAdd z, by
          rw [hwl]; simp only [Finset.mem_Icc] at hz; simp; omega⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    omega
  refine ⟨P, fun n hn => ?_⟩
  rw [hgrowth, hgrowth, hgrowth]
  omega

end MathlibExt.GroupTheory.GrowthFunctionLocalConvexityKourovka5Problem2CompleteTest
