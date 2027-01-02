/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.LinearCombination
import MathlibExt.GroupTheory.WeakChainConditionsKourovka10Problem14MaximalImpliesWeakMinimalRefuted

/-!
# The maximal condition and the weak minimal condition

Consequences of `maximalImpliesWeakMinimal_refuted`, together with examples of abelian groups
satisfying or failing the weak minimal condition.
-/

open MathlibExt.GroupTheory.WeakChainConditionsKourovka10Problem14Wanted

namespace MathlibExtTest.GroupTheory.WeakChainConditionsKourovka10Problem14MaximalImpliesWeakMinimalRefuted

/-- Some infinite group in which ascending chains of subgroups become constant has a strictly
descending sequence of subgroups with infinite indices. -/
example : ∃ (G : Type) (_ : Group G), Infinite G ∧
    (∀ f : ℕ →o Subgroup G, ∃ n, ∀ m, n ≤ m → f n = f m) ∧
    ∃ H : ℕ → Subgroup G, StrictAnti H ∧ ∀ i, (H (i + 1)).relIndex (H i) = 0 := by
  have h := maximalImpliesWeakMinimal_refuted
  simp only [maximalImpliesWeakMinimal, WeakMinimalCondition, not_forall, not_not] at h
  obtain ⟨G, _, hG, H, hH⟩ := h
  have hlt : ∀ i, H (i + 1) < H i := fun i => (hH i).1.lt_of_ne fun e => by
    have h1 := (hH i).2
    rw [e, Subgroup.relIndex_self] at h1
    exact one_ne_zero h1
  refine ⟨G, inferInstance, ?_, wellFoundedGT_iff_monotone_chain_condition.1 hG, H,
    strictAnti_nat_of_succ_lt hlt, fun i => (hH i).2⟩
  by_contra hfin
  have : Finite G := not_infinite_iff_finite.1 hfin
  exact Subgroup.index_ne_zero_of_finite (hH 0).2

/-- The maximal condition on subgroups does not imply the minimal condition on subgroups, even up
to finite index. -/
example : ¬ ∀ (G : Type) [Group G], WellFoundedGT (Subgroup G) →
    ∀ H : ℕ → Subgroup G, Antitone H → ∃ i, (H (i + 1)).relIndex (H i) ≠ 0 := by
  intro h
  refine maximalImpliesWeakMinimal_refuted fun G _ hG => ?_
  rintro ⟨H, hH⟩
  obtain ⟨i, hi⟩ := h G hG H (antitone_nat_of_succ_le fun i => (hH i).1)
  exact hi (hH i).2

/-- The infinite cyclic group satisfies the weak minimal condition, although the subgroups of
`2 ^ i`-th powers form an infinite strictly descending chain. So a chain with infinite indices is
needed. -/
example : WeakMinimalCondition (Multiplicative ℤ) := by
  rintro ⟨H, hH⟩
  have h1 : H 1 = ⊥ := by
    by_contra hne
    obtain ⟨x, hx, hx1⟩ := (Subgroup.bot_or_exists_ne_one (H 1)).resolve_left hne
    have h2 : (Subgroup.zpowers x).index ≠ 0 := by
      have h3 : (Subgroup.zpowers x).index = (AddSubgroup.zmultiples x.toAdd).index := rfl
      rw [h3, Int.index_zmultiples, Int.natAbs_ne_zero]
      exact hx1
    have h5 : (H 1).index ≠ 0 := fun e => h2 (Nat.eq_zero_of_zero_dvd
      (e ▸ Subgroup.index_dvd_of_le (Subgroup.zpowers_le.2 hx)))
    exact h5 (Nat.eq_zero_of_zero_dvd ((hH 0).2 ▸ Subgroup.relIndex_dvd_index_of_normal _ _))
  have h2 := (hH 1).2
  rw [h1, Subgroup.relIndex_bot_right] at h2
  exact one_ne_zero h2

/-- The chain of `2 ^ i`-th powers in the infinite cyclic group is strictly descending. -/
example : StrictAnti fun i : ℕ =>
    Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ i)) := by
  refine strictAnti_nat_of_succ_lt fun i => lt_of_le_not_ge ?_ fun h => ?_
  · refine Subgroup.zpowers_le.2 ⟨2, ?_⟩
    change Multiplicative.ofAdd ((2 : ℤ) • (2 : ℤ) ^ i) = _
    rw [smul_eq_mul, pow_succ, mul_comm]
  · obtain ⟨k, hk⟩ := Subgroup.zpowers_le.1 h
    have hk : k * 2 ^ (i + 1) = (2 : ℤ) ^ i := congrArg Multiplicative.toAdd hk
    have h1 : (2 : ℤ) ^ i * (k * 2 - 1) = 0 := by
      rw [pow_succ] at hk
      linear_combination hk
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact pow_ne_zero i two_ne_zero h2
    · omega

/-- The commutative group `Multiplicative (ℕ → ℤ)` fails the weak minimal condition: the integer
sequences vanishing below `i` form a descending chain with infinite relative indices. -/
example : ¬ WeakMinimalCondition (Multiplicative (ℕ → ℤ)) := by
  refine fun h => h ⟨fun i =>
    { carrier := {f | ∀ j < i, Multiplicative.toAdd f j = 0}
      one_mem' := fun j _ => rfl
      mul_mem' := fun {a b} ha hb j hj => by
        change Multiplicative.toAdd a j + Multiplicative.toAdd b j = 0
        rw [ha j hj, hb j hj, add_zero]
      inv_mem' := fun {a} ha j hj => by
        change -Multiplicative.toAdd a j = 0
        rw [ha j hj, neg_zero] },
    fun i => ⟨fun f hf j hj => hf j (hj.trans (Nat.lt_succ_self i)), ?_⟩⟩
  by_contra hne
  have hsingle : ∀ j < i, (Pi.single i 1 : ℕ → ℤ) j = 0 := fun j hj => Pi.single_eq_of_ne hj.ne _
  obtain ⟨m, hm, -, hmem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hne
    (a := Multiplicative.ofAdd (Pi.single i 1 : ℕ → ℤ)) hsingle
  have h1 : m • (Pi.single i 1 : ℕ → ℤ) i = 0 := hmem.1 i (Nat.lt_succ_self i)
  rw [Pi.single_eq_same, nsmul_eq_mul, mul_one] at h1
  omega

end MathlibExtTest.GroupTheory.WeakChainConditionsKourovka10Problem14MaximalImpliesWeakMinimalRefuted
