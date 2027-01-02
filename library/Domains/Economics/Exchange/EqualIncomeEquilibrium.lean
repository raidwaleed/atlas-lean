/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.BudgetSet
public import Domains.Economics.Preference.Basic
import Domains.Economics.Consumer.DemandHomogeneity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Competitive equilibrium from equal incomes

Agents compare their assigned bundles with every affordable nonnegative bundle. Aggregate
supply constrains the allocation, not the bundles an agent may consider at posted prices.
-/

namespace MathlibExt.Economics.Exchange

open PreferenceRelation

variable {n m : ℕ}

/-- The common budget for `n` agents, aggregate endowment `ω` and prices `p` consists of
all nonnegative bundles costing at most `p ⬝ᵥ ω / n`. There is no upper bound by supply. -/
@[expose] public noncomputable def commonIncomeBudget (n : ℕ) (ω p : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Consumer.budgetSet {y | 0 ≤ y} p ((p ⬝ᵥ ω) / n)

/-- The weak preference `r` is complete and transitive on nonnegative bundles, and `z` belongs
to the menu `B` and is weakly preferred to every bundle in it. No preference axiom is imposed
outside the nonnegative orthant. -/
@[expose] public def rationalDemand (r : (Fin m → ℝ) → (Fin m → ℝ) → Prop)
    (B : Set (Fin m → ℝ)) (z : Fin m → ℝ) : Prop :=
  (∀ y z, 0 ≤ y → 0 ≤ z → r y z ∨ r z y) ∧
  (∀ y z w, 0 ≤ y → 0 ≤ z → 0 ≤ w → r y z → r z w → r y w) ∧
  z ∈ choice r B

/-- A competitive equilibrium from equal incomes for `n ≥ 1` agents and `m ≥ 1` divisible goods.
The endowment `ω` and prices `p` are nonnegative, and `p ⬝ᵥ ω > 0` excludes a zero endowment.
The bundles sum exactly to `ω`. Each preference is complete and transitive on nonnegative
bundles. Each assigned bundle is in the common budget set of nonnegative bundles costing at
most `p ⬝ᵥ ω / n`, and its recipient weakly prefers it to every bundle in that set. -/
@[expose] public def equalIncomeEquilibrium
    (R : Fin n → (Fin m → ℝ) → (Fin m → ℝ) → Prop)
    (ω p : Fin m → ℝ) (x : Fin n → Fin m → ℝ) : Prop :=
  0 < n ∧ 0 < m ∧ (∀ j, 0 ≤ ω j ∧ 0 ≤ p j) ∧ 0 < p ⬝ᵥ ω ∧ (∑ i, x i) = ω ∧
    ∀ i, rationalDemand (R i) (commonIncomeBudget n ω p) (x i)

/-- An allocation is a competitive allocation from equal incomes if some price vector supports
it as an exact equilibrium for the given preferences and endowment. -/
@[expose] public def equalIncomeAllocation
    (R : Fin n → (Fin m → ℝ) → (Fin m → ℝ) → Prop)
    (ω : Fin m → ℝ) (x : Fin n → Fin m → ℝ) : Prop :=
  ∃ p, equalIncomeEquilibrium R ω p x

/-- The free-disposal variant of `equalIncomeEquilibrium` keeps the same positive numbers of
agents and goods, nonnegative endowment and prices of positive total value, and rational choices
from the same common budget. Aggregate consumption cannot exceed supply in any good, and any
good with excess supply must have price zero. -/
@[expose] public def equalIncomeEquilibriumWithDisposal
    (R : Fin n → (Fin m → ℝ) → (Fin m → ℝ) → Prop)
    (ω p : Fin m → ℝ) (x : Fin n → Fin m → ℝ) : Prop :=
  0 < n ∧ 0 < m ∧ (∀ j, 0 ≤ ω j ∧ 0 ≤ p j) ∧ 0 < p ⬝ᵥ ω ∧
    (∑ i, x i) ≤ ω ∧ (∀ k, (∑ i, x i) k < ω k → p k = 0) ∧
    ∀ i, rationalDemand (R i) (commonIncomeBudget n ω p) (x i)

variable {R : Fin n → (Fin m → ℝ) → (Fin m → ℝ) → Prop}
  {ω p : Fin m → ℝ} {x : Fin n → Fin m → ℝ}

/-- When two agents choose greatest elements of the same menu under their respective weak
preferences, the first does not strictly prefer the second agent's choice. -/
public theorem no_envy_of_common_choice {α : Type*} {r s : α → α → Prop} {B : Set α} {u v : α}
    (hu : u ∈ choice r B) (hv : v ∈ choice s B) : ¬ StrictPref r v u :=
  fun h => h.2 (hu.2 v hv.1)

/-- In any allocation supported by an exact equal-income equilibrium, no agent strictly
prefers another agent's bundle to their own. -/
public theorem equalIncomeAllocation.no_envy (h : equalIncomeAllocation R ω x) (i j : Fin n) :
    ¬ StrictPref (R i) (x j) (x i) := by
  obtain ⟨p, _, _, _, _, _, hd⟩ := h
  exact no_envy_of_common_choice (hd i).2.2 (hd j).2.2

/-- Exact clearing is sufficient for the free-disposal convention at the same prices,
endowment, preferences and allocation. -/
public theorem equalIncomeEquilibrium.withDisposal (h : equalIncomeEquilibrium R ω p x) :
    equalIncomeEquilibriumWithDisposal R ω p x := by
  obtain ⟨hn, hm, hp, hv, hx, hd⟩ := h
  exact ⟨hn, hm, hp, hv, hx.le, by rw [hx]; simp, hd⟩

/-- In an exact equal-income equilibrium, each agent spends exactly the common income,
even if some goods are free and the preferences allow indifference. -/
public theorem equalIncomeEquilibrium.budget_binds (h : equalIncomeEquilibrium R ω p x)
    (i : Fin n) : p ⬝ᵥ x i = (p ⬝ᵥ ω) / n := by
  obtain ⟨hn, _, _, _, hx, hd⟩ := h
  have hle (j : Fin n) : p ⬝ᵥ x j ≤ (p ⬝ᵥ ω) / n := (hd j).2.2.1.2
  have hsum : (∑ j, p ⬝ᵥ x j) = ∑ _ : Fin n, (p ⬝ᵥ ω) / n := by
    rw [← dotProduct_sum, hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i)

/-- For a positive number `n` of agents, equal endowments `ω/n` sum to `ω` and give each
agent exactly the common budget set at any prices `p`. -/
public theorem commonIncomeBudget_equalSplit (hn : 0 < n) (ω p : Fin m → ℝ) :
    let e := (n : ℝ)⁻¹ • ω
    (∑ _ : Fin n, e) = ω ∧
      commonIncomeBudget n ω p = Consumer.budgetSet {y | 0 ≤ y} p (p ⬝ᵥ e) := by
  intro e
  constructor
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne') ω
  · unfold e
    rw [commonIncomeBudget, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]

/-- Scaling all prices by a positive real preserves and reflects exact equal-income
equilibrium for any fixed preferences, endowment and allocation. -/
public theorem equalIncomeEquilibrium_smul_iff {c : ℝ} (hc : 0 < c) :
    equalIncomeEquilibrium R ω (c • p) x ↔ equalIncomeEquilibrium R ω p x := by
  have hB : commonIncomeBudget n ω (c • p) = commonIncomeBudget n ω p := by
    rw [commonIncomeBudget, smul_dotProduct, smul_eq_mul, mul_div_assoc]
    exact _root_.Economics.Consumer.budgetSet_smul _ hc _ _
  simp only [equalIncomeEquilibrium, hB, Pi.smul_apply, smul_eq_mul,
    mul_nonneg_iff_of_pos_left hc, smul_dotProduct, mul_pos_iff_of_pos_left hc]

/-- Every exact equal-income equilibrium admits a positive rescaling of its own prices
that supports the same allocation and gives each agent income one. -/
public theorem equalIncomeEquilibrium.normalize (h : equalIncomeEquilibrium R ω p x) :
    ∃ c : ℝ, 0 < c ∧ equalIncomeEquilibrium R ω (c • p) x ∧ ((c • p) ⬝ᵥ ω) / n = 1 := by
  have hi : 0 < (p ⬝ᵥ ω) / n := div_pos h.2.2.2.1 (Nat.cast_pos.mpr h.1)
  have hc := inv_pos.mpr hi
  refine ⟨_, hc, (equalIncomeEquilibrium_smul_iff hc).2 h, ?_⟩
  rw [smul_dotProduct, smul_eq_mul, mul_div_assoc, inv_mul_cancel₀ hi.ne']

end MathlibExt.Economics.Exchange
