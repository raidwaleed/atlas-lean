/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ConsumerTheory.DemandRank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

open Economics.DemandRank Set

private def twoGoods (x : Price 2 → ℝ → Fin 2 → ℝ) : System 2 where
  goods := le_rfl
  income := Ioo 0 3
  nonempty := ⟨1, by norm_num⟩
  pos := fun _ hm => hm.1
  interval := ordConnected_Ioo
  isOpen := isOpen_Ioo
  demand := fun p m => x p m.val

-- Spending the whole income on the first good gives a nonzero, rank-one system.
example :
    let D := twoGoods fun p m => ![m / p.val 0, 0]
    D.rank = 1 ∧ ∃ b : Price 2 → Fin 2 → ℝ, (∀ p m, D.demand p m = m.val • b p) ∧
      ∀ p, p.val ⬝ᵥ b p = 1 := by
  intro D
  have walras (p : Price 2) (m : D.income) : p.val ⬝ᵥ D.demand p m = m.val := by
    rw [dotProduct, Fin.sum_univ_two]
    change p.val 0 * (m.val / p.val 0) + p.val 1 * 0 = m.val
    rw [mul_div_cancel₀ _ (p.property 0).ne', mul_zero, add_zero]
  have bound : D.rank ≤ 1 := by
    apply (D.rank_le_iff 1).mpr
    intro p
    refine ⟨fun _ => ![(p.val 0)⁻¹, 0], fun _ m => m.val, fun m => ?_⟩
    rw [Fin.sum_univ_one]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact div_eq_mul_inv _ _
    · simp [D, twoGoods]
  have hr : D.rank = 1 := by
    by_contra h
    have hz : D.rank ≤ 0 := by omega
    let p : Price 2 := ⟨fun _ => 1, fun _ => zero_lt_one⟩
    let m : D.income := ⟨1, by change (1 : ℝ) ∈ Ioo 0 3; norm_num⟩
    obtain ⟨a, g, hsum⟩ := (D.rank_le_iff 0).mp hz p
    have he := walras p m
    rw [hsum] at he
    simp [m] at he
  exact ⟨hr, D.rank_one_walras walras hr⟩

-- The constant and identity functions are independent on the income interval.
example : (twoGoods fun _ m => ![1, m]).rank = 2 := by
  let D := twoGoods fun _ m => ![1, m]
  obtain ⟨p, hp⟩ := D.rank_spec.1
  have li : LinearIndependent ℝ (D.engel p) := by
    let s : D.income := ⟨1, by change (1 : ℝ) ∈ Ioo 0 3; norm_num⟩
    let t : D.income := ⟨2, by change (2 : ℝ) ∈ Ioo 0 3; norm_num⟩
    refine linearIndependent_fin2.mpr ⟨fun h => one_ne_zero (congrFun h s), ?_⟩
    intro a h
    have hs : a * 1 = 1 := congrFun h s
    have ht : a * 2 = 1 := congrFun h t
    linarith
  exact hp.symm.trans ((finrank_span_eq_card li).trans (Fintype.card_fin 2))

-- With no common factors, a single household cannot change total demand from the empty sum.
example {n : ℕ} (D : System n) (h : D.Gorman 0) (p : Price n) (m : D.income) :
    D.demand p m = 0 := by
  obtain ⟨φ, he⟩ := D.common_statistics h
  simpa using he (fun _ : Fin 1 => m) (fun _ : Fin 0 => m) (fun k => Fin.elim0 k) p

-- A separate generator for each price does not give a common one.
example : ∃ D : System 2, (∀ p, ∃ (a : Fin 2 → ℝ) (g : D.income → ℝ),
    ∀ m, D.demand p m = g m • a) ∧ ¬D.Gorman 1 := by
  obtain ⟨D, hr, hmin⟩ := System.exists_rank_one_least_gorman_two
  refine ⟨D, fun p => ?_, fun h => (by decide : ¬2 ≤ (1 : ℕ)) (hmin.2 h)⟩
  obtain ⟨a, g, h⟩ := (D.rank_le_iff 1).mp hr.le p
  exact ⟨a 0, g 0, fun m => (h m).trans (Fin.sum_univ_one _)⟩
