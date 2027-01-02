/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
import MathlibExt.Algebra.Polynomial.RuleOfSigns
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bracketing negative-root moduli by positive roots

`MathlibExt.negative_root_norms_between_positive` treats the sign pattern with positive
end coefficients and all intermediate coefficients negative. The two key inequalities
come from the sum of the roots and the sum of their reciprocals.
-/

open Polynomial

namespace MathlibExt

private lemma two_positive_roots (p : ℝ[X]) (hd : 4 ≤ p.natDegree) (hm : p.Monic)
    (h0 : 0 < p.coeff 0) (hneg : ∀ j, 1 ≤ j → j < p.natDegree → p.coeff j < 0)
    (hsum : 0 < p.roots.sum) : (p.roots.filter (0 < ·)).card = 2 := by
  have step (k : ℕ) : (List.range (k + 1)).reverse.map p.coeff =
      p.coeff k :: (List.range k).reverse.map p.coeff := by simp [List.range_succ]
  have tail (k : ℕ) (hk : k < p.natDegree) (x : ℝ) (hx : x < 0) :
      (x :: (List.range (k + 1)).reverse.map p.coeff).signVariations = 1 := by
    induction k generalizing x with
    | zero =>
      rw [step, List.signVariations_cons_cons_of_ne_zero _ hx.ne h0.ne', sign_neg hx, sign_pos h0]
      simp
    | succ k ih =>
      have hc := hneg (k + 1) (by omega) hk
      rw [step, List.signVariations_cons_cons_of_ne_zero _ hx.ne hc.ne, sign_neg hx, sign_neg hc,
        ite_eq_left rfl, add_zero]
      exact ih (by omega) _ hc
  have hv : p.signVariations = 2 := by
    have hn := hneg (p.natDegree - 2 + 1) (by omega) (by omega)
    rw [signVariations, coeffList_of_ne_zero hm.ne_zero, step, coeff_natDegree, hm.leadingCoeff,
      show p.natDegree = p.natDegree - 2 + 1 + 1 by omega, step,
      List.signVariations_cons_cons_of_ne_zero _ one_ne_zero hn.ne, sign_pos zero_lt_one,
      sign_neg hn, tail _ (by omega) _ hn]
    decide
  have hp : 0 < p.roots.countP (0 < ·) := by
    rw [Multiset.countP_pos]
    by_contra! h
    have hl : p.roots.sum ≤ 0 := by
      simpa using Multiset.sum_map_le_sum_map (s := p.roots) id (fun _ ↦ (0 : ℝ)) h
    exact (not_lt.mpr hl) hsum
  obtain ⟨m, h⟩ := exists_signVariations_eq_roots_countP_pos_add_two_mul p
  rw [← Multiset.countP_eq_card_filter]
  omega

-- Sort the negated nonpositive roots as a multiset, keeping repeated entries.
private lemma order_roots (s : Multiset ℝ) (h0 : 0 ∉ s) (h2 : (s.filter (0 < ·)).card = 2)
    (n : ℕ) (hcard : s.card = n + 2) :
    ∃ (β α : ℝ) (γ : Fin n → ℝ), 0 < β ∧ β ≤ α ∧ Monotone γ ∧ (∀ i, 0 < γ i) ∧
      s = β ::ₘ α ::ₘ Multiset.map (fun x : ℝ ↦ -x) ↑(List.ofFn γ) := by
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp h2
  obtain ⟨β, α, hle, hpos⟩ : ∃ β α, β ≤ α ∧ s.filter (0 < ·) = {β, α} := by
    rcases le_total x y with h | h
    · exact ⟨x, y, h, hxy⟩
    · exact ⟨y, x, h, hxy.trans (Multiset.pair_comm _ _)⟩
  have hb : 0 < β := (Multiset.mem_filter.mp (show β ∈ s.filter (0 < ·) by simp [hpos])).2
  let t := s.filter fun x ↦ ¬0 < x
  have hsplit : s.filter (0 < ·) + t = s := Multiset.filter_add_not _ _
  have ht : t.card = n := by
    have hc := congrArg Multiset.card hsplit
    rw [Multiset.card_add, h2, hcard] at hc
    omega
  let l := (t.map (fun x ↦ -x)).sort (· ≤ ·)
  have hl : l.length = n := by simp [l, ht]
  rw [← hl]
  refine ⟨β, α, l.get, hb, hle, ?_, ?_, ?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact List.pairwise_iff_get.mp (Multiset.pairwise_sort _ (· ≤ ·)) i j h
  · intro i
    have hmem : l.get i ∈ t.map (fun x ↦ -x) := (Multiset.mem_sort _).mp (l.get_mem i)
    obtain ⟨r, hr, he⟩ := Multiset.mem_map.mp hmem
    obtain ⟨hrs, hrn⟩ := Multiset.mem_filter.mp hr
    have hr0 : r ≠ 0 := by rintro rfl; exact h0 hrs
    rw [← he]
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hrn) hr0)
  · rw [List.ofFn_get, show (↑l : Multiset ℝ) = t.map (fun x ↦ -x) from Multiset.sort_eq _ _]
    rw [hpos] at hsplit
    simpa [Multiset.map_map, Function.comp_def] using hsplit.symm

-- The two comparisons together force (u - β)(u - α) to be negative, even when u = v.
private lemma bracket_of_sum_bounds (u v β α : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hβ : 0 < β) (hle : β ≤ α) (hs : u + v < β + α) (hr : u⁻¹ + v⁻¹ < β⁻¹ + α⁻¹) :
    β < u ∧ u < α := by
  have hα := hβ.trans_le hle
  have hprod : β * α * (u + v) < (β + α) * (u * v) := by
    field_simp at hr
    linarith only [hr]
  -- Add the cleared reciprocal inequality to u² times the sum inequality.
  have h : (u - β) * (u - α) * (u + v) < 0 := by
    linarith only [hprod, mul_pos (sq_pos_of_pos hu) (sub_pos.mpr hs)]
  have hneg := neg_of_mul_neg_left h (add_pos hu hv).le
  rcases mul_neg_iff.mp hneg with h | h
  · exact ⟨sub_pos.mp h.1, sub_neg.mp h.2⟩
  · exact False.elim ((not_lt.mpr hle) ((sub_pos.mp h.2).trans (sub_neg.mp h.1)))

/-- Let $p$ be a monic real polynomial of degree $d\ge 4$ that splits over $\mathbb R$,
with positive constant term and strictly negative coefficients in degrees $1$ through $d-1$.
Then $p$ has two positive roots $\beta,\alpha$ and $d-2$ negative roots $-\gamma_i$, counted
with multiplicity. In increasing order of the negative-root moduli,
$$0<\beta<\gamma_1\le\cdots\le\gamma_{d-2}<\alpha.$$
The negative roots may repeat. -/
public theorem negative_root_norms_between_positive (p : ℝ[X]) (hd : 4 ≤ p.natDegree)
    (hm : p.Monic) (hs : p.Splits) (h0 : 0 < p.coeff 0)
    (hneg : ∀ j, 1 ≤ j → j < p.natDegree → p.coeff j < 0) :
    ∃ (β α : ℝ) (γ : Fin (p.natDegree - 2) → ℝ), 0 < β ∧ β ≤ α ∧ Monotone γ ∧
      (∀ i, β < γ i ∧ γ i < α) ∧ p = (X - C β) * (X - C α) * ∏ i, (X + C (γ i)) := by
  have he : 0 < p.eval 0 := by rwa [← coeff_zero_eq_eval_zero]
  have hsum : 0 < p.roots.sum := by
    have h := hneg (p.natDegree - 1) (by omega) (by omega)
    rw [← nextCoeff_of_natDegree_pos (by omega), hs.nextCoeff_eq_neg_sum_roots_of_monic hm,
      neg_lt_zero] at h
    exact h
  have hrec : (p.roots.map (fun x ↦ 1 / (0 - x))).sum < 0 := by
    rw [← hs.eval_derivative_div_eval_of_ne_zero he.ne']
    apply div_neg_of_neg_of_pos _ he
    simp only [← coeff_zero_eq_eval_zero, coeff_derivative, Nat.cast_zero, zero_add, mul_one]
    exact hneg 1 le_rfl (by omega)
  have hz : 0 ∉ p.roots := fun h ↦ he.ne' ((mem_roots hm.ne_zero).mp h)
  have hcount := two_positive_roots p hd hm h0 hneg hsum
  obtain ⟨β, α, γ, hβ, hle, hmono, hg, hr⟩ := order_roots p.roots hz hcount (p.natDegree - 2)
    (by rw [← hs.natDegree_eq_card_roots]; omega)
  refine ⟨β, α, γ, hβ, hle, hmono, ?_, ?_⟩
  · rw [hr] at hsum hrec
    simp only [Multiset.map_coe, List.map_ofFn, Function.comp_def, Multiset.cons_coe,
      Multiset.sum_coe, List.sum_cons, List.sum_ofFn, Finset.sum_neg_distrib, zero_sub,
      one_div, inv_neg, List.map_cons, neg_neg] at hsum hrec
    have hs' : (∑ i, γ i) < β + α := by linarith only [hsum]
    have hr' : (∑ i, (γ i)⁻¹) < β⁻¹ + α⁻¹ := by linarith only [hrec]
    intro i
    -- Choose two positions, not two different moduli. In degree four these are all the terms.
    let _ : Nontrivial (Fin (p.natDegree - 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hji⟩ := exists_ne i
    apply bracket_of_sum_bounds (γ i) (γ j) β α (hg i) (hg j) hβ hle
    · rw [← Finset.sum_pair (f := γ) hji.symm]
      exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ ↦ (hg k).le)) hs'
    · rw [← Finset.sum_pair (f := fun k ↦ (γ k)⁻¹) hji.symm]
      exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ ↦ (inv_pos.mpr (hg k)).le)) hr'
  · have hp := hs.eq_prod_roots_of_monic hm
    rw [hr] at hp
    simpa [List.map_ofFn, List.prod_ofFn, Function.comp_def, mul_assoc] using hp

end MathlibExt
