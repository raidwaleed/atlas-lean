/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NondecreasingDyckSubwords
import all MathlibExt.Combinatorics.Enumerative.NondecreasingDyckSubwords
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# The subword `DDU` in non-decreasing Dyck paths

This module proves the bivariate generating function, univariate generating function, and
Fibonacci–Lucas closed form for the subword `DDU` in non-decreasing Dyck paths (Flórez, Junes,
Montoya, and Ramírez, *Counting Subwords in Non-Decreasing Dyck Paths*, Journal of Integer
Sequences 28 (2025), Article 25.1.6, Theorem 9).
-/

namespace MetaMathlibExt

open DyckStep

/-- The variable `x` of the bivariate generating functions. -/
local notation "𝒙" => (PowerSeries.X : PowerSeries (Polynomial ℤ))
/-- The variable `y` of the bivariate generating functions, a constant in `ℤ[y]`. -/
local notation "𝒚" => PowerSeries.C (Polynomial.X : Polynomial ℤ)
/-- The variable `x` of the univariate generating functions. -/
local notation "𝒛" => (PowerSeries.X : PowerSeries ℤ)

namespace NondecreasingDyckSubwordsComplete

open PowerSeries nondecreasingDyck_subword_UUU nondecreasingDyck_subword_DU

private lemma nest_add_ne_zero (p q : DyckWord) : p.nest + q ≠ 0 := by
  intro h
  have := congrArg DyckWord.semilength h
  simp at this

private lemma toList_nest_add (p q : DyckWord) :
    (p.nest + q).toList = U :: (p.toList ++ D :: q.toList) := by
  change (U :: p.toList ++ [D]) ++ q.toList = U :: (p.toList ++ D :: q.toList)
  simp [List.append_assoc]

private lemma toList_ne_nil {p : DyckWord} (hp : p ≠ 0) : p.toList ≠ [] := by
  intro h
  exact hp (DyckWord.ext h)

private lemma head?_eq_some_U {p : DyckWord} (hp : p ≠ 0) : p.toList[0]? = some U := by
  have hne := toList_ne_nil hp
  have hh := p.head_eq_U hne
  rcases h : p.toList with _ | ⟨a, t⟩
  · exact (hne h).elim
  · simp only [h, List.head_cons] at hh
    simp [hh]

private lemma getLast?_eq_some_D {p : DyckWord} (hp : p ≠ 0) : p.toList.getLast? = some D := by
  have hne := toList_ne_nil hp
  rw [List.getLast?_eq_some_getLast hne, p.getLast_eq_D hne]

private lemma dyckSubwordCount_cons (w : List DyckStep) (s : DyckStep) (l : List DyckStep) :
    dyckSubwordCount w (s :: l) =
      dyckSubwordCount w l + (if w.isPrefixOf (s :: l) then 1 else 0) := by
  simp only [dyckSubwordCount, List.tails_cons, List.countP_cons]

private lemma count_DDU_append_D (l q : List DyckStep) (hq : q[0]? ≠ some D) :
    dyckSubwordCount [D, D, U] (l ++ D :: q) =
      dyckSubwordCount [D, D, U] l + dyckSubwordCount [D, D, U] q +
        (if l.getLast? = some D ∧ q[0]? = some U then 1 else 0) := by
  induction l with
  | nil =>
    rw [List.nil_append, dyckSubwordCount_cons]
    have hD : [D, D, U].isPrefixOf (D :: q) = false := by
      cases q with
      | nil => rfl
      | cons a t =>
        cases a with
        | U => rfl
        | D => exact (hq rfl).elim
    simp [hD, show dyckSubwordCount [D, D, U] [] = 0 from rfl]
  | cons s t ih =>
    cases t with
    | nil =>
      rw [List.singleton_append, dyckSubwordCount_cons, dyckSubwordCount_cons]
      have hD : [D, D, U].isPrefixOf (D :: q) = false := by
        cases q with
        | nil => rfl
        | cons a t =>
          cases a with
          | U => rfl
          | D => exact (hq rfl).elim
      have h1 : dyckSubwordCount [D, D, U] [s] = 0 := by cases s <;> decide
      have hs : [D, D, U].isPrefixOf (s :: D :: q) = decide (s = D ∧ q[0]? = some U) := by
        cases q with
        | nil => cases s <;> rfl
        | cons a t => cases s <;> cases a <;> rfl
      rw [hD, h1, hs]
      simp only [List.getLast?_singleton, Option.some.injEq, Bool.false_eq_true, ↓reduceIte,
        add_zero, zero_add, decide_eq_true_eq]
    | cons u us =>
      cases us with
      | nil =>
        have hpre : [D, D, U].isPrefixOf (s :: ([u] ++ D :: q)) = false := by
          cases s <;> cases u <;> rfl
        have h1 : dyckSubwordCount [D, D, U] [s, u] = 0 := by cases s <;> cases u <;> decide
        have h2 : dyckSubwordCount [D, D, U] [u] = 0 := by cases u <;> decide
        rw [List.cons_append, dyckSubwordCount_cons, hpre, h1, ih, h2]
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Bool.false_eq_true,
          ↓reduceIte, add_zero, zero_add]
        rfl
      | cons v vs =>
        have hpre : [D, D, U].isPrefixOf (s :: (u :: v :: vs ++ D :: q)) =
            [D, D, U].isPrefixOf (s :: u :: v :: vs) := by
          cases s <;> cases u <;> cases v <;> rfl
        have hlast : (s :: u :: v :: vs).getLast? = (u :: v :: vs).getLast? := by simp
        rw [List.cons_append, dyckSubwordCount_cons,
          dyckSubwordCount_cons [D, D, U] s (u :: v :: vs), hpre, hlast, ih]
        omega

private lemma count_node (p q : DyckWord) :
    dyckSubwordCount [D, D, U] (p.nest + q).toList =
      dyckSubwordCount [D, D, U] p.toList + dyckSubwordCount [D, D, U] q.toList +
        (if p ≠ 0 ∧ q ≠ 0 then 1 else 0) := by
  have hqD : q.toList[0]? ≠ some D := by
    by_cases hq : q = 0
    · subst hq; simp [show (0 : DyckWord).toList = [] from rfl]
    · rw [head?_eq_some_U hq]; simp
  rw [toList_nest_add, dyckSubwordCount_cons]
  have hU : [D, D, U].isPrefixOf (U :: (p.toList ++ D :: q.toList)) = false := rfl
  simp only [hU, Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [count_DDU_append_D p.toList q.toList hqD]
  have hcond : (p.toList.getLast? = some D ∧ q.toList[0]? = some U) ↔ (p ≠ 0 ∧ q ≠ 0) := by
    constructor
    · rintro ⟨hp, hq⟩
      exact ⟨fun h => by simp [h, show (0 : DyckWord).toList = [] from rfl] at hp,
        fun h => by simp [h, show (0 : DyckWord).toList = [] from rfl] at hq⟩
    · rintro ⟨hp, hq⟩
      exact ⟨getLast?_eq_some_D hp, head?_eq_some_U hq⟩
  simp only [hcond]

private lemma count_flat_tree (t : BinaryTree Unit)
    (hfl : valleys 0 (DyckWord.ofTree t).toList = []) :
    dyckSubwordCount [D, D, U] (DyckWord.ofTree t).toList = 0 := by
  induction t with
  | nil => rfl
  | node _ l r ihl _ =>
    change valleys 0 ((DyckWord.ofTree l).nest + DyckWord.ofTree r).toList = [] at hfl
    rw [flat_node] at hfl
    rcases hfl with ⟨hl, hr⟩
    change dyckSubwordCount [D, D, U] ((DyckWord.ofTree l).nest + DyckWord.ofTree r).toList = 0
    simp only [count_node, hr, ne_eq, not_true_eq_false, and_false, ↓reduceIte, ihl hl]
    rfl

private lemma count_flat (p : DyckWord) (hfl : valleys 0 p.toList = []) :
    dyckSubwordCount [D, D, U] p.toList = 0 := by
  rw [← DyckWord.ofTree_toTree p] at hfl ⊢
  exact count_flat_tree p.toTree hfl

local notation "F" => nondecreasingDyckSubwordBivariateGF [D, D, U]
local notation "T" => nondecreasingDyckSubwordTotalGF [D, D, U]

private noncomputable def nonEmptyPyr (p : DyckWord) : Polynomial ℤ :=
  if p = 0 then 0 else pyramidWeight p

private lemma weight_node (p q : DyckWord) :
    rightWeight [D, D, U] (p.nest + q) =
      (if IsNondecreasingDyckPath p then Polynomial.X ^ dyckSubwordCount [D, D, U] p.toList else 0)
        * emptyWeight q +
      (emptyWeight p + Polynomial.X * nonEmptyPyr p) * rightWeight [D, D, U] q := by
  simp only [rightWeight, nest_add_ne_zero, ite_false, good_node, count_node, emptyWeight,
    nonEmptyPyr, pyramidWeight]
  by_cases hq : q = 0
  · subst q
    simp [show dyckSubwordCount [D, D, U] (0 : DyckWord).toList = 0 from rfl]
  · simp only [hq, ite_false, mul_zero, zero_add]
    by_cases hp : p = 0
    · subst p
      simp [show valleys 0 (0 : DyckWord).toList = [] from rfl,
        show dyckSubwordCount [D, D, U] (0 : DyckWord).toList = 0 from rfl]
    · simp only [hp, ite_false, zero_add, ne_eq, not_false_eq_true]
      by_cases hfl : valleys 0 p.toList = []
      · simp only [hfl, ite_true, true_and, count_flat p hfl, zero_add]
        split_ifs <;> ring
      · simp [hfl]

private lemma enum_nonEmptyPyr : enumerator nonEmptyPyr = enumerator pyramidWeight - 1 := by
  rw [← enum_empty]
  ext1 n
  cases n with
  | zero =>
    simp only [enumerator, coeff_mk, map_sub, BinaryTree.treesOfNumNodesEq_zero,
      Finset.sum_singleton, nonEmptyPyr, pyramidWeight, emptyWeight, DyckWord.ofTree,
      ↓reduceIte, show valleys 0 (0 : DyckWord).toList = [] from rfl, sub_self]
  | succ n =>
    rw [enum_paths, map_sub, enum_paths, enum_paths, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : p.val ≠ 0 := fun h => by simpa [h] using p.property
    simp [nonEmptyPyr, emptyWeight, hp]

private lemma bivariate_DDU :
    (1 - 3 * 𝒙 + 𝒙 ^ 2 * (2 - 𝒚)) * F = (1 - 𝒙) * 𝒙 := by
  have hnode := enum_node (rightWeight [D, D, U])
    (fun p => if IsNondecreasingDyckPath p then Polynomial.X ^ dyckSubwordCount [D, D, U] p.toList
      else 0)
    emptyWeight
    (fun p => emptyWeight p + Polynomial.X * nonEmptyPyr p)
    (rightWeight [D, D, U])
    weight_node
  have hsum : enumerator (fun p => emptyWeight p + Polynomial.X * nonEmptyPyr p) =
      1 + 𝒚 * (enumerator pyramidWeight - 1) := by
    rw [← enum_nonEmptyPyr, ← enum_empty]
    ext1 n
    simp only [enumerator, coeff_mk, map_add, coeff_C_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [show rightWeight [D, D, U] 0 = 0 from by simp [rightWeight], map_zero, zero_add,
    enum_right, enum_empty, mul_one, enum_good_zero [D, D, U] (by decide), hsum] at hnode
  have hpyr := pyramid_series
  linear_combination (1 - 𝒙) * hnode + 𝒙 * 𝒚 * F * hpyr

private lemma totalGF_DDU :
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * T = (1 - 𝒛) * 𝒛 ^ 3 := by
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * 1) +
      𝒙 * (F + F + F) - 𝒙 * (𝒙 * (F + F)) + 𝒙 * (𝒙 * (𝒚 * F)) := by
    linear_combination bivariate_DDU
  have e := congrArg value h
  simp [value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg slope h
  simp only [slope_sub, slope_add, slope_X, slope_Y, slope_one,
    slope_F [D, D, U] (by decide +kernel)] at d
  linear_combination (1 - 3 * 𝒛 + 𝒛 ^ 2) * d + 𝒛 ^ 2 * e

private lemma closed_DDU (n : ℕ) (hn : 3 ≤ n) :
    10 * (nondecreasingDyckSubwordTotal [D, D, U] n : ℤ) =
      (10 * (n : ℤ) - 13) * (Nat.fib (2 * n) : ℤ) +
        (-4 * (n : ℤ) + 5) * (lucasNumber (2 * n) : ℤ) := by
  let rhs : PowerSeries ℤ := (1 - 𝒛) * 𝒛 ^ 3
  have hrhs : rhs = 𝒛 ^ 3 - 𝒛 ^ 4 := by dsimp [rhs]; ring
  have hc : ∀ k, coeff k rhs = (if k = 3 then 1 else 0) - (if k = 4 then 1 else 0) := by
    intro k; rw [hrhs]; simp [coeff_X_pow]
  have hpoly : T - 𝒛 * (6 * T) + 𝒛 * (𝒛 * (11 * T)) -
      𝒛 * (𝒛 * (𝒛 * (6 * T))) + 𝒛 * (𝒛 * (𝒛 * (𝒛 * T))) = rhs := by
    dsimp [rhs]; linear_combination totalGF_DDU
  have hstep : ∀ k, total [D, D, U] (k + 4) - 6 * total [D, D, U] (k + 3) +
      11 * total [D, D, U] (k + 2) - 6 * total [D, D, U] (k + 1) + total [D, D, U] k =
      coeff (k + 4) rhs := by
    intro k
    have e := congrArg (coeff (k + 4)) hpoly
    simp only [map_add, map_sub, coeff_succ_X_mul, coeff_ofNat_mul,
      nondecreasingDyckSubwordTotalGF, coeff_mk] at e
    linear_combination e
  have e0 := congrArg (coeff 0) hpoly
  have e1 := congrArg (coeff 1) hpoly
  have e2 := congrArg (coeff 2) hpoly
  have e3 := congrArg (coeff 3) hpoly
  simp only [map_add, map_sub, coeff_zero_X_mul, coeff_succ_X_mul, coeff_ofNat_mul,
    nondecreasingDyckSubwordTotalGF, coeff_mk] at e0 e1 e2 e3
  have h0 : total [D, D, U] 0 = 0 := by rw [hc 0] at e0; norm_num at e0; linarith
  have h1 : total [D, D, U] 1 = 0 := by rw [hc 1] at e1; norm_num at e1; linarith
  have h2 : total [D, D, U] 2 = 0 := by rw [hc 2] at e2; norm_num at e2; linarith
  have h3 : total [D, D, U] 3 = 1 := by rw [hc 3] at e3; norm_num at e3; linarith
  have h4 : total [D, D, U] 4 = 5 := by
    have := hstep 0; rw [hc 4] at this; norm_num at this; linarith
  have h5 : total [D, D, U] 5 = 19 := by
    have := hstep 1; rw [hc 5] at this; norm_num at this; linarith
  have h6 : total [D, D, U] 6 = 65 := by
    have := hstep 2; rw [hc 6] at this; norm_num at this; linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 + m := ⟨n - 3, by omega⟩
  clear hn
  change 10 * total [D, D, U] (3 + m) = closedForm 10 (-13) (-4) 5 (3 + m)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp only [Nat.add_zero, h3, closedForm]; decide
    | 1 => simp only [h4, closedForm]; decide
    | 2 => simp only [h5, closedForm]; decide
    | 3 => simp only [h6, closedForm]; decide
    | k + 4 =>
      have hrec := total_rec [D, D, U] rhs totalGF_DDU (3 + k)
        (by rw [hc]; split_ifs <;> omega)
      have hcf := closedForm_rec 10 (-13) (-4) 5 (3 + k)
      have heq4 : 3 + (k + 4) = 3 + k + 4 := by omega
      simp only [heq4]
      rw [hrec, hcf]
      have i3 := ih (k + 3) (by omega)
      have i2 := ih (k + 2) (by omega)
      have i1 := ih (k + 1) (by omega)
      have i0 := ih k (by omega)
      rw [show 3 + (k + 3) = 3 + k + 3 by omega] at i3
      rw [show 3 + (k + 2) = 3 + k + 2 by omega] at i2
      rw [show 3 + (k + 1) = 3 + k + 1 by omega] at i1
      linear_combination 6 * i3 - 11 * i2 + 6 * i1 - i0

end NondecreasingDyckSubwordsComplete

@[expose] public section

open NondecreasingDyckSubwordsComplete

/-- **The subword $DDU$ in non-decreasing Dyck paths.** Let $F_{DDU}(x, y)$ and $D_{DDU}(x)$ be
the bivariate and univariate generating functions of the subword $DDU$ in non-decreasing Dyck
paths, let $d_{DDU}(n)$ be the total number of occurrences of $DDU$ over all non-decreasing Dyck
paths of semilength $n$, and let $F_n$ and $L_n$ denote the Fibonacci and Lucas numbers. Then
$$(1 - 3x + x^2(2 - y)) F_{DDU}(x, y) = (1 - x) x$$
in $\mathbb{Z}[y][[x]]$,
$$(1 - 3x + x^2)^2 D_{DDU}(x) = (1 - x) x^3$$
in $\mathbb{Z}[[x]]$, and for every $n \ge 3$,
$$10 d_{DDU}(n) = (10n - 13) F_{2n} + (-4n + 5) L_{2n}.$$

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 9
(`jis-2025-25.1.6-thm-9`). -/
public theorem nondecreasingDyck_subword_DDU :
    (1 - 3 * 𝒙 + 𝒙 ^ 2 * (2 - 𝒚)) * nondecreasingDyckSubwordBivariateGF [D, D, U] = (1 - 𝒙) * 𝒙 ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [D, D, U] = (1 - 𝒛) * 𝒛 ^ 3 ∧
    ∀ n : ℕ, 3 ≤ n →
      10 * (nondecreasingDyckSubwordTotal [D, D, U] n : ℤ) =
        (10 * (n : ℤ) - 13) * (Nat.fib (2 * n) : ℤ) +
          (-4 * (n : ℤ) + 5) * (lucasNumber (2 * n) : ℤ) :=
  ⟨bivariate_DDU, totalGF_DDU, closed_DDU⟩

end

end MetaMathlibExt
