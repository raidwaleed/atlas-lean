/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`src/HOL/Data_Structures/Balance.thy` (Isabelle distribution):
Copyright (c) 1986-2026, University of Cambridge, Technische
Universitaet Muenchen, and contributors. All rights reserved.
Licensed under the BSD license of the Isabelle distribution.
Authors: Tobias Nipkow
-/

module

public import Mathlib.Data.Tree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Balancing a list into a Braun tree (`bal`)

`bal` (Chapter 4, §4.3.1), its specification (`bal_spec`, Lemma 4.9's
content plus Braunness), `bal_braun` (Exercise 11.4),
`bal_acomplete` (Corollary 4.12), the `bal_list` / `balance_list` /
`bal_tree` / `balance_tree` wrappers, and the linear running time of
`bal` (`Tbal`, `Tbal_le`, Exercise 4.9).

## Cost model

`Tbal` counts one unit per call and matches on `bal`'s result, as
the book's recurrence does: a call with parameter `n + 1` spawns at
most two calls, at `(n+1)/2` and `n - (n+1)/2` (whose parameters sum
to `n`); the second call is skipped when the first exhausts the
input, matching `bal`.
The counter measures calls of this function, not allocation,
traversal, or total runtime.

## Reference

Tobias Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026). The same
development is formalised in Isabelle in the Isabelle
distribution's `HOL-Data_Structures` theory (`Balance.thy`).
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace BraunTree
open BinaryTree

variable {α : Type u}

/-- `bal n xs` (Chapter 4, §4.3.1): returns the pair `(t, zs)` where
`t` is built from the first `n` elements of `xs` and `zs` is the
remainder. If the left recursive call exhausts the input it returns
`(l, [])` and the second recursive call is skipped. Both recursive
calls decrease `n` (`(n+1)/2 < n+1` and `n - (n+1)/2 < n+1`), so
`omega` discharges both decreasing goals. -/
def bal : ℕ → List α → BinaryTree α × List α
  | 0, xs => (Leaf, xs)
  | n + 1, xs =>
    match bal ((n + 1) / 2) xs with
    | (l, []) => (l, [])
    | (l, y :: ys') =>
      match bal (n - (n + 1) / 2) ys' with
      | (r, zs) => (Node l y r, zs)
  termination_by n _ => n
  decreasing_by all_goals omega

/-- **Lemma 4.9** (Chapter 4, strengthened with Braunness for Exercise 11.4):
`n ≤ |xs| ∧ bal n xs = (t, zs)` implies `braun t`, `BinarySearchTree.inorder t = take n xs`,
`zs = drop n xs`, and `|t| = n`. Proved by induction on `n`. In the step,
the two recursive calls give Braun trees `l`, `r` with `|l| = (n+1)/2`
and `|r| = n - (n+1)/2`; the numNodes disjunction for `braun ⟨l; y; r⟩` is the
parity of `n + 1` (even: `|l| = |r| + 1`; odd: `|l| = |r|`). If the
left recursive call returns `[]`, `bal` returns the left tree and `[]`
without the second call. -/
theorem bal_spec {n : ℕ} {xs : List α} (hn : n ≤ xs.length)
    {t : BinaryTree α} {zs : List α} (h : bal n xs = (t, zs)) :
    braun t ∧ BinarySearchTree.inorder t = List.take n xs ∧
      zs = List.drop n xs ∧ numNodes t = n := by
  fun_induction bal n xs generalizing t zs with
  | case1 xs => cases h; exact ⟨braun_leaf, rfl, rfl, rfl⟩
  | case2 n xs l h1 ih1 =>
    have hlen := congrArg List.length (ih1 (by omega) h1).2.2.1
    simp only [List.length_nil, List.length_drop] at hlen
    omega
  | case3 n xs l y ys' h1 r zs' h2 ih1 ih2 =>
    cases h
    obtain ⟨hbl, hinl, hdropl, hszl⟩ := ih1 (by omega) h1
    have hlen := congrArg List.length hdropl
    simp only [List.length_cons, List.length_drop] at hlen
    obtain ⟨hbr, hinr, hdropr, hszr⟩ := ih2 (by omega) h2
    have hsplit : n + 1 = (n + 1) / 2 + (n - (n + 1) / 2 + 1) := by omega
    refine ⟨braun_node.mpr ⟨by omega, hbl, hbr⟩, ?_, ?_, by simp only [numNodes]; omega⟩
    · conv_rhs => rw [Nat.succ_eq_add_one, hsplit, List.take_add, ← hdropl, List.take_succ_cons]
      rw [BinarySearchTree.inorder_node, hinl, hinr]
    · conv_rhs => rw [Nat.succ_eq_add_one, hsplit, ← List.drop_drop, ← hdropl, List.drop_succ_cons]
      exact hdropr

/-- **Exercise 11.4.** `bal` in §4.3.1 produces Braun trees:
`n ≤ |xs| ∧ bal n xs = (t, zs) ⟹ braun t`. -/
theorem bal_braun {n : ℕ} {xs : List α} (hn : n ≤ xs.length)
    {t : BinaryTree α} {zs : List α} (h : bal n xs = (t, zs)) : braun t :=
  (bal_spec hn h).1

/-- Corollary 4.12: if `n ≤ xs.length` and `bal n xs = (t, zs)`, then `t`
    is almost complete. -/
theorem bal_acomplete {n : ℕ} {xs : List α} (hn : n ≤ xs.length)
    {t : BinaryTree α} {zs : List α} (h : bal n xs = (t, zs)) : acomplete t :=
  braun_acomplete (bal_braun hn h)

/-- `bal_list n xs = fst (bal n xs)` (Chapter 4): the tree built from the
first `n` elements of `xs`. -/
def bal_list (n : ℕ) (xs : List α) : BinaryTree α := (bal n xs).1

/-- `balance_list xs = bal_list |xs| xs` (Chapter 4). -/
def balance_list (xs : List α) : BinaryTree α := bal_list xs.length xs

/-- For `n ≤ |xs|`, `BinarySearchTree.inorder (bal_list n xs) = take n xs`. -/
theorem bal_list_inorder {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    BinarySearchTree.inorder (bal_list n xs) = List.take n xs :=
  (bal_spec hn rfl).2.1

/-- For `n ≤ |xs|`, `braun (bal_list n xs)`. -/
theorem bal_list_braun {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    braun (bal_list n xs) :=
  (bal_spec hn rfl).1

/-- `BinarySearchTree.inorder (balance_list xs) = xs`. -/
theorem balance_list_inorder {xs : List α} :
    BinarySearchTree.inorder (balance_list xs) = xs := by
  rw [balance_list, bal_list_inorder le_rfl, List.take_length]

/-- `braun (balance_list xs)`. -/
theorem balance_list_braun {xs : List α} : braun (balance_list xs) :=
  bal_list_braun le_rfl

/-- `bal_tree n t = bal_list n (BinarySearchTree.inorder t)` (Chapter 4). -/
def bal_tree (n : ℕ) (t : BinaryTree α) : BinaryTree α := bal_list n (BinarySearchTree.inorder t)

/-- `balance_tree t = bal_tree |t| t` (Chapter 4). -/
def balance_tree (t : BinaryTree α) : BinaryTree α := bal_tree (numNodes t) t

/-- For a tree `t` and a natural number `n ≤ numNodes t`, the inorder
    traversal of `bal_tree n t` is the first `n` elements of the inorder
    traversal of `t`. -/
theorem bal_tree_inorder {n : ℕ} {t : BinaryTree α} (hn : n ≤ numNodes t) :
    BinarySearchTree.inorder (bal_tree n t) = List.take n (BinarySearchTree.inorder t) :=
  bal_list_inorder (by rwa [← BinarySearchTree.numNodes_eq_length_inorder])

/-- `BinarySearchTree.inorder (balance_tree t) = BinarySearchTree.inorder t`. -/
theorem balance_tree_inorder {t : BinaryTree α} :
    BinarySearchTree.inorder (balance_tree t) = BinarySearchTree.inorder t := by
  rw [balance_tree, bal_tree_inorder le_rfl, BinarySearchTree.numNodes_eq_length_inorder,
    List.take_length]

/-- `Tbal n xs`: running time of `bal n xs` (Exercise 4.9): 1 per call. -/
def Tbal : ℕ → List α → ℕ
  | 0, _ => 1
  | n + 1, xs =>
    match bal ((n + 1) / 2) xs with
    | (l, []) => 1 + Tbal ((n + 1) / 2) xs
    | (l, y :: ys') => 1 + Tbal ((n + 1) / 2) xs + Tbal (n - (n + 1) / 2) ys'
  termination_by n _ => n
  decreasing_by all_goals omega

/-- **Exercise 4.9.** `bal` runs in linear time in its first argument:
`Tbal n xs ≤ 4 * n + 1`. (The constant 4 counts calls: each call with
parameter `n + 1` spawns at most calls at `(n+1)/2` and
`n - (n+1)/2`, whose parameters sum to `n`; the second is skipped
when the first exhausts the input.) -/
theorem Tbal_le (n : ℕ) (xs : List α) : Tbal n xs ≤ 4 * n + 1 := by
  fun_induction Tbal n xs <;> omega

end BraunTree
end Cslib.Algorithms.Lean
