/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Joinable_BST_Work_Bounds/StronglyJoinableAVL.thy` (Archive of Formal Proofs, entry
`Joinable_BST_Work_Bounds`, https://www.isa-afp.org/entries/Joinable_BST_Work_Bounds.html):
Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors (see author notice in individual files)
All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Marco Haucke
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.JoinableBinarySearchTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.JoinableBinarySearchTree.StronglyJoinable
public import CSLibExt.Algorithms.Lean.DataStructures.JoinableBinarySearchTree.AvlJoin
public import Mathlib.Tactic

/-!
# Joinable binary search trees: AVL strongly joinable instance

The AVL instance of the strongly joinable framework: the rank is
`height`, with `avl_rule_bal` / `avl_rule_mono` / `avl_rule_sub`, the
timing functions `TavlJoinR` / `TavlJoinL` / `TavlJoin` with their
bounds and the cost rule `avl_rule_cost`, node counts for `balL` /
`balR` / `avlJoinR` / `avlJoinL` / `avlJoin`, and the
`StronglyJoinableData` instance `avlStronglyJoinable`.

## Provenance

`StronglyJoinableAVL.thy` in the AFP entry `Joinable_BST_Work_Bounds`.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace JoinableBinarySearchTree

variable {α : Type u} [LinearOrder α]

omit [LinearOrder α] in
/-- Every AVL tree satisfies the balancing rule (AFP `rule_bal` for AVL). -/
public theorem avl_rule_bal (t : Tree α Nat) (h : avl t) :
    balancedOf (fun t => (height t : ℝ)) 1 2 t := by
  induction t with
  | Leaf => trivial
  | Node l kv r ihl ihr =>
    have hbal : ((height l : ℤ) - (height r : ℤ)).natAbs ≤ 1 := h.1
    exact ⟨by simp [height], by simp only [height]; norm_cast; omega, ihl h.2.2.1, ihr h.2.2.2⟩

/-- For AVL trees `l` and `r`, the height of `avlJoin l a r` lies between
`max (height l) (height r)` and `max (height l) (height r) + 1`, as reals. -/
private theorem height_avlJoin_bounds {l r : Tree α Nat} {a : α} (hl : avl l) (hr : avl r) :
    max ((height l : ℝ)) ((height r : ℝ)) ≤ (height (avlJoin l a r) : ℝ) ∧
      (height (avlJoin l a r) : ℝ) ≤ max ((height l : ℝ)) ((height r : ℝ)) + 1 := by
  rcases join_height l a r hl hr with h | h <;>
    (rw [h]; push_cast; constructor <;> linarith)

/-- Monotonicity rule for the AVL rank (AFP `rule_mono` for AVL). -/
public theorem avl_rule_mono {l r : Tree α Nat} {a : α} (hl : avl l) (hr : avl r) :
    max ((height l : ℝ)) ((height r : ℝ)) ≤ (height (avlJoin l a r) : ℝ) :=
  (height_avlJoin_bounds hl hr).1

/-- Submodularity rule for the AVL rank (AFP `rule_sub` for AVL). -/
public theorem avl_rule_sub {l' l r' r : Tree α Nat} {a : α} {b : Nat} {x : ℝ}
    (h1 : (height l' : ℝ) ≤ (height l : ℝ) + x) (h2 : (height r' : ℝ) ≤ (height r : ℝ) + x)
    (hl' : avl l') (hr' : avl r') :
    (height (avlJoin l' a r') : ℝ) ≤ (height (Tree.Node l (a, b) r) : ℝ) + x := by
  have hub := (height_avlJoin_bounds (a := a) hl' hr').2
  have hmax := (max_le_max h1 h2).trans_eq (max_add_add_right _ _ x)
  simp only [height]
  push_cast
  linarith

/-- Timing function for `avlJoinR` (AFP `T_joinR` for AVL): every
invocation, the stopping one included, costs one, as AFP's `time_fun`
charges every call; `ht` / `node` / `balR` cost 0. -/
public def TavlJoinR : Tree α Nat → α → Tree α Nat → ℕ
  | .Leaf, _, _ => 1
  | .Node _ _ r', a, r => if ht r' ≤ ht r + 1 then 1 else TavlJoinR r' a r + 1

/-- Timing function for `avlJoinL` (AFP `T_joinL` for AVL, mirror of
`TavlJoinR`): every invocation, the stopping one included, costs one. -/
public def TavlJoinL : Tree α Nat → α → Tree α Nat → ℕ
  | _, _, .Leaf => 1
  | l, a, .Node l' _ _ => if ht l' ≤ ht l + 1 then 1 else TavlJoinL l a l' + 1

/-- Timing function for `avlJoin` (AFP `T_join` for AVL): the
equal-height case costs 0. -/
public def TavlJoin (l : Tree α Nat) (a : α) (r : Tree α Nat) : ℕ :=
  if ht l > ht r + 1 then TavlJoinR l a r
  else if ht r > ht l + 1 then TavlJoinL l a r
  else 0

/-- Bound for `TavlJoinR` (AFP `T_joinR` for AVL). -/
public theorem TavlJoinR_bound (l : Tree α Nat) (a : α) (r : Tree α Nat)
    (hl : avl l) (hr : avl r) (hgt : ht l > ht r + 1) :
    TavlJoinR l a r ≤ 1 + (height l - height r) := by
  fun_induction TavlJoinR l a r <;> grind [avl, height, ht_height]

/-- Bound for `TavlJoinL` (AFP `T_joinL` for AVL). -/
public theorem TavlJoinL_bound (l : Tree α Nat) (a : α) (r : Tree α Nat)
    (hl : avl l) (hr : avl r) (hgt : ht r > ht l + 1) :
    TavlJoinL l a r ≤ 1 + (height r - height l) := by
  fun_induction TavlJoinL l a r <;> grind [avl, height, ht_height]

/-- If `q ≤ p` and `n ≤ 1 + (p - q)` in `ℕ`, then `n ≤ 1 + |p - q|` in `ℝ`. -/
private theorem cast_le_one_add_abs_sub {n p q : ℕ} (h : q ≤ p) (hn : n ≤ 1 + (p - q)) :
    (n : ℝ) ≤ 1 + |(p : ℝ) - (q : ℝ)| := by
  rw [← Nat.cast_sub h, Nat.abs_cast]
  exact_mod_cast hn

/-- The cost rule for AVL (AFP `rule_cost` for AVL). -/
public theorem avl_rule_cost (l r : Tree α Nat) (a : α) (hl : avl l) (hr : avl r) :
    (TavlJoin l a r : ℝ) ≤ 1 + |(height l : ℝ) - (height r : ℝ)| := by
  have hht : ht l = height l := ht_height l hl
  have hhtr : ht r = height r := ht_height r hr
  rw [TavlJoin]
  split_ifs with h1 h2
  · exact cast_le_one_add_abs_sub (by omega) (TavlJoinR_bound l a r hl hr h1)
  · rw [abs_sub_comm]
    exact cast_le_one_add_abs_sub (by omega) (TavlJoinL_bound l a r hl hr h2)
  · push_cast
    positivity

omit [LinearOrder α] in
/-- Node count for `balL` (AFP `balL_size`). -/
public theorem tsize_balL (l : Tree α Nat) (a : α) (r : Tree α Nat) :
    tsize (balL l a r) = tsize l + tsize r + 1 := by
  fun_cases balL l a r <;> simp only [tsize, node] <;> omega

omit [LinearOrder α] in
/-- Node count for `balR` (AFP `balR_size`). -/
public theorem tsize_balR (l : Tree α Nat) (a : α) (r : Tree α Nat) :
    tsize (balR l a r) = tsize l + tsize r + 1 := by
  fun_cases balR l a r <;> simp only [tsize, node] <;> omega

omit [LinearOrder α] in
/-- Node count for `avlJoinR` (AFP `joinR_size`). -/
public theorem tsize_avlJoinR (l : Tree α Nat) (a : α) (r : Tree α Nat) :
    tsize (avlJoinR l a r) = tsize l + tsize r + 1 := by
  fun_induction avlJoinR l a r <;> grind [tsize, node, tsize_balR]

omit [LinearOrder α] in
/-- Node count for `avlJoinL` (AFP `joinL_size`). -/
public theorem tsize_avlJoinL (l : Tree α Nat) (a : α) (r : Tree α Nat) :
    tsize (avlJoinL l a r) = tsize l + tsize r + 1 := by
  fun_induction avlJoinL l a r <;> grind [tsize, node, tsize_balL]

omit [LinearOrder α] in
/-- Node count for `avlJoin` (AFP `join_size` for AVL). -/
public theorem tsize_avlJoin (l : Tree α Nat) (a : α) (r : Tree α Nat) :
    tsize (avlJoin l a r) = tsize l + tsize r + 1 := by
  rw [avlJoin]
  split_ifs
  exacts [tsize_avlJoinR l a r, tsize_avlJoinL l a r, rfl]

/-- The AVL `StronglyJoinableData` instance (`StronglyJoinable`, `tree_ht`). -/
public def avlStronglyJoinable : StronglyJoinableData α Nat where
  toJoinData := avlJoinData
  rank := fun t => (height t : ℝ)
  c_l := 1
  c_u := 2
  c_vals := ⟨by norm_num, by norm_num, by norm_num⟩
  rank_leaf := by simp [height]
  inv_balanced := fun t h => avl_rule_bal t h
  T_join := TavlJoin
  k₀ := 1
  k₁ := 1
  rule_mono := by
    intro l r a hl hr
    exact avl_rule_mono hl hr
  rule_sub := by
    intro l' l r' r a b x h1 h2 hl' hr' _hnode
    exact avl_rule_sub h1 h2 hl' hr'
  join_size := by
    intro l r a hl hr
    exact tsize_avlJoin l a r
  rule_cost := by
    intro l r a hl hr
    rw [one_mul]
    exact avl_rule_cost l r a hl hr
  k₀_nonneg := by norm_num
  k₁_nonneg := by norm_num

end JoinableBinarySearchTree

end Cslib.Algorithms.Lean
