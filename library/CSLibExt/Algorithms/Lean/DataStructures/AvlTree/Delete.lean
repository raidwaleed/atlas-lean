/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.AvlTree
import Mathlib.Data.List.Sort

/-!
# AVL tree deletion

Deletion for the height-balanced binary search trees of
`CSLibExt.Algorithms.Lean.DataStructures.AvlTree`. Deletion follows the search
path exactly as in an ordinary binary search tree and rebuilds every node on
that path with the rebalancing function `balance` from the parent module. A
deleted node with at most one child is replaced by that child. A deleted node
with two children is replaced by the minimum key of its right subtree, with
that minimum removed by `eraseMin`. Deletion can shrink the height of the
affected subtree by at most one, so at each rebuilt node the two children
differ in height by at most two, which is exactly the precondition of
`balanced_balance`.
-/

set_option autoImplicit false

universe u

@[expose] public section

namespace Cslib.Algorithms.Lean
namespace AvlTree

variable {α : Type u}

/--
**Leftmost key of a tree.** Given a default value $d$ and a binary tree $T$ with cached
heights, the leftmost key of $T$ with default $d$ is $d$ when $T$ is empty; when $T$ has left
subtree $L$ and root key $k$, it is the leftmost key of $L$ with default $k$. Thus for a
nonempty tree it is the key of the node reached from the root by following left children as
far as possible, and it does not depend on $d$.
-/
public def minD : α → Tree α → α
  | default, .empty => default
  | _, .node _ left key _ => minD key left

/-- **Removing the leftmost key of an AVL tree.** For a tree $t$ with cached heights, the tree
obtained by removing the leftmost key of $t$ is defined by recursion on $t$. The empty tree stays
empty. A node whose left subtree is empty is replaced by its right subtree. A node with nonempty
left subtree $l$, key $k$ and right subtree $r$ is replaced by $\mathrm{balance}(l', k, r)$, where
$l'$ is $l$ with its leftmost key removed and $\mathrm{balance}$ is the AVL rebalancing function. -/
public def eraseMin : Tree α → Tree α
  | .empty => .empty
  | .node _ left key right =>
      match left with
      | .empty => right
      | .node _ _ _ _ => balance (eraseMin left) key right

/-- **Minimum deletion in an AVL tree.** Minimum deletion maps a binary tree with cached heights to
the tree obtained by removing its leftmost key and rebalancing on the way back up. It is the
operation of removing the minimum, under the name used for the successor step of deletion, where a
deleted node with two children is replaced by the minimum of its right subtree. -/
public def deleteMin : Tree α → Tree α :=
  eraseMin

/--
**AVL tree deletion.** Let $\alpha$ be a linearly ordered type and $x \in \alpha$. Deleting $x$
from a tree with cached heights is defined by recursion on the tree, where $\mathrm{balance}$
denotes the AVL rebalancing function. The empty tree stays empty. For a node with left subtree
$l$, key $k$ and right subtree $r$: if $x < k$, the result is $\mathrm{balance}(l', k, r)$, where
$l'$ is $l$ with $x$ deleted; if $k < x$, the result is $\mathrm{balance}(l, k, r')$, where $r'$
is $r$ with $x$ deleted; if $x = k$, the node is replaced by $r$ when $l$ is empty, by $l$ when
$r$ is empty, and otherwise by $\mathrm{balance}(l, m, r'')$, where $m$ is the leftmost key of
$r$ and $r''$ is $r$ with its leftmost key removed.
-/
public def erase [LinearOrder α] (x : α) : Tree α → Tree α
  | .empty => .empty
  | .node _ left key right =>
      if x < key then balance (erase x left) key right
      else if key < x then balance left key (erase x right)
      else
        match left, right with
        | .empty, _ => right
        | _, .empty => left
        | _, _ => balance left (minD key right) (deleteMin right)

/-- **AVL tree deletion under its alternative name.** For a linearly ordered type $\alpha$, a
key $x \in \alpha$ and a tree $t$ with cached heights, $\mathrm{delete}(x, t)$ is defined to be
$\mathrm{erase}(x, t)$, the AVL deletion of $x$ from $t$. -/
public def delete [LinearOrder α] (x : α) (tree : Tree α) : Tree α :=
  erase x tree

/-! ## Membership and order at a node -/

private theorem mem_node_iff {y key : α} {cached : Nat} {left right : Tree α} :
    y ∈ Tree.node cached left key right ↔ y ∈ left ∨ y = key ∨ y ∈ right :=
  Iff.rfl

private theorem ordered_node_iff [LT α] {key : α} {cached : Nat} {left right : Tree α} :
    Ordered (.node cached left key right) ↔ Ordered left ∧ Ordered right ∧
      (∀ y ∈ left, y < key) ∧ ∀ y ∈ right, key < y := by
  rw [← all_iff_forall_mem, ← all_iff_forall_mem]
  exact Iff.rfl

/-! ## The minimum key and `eraseMin` -/

private theorem deleteMin_apply (tree : Tree α) : deleteMin tree = eraseMin tree :=
  rfl

/--
**The leftmost key lies in the tree.** For every nonempty binary tree $T$ with cached heights
and every default value $d$, the leftmost key of $T$ computed with default $d$ occurs in $T$.
-/
public theorem minD_mem {default : α} {tree : Tree α} (hTree : tree ≠ .empty) :
    minD default tree ∈ tree := by
  induction tree generalizing default with
  | empty => exact absurd rfl hTree
  | node cached left key right ihLeft _ => cases left <;> grind [minD, mem_node_iff]

/-- Removing the minimum does not introduce any new keys. -/
private theorem mem_of_mem_eraseMin {y : α} {tree : Tree α}
    (hy : y ∈ eraseMin tree) : y ∈ tree := by
  fun_induction eraseMin tree <;> grind [mem_node_iff, mem_balance]

/-- **Removing the minimum keeps cached heights correct.** Let $t$ be a binary tree with a cached
height at each node whose cached heights are correct: each node stores one more than the larger of
the cached heights of its two subtrees, the empty tree having height $0$. Then the cached heights
of the tree obtained from $t$ by removing its leftmost key, rebalancing on the way back up, are
again correct. -/
public theorem cacheCorrect_eraseMin {tree : Tree α} (hTree : CacheCorrect tree) :
    CacheCorrect (eraseMin tree) := by
  fun_induction eraseMin tree <;> grind [CacheCorrect, cacheCorrect_balance]

/-- **Removing the leftmost key does not increase the height of an AVL tree.** If $t$ is a tree
whose cached heights are correct, then the cached height of the tree obtained from $t$ by removing
its leftmost key is at most the cached height of $t$. -/
public theorem height_eraseMin_le {tree : Tree α} (hTree : CacheCorrect tree) :
    height (eraseMin tree) ≤ height tree := by
  fun_induction eraseMin tree <;>
    grind [CacheCorrect, height_node, height_empty, height_balance_le, cacheCorrect_eraseMin]

/-- **Rebuilding a node whose children shrank by at most one.** Let the node with cached height
$c$, left subtree $l$, key $k$ and right subtree $r$ have correct cached heights and be balanced.
Let $l'$ and $r'$ be trees with correct cached heights such that
$\mathrm{height}(l') \le \mathrm{height}(l) \le \mathrm{height}(l') + 1$ and
$\mathrm{height}(r') \le \mathrm{height}(r) \le \mathrm{height}(r') + 1$. Then for every key $k'$
the height $c$ of the old node is at most one more than the height of
$\mathrm{balance}(l', k', r')$, and if $l'$ and $r'$ are balanced then so is
$\mathrm{balance}(l', k', r')$. -/
private theorem le_height_and_balanced_balance {cached : Nat} {key newKey : α}
    {left right newLeft newRight : Tree α}
    (hCache : CacheCorrect (.node cached left key right))
    (hBal : Balanced (.node cached left key right))
    (hCacheLeft : CacheCorrect newLeft) (hCacheRight : CacheCorrect newRight)
    (hLeftLe : height newLeft ≤ height left) (hLeftShrink : height left ≤ height newLeft + 1)
    (hRightLe : height newRight ≤ height right)
    (hRightShrink : height right ≤ height newRight + 1) :
    height (.node cached left key right) ≤ height (balance newLeft newKey newRight) + 1 ∧
      (Balanced newLeft → Balanced newRight → Balanced (balance newLeft newKey newRight)) := by
  obtain ⟨-, -, hCached⟩ := hCache
  obtain ⟨-, -, hBalA, hBalB⟩ := hBal
  refine ⟨?_, fun hBalNewLeft hBalNewRight =>
    balanced_balance hCacheLeft hCacheRight hBalNewLeft hBalNewRight (by omega) (by omega)⟩
  have hWeak := le_height_balance (key := newKey) hCacheLeft hCacheRight
  rw [height_node]
  -- After a rotation the taller new child still has the old maximum height; without one,
  -- the rebuilt node is one higher than its taller child.
  by_cases h : height newRight + 1 < height newLeft ∨ height newLeft + 1 < height newRight
  · omega
  · rw [balance_eq_mkNode_of_le (by omega) (by omega), height_mkNode]
    omega

/-- **Removing the leftmost key lowers the height of an AVL tree by at most one.** If $t$ is a
tree whose cached heights are correct and which is balanced, then the cached height of $t$ is at
most one more than the cached height of the tree obtained from $t$ by removing its leftmost key. -/
public theorem le_height_eraseMin {tree : Tree α}
    (hCache : CacheCorrect tree) (hBal : Balanced tree) :
    height tree ≤ height (eraseMin tree) + 1 := by
  fun_induction eraseMin tree with
  | case3 _ _ _ _ _ _ _ ih =>
    exact (le_height_and_balanced_balance hCache hBal (cacheCorrect_eraseMin hCache.1) hCache.2.1
      (height_eraseMin_le hCache.1) (ih hCache.1 hBal.1) le_rfl (Nat.le_succ _)).1
  | _ => grind [CacheCorrect, height_node, height_empty]

/-- **Removing the minimum preserves AVL balance.** Let $t$ be a binary tree with a cached height
at each node whose cached heights are correct, and which is balanced: at every node the cached
heights of the two subtrees differ by at most one. Then the tree obtained from $t$ by removing its
leftmost key, rebalancing on the way back up, is again balanced. -/
public theorem balanced_eraseMin {tree : Tree α}
    (hCache : CacheCorrect tree) (hBal : Balanced tree) :
    Balanced (eraseMin tree) := by
  fun_induction eraseMin tree with
  | case3 _ _ _ _ _ _ _ ih =>
    exact (le_height_and_balanced_balance hCache hBal (cacheCorrect_eraseMin hCache.1) hCache.2.1
      (height_eraseMin_le hCache.1) (le_height_eraseMin hCache.1 hBal.1) le_rfl
      (Nat.le_succ _)).2 (ih hCache.1 hBal.1) hBal.2.1
  | _ => grind [Balanced]

/--
**Removing the leftmost key preserves search-tree order.** Let $T$ be a binary tree with cached
heights over a linearly ordered type. If $T$ is ordered as a search tree, then so is the tree
obtained from $T$ by removing its leftmost key and rebalancing on the way back up.
-/
public theorem ordered_eraseMin [LinearOrder α] {tree : Tree α}
    (hTree : Ordered tree) : Ordered (eraseMin tree) := by
  fun_induction eraseMin tree <;>
    grind [ordered_node_iff, ordered_balance, all_iff_forall_mem, mem_of_mem_eraseMin]

/-- **Keys left after removing the minimum exceed it.** Let $t$ be a binary tree with keys from a
linearly ordered type and a cached height at each node, and suppose $t$ is ordered: at every node,
all keys in the left subtree are strictly smaller and all keys in the right subtree are strictly
larger than the key at that node. Let $m$ be the leftmost key of $t$, or an arbitrary default
value if $t$ is empty. Then every key of the tree obtained from $t$ by removing its leftmost key,
rebalancing on the way back up, is strictly greater than $m$. -/
public theorem all_minD_lt_eraseMin_of_ordered [LinearOrder α] {default : α} {tree : Tree α}
    (hTree : Ordered tree) : All (minD default tree < ·) (eraseMin tree) := by
  rw [all_iff_forall_mem]
  induction tree generalizing default with
  | empty => simp [eraseMin]
  | node cached left key right ihLeft _ =>
    cases left <;> grind [minD, eraseMin, ordered_node_iff, mem_balance, minD_mem]

/-- **The inorder traversal begins with the leftmost key.** Let $t$ be a nonempty tree with
cached heights and $m$ its leftmost key. Then the inorder traversal of $t$ is $m$ followed by the
inorder traversal of the tree obtained from $t$ by removing its leftmost key.

The leftmost key is computed by a function that takes a default value for the empty tree; the
identity holds for every choice of default. -/
public theorem inorder_eq_minD_cons_eraseMin {default : α} {tree : Tree α}
    (hTree : tree ≠ .empty) :
    inorder tree = minD default tree :: inorder (eraseMin tree) := by
  induction tree generalizing default with
  | empty => exact absurd rfl hTree
  | node cached left key right ihLeft _ =>
    cases left with
    | empty => simp [minD, eraseMin]
    | node cachedLeft leftLeft leftKey leftRight =>
      rw [inorder_node, ihLeft (default := key) (by simp)]
      simp [minD, eraseMin, inorder_balance]

/-! ## Deletion -/

/-- **Deletion keeps cached heights correct.** Let $t$ be a binary tree with keys from a linearly
ordered type and a cached height at each node whose cached heights are correct: each node stores
one more than the larger of the cached heights of its two subtrees, the empty tree having height
$0$. Then for every key $x$, the cached heights of the tree obtained from $t$ by deleting $x$,
rebalancing along the search path, are again correct. -/
public theorem cacheCorrect_erase [LinearOrder α] {x : α} {tree : Tree α}
    (hTree : CacheCorrect tree) : CacheCorrect (erase x tree) := by
  fun_induction erase x tree <;>
    grind [CacheCorrect, cacheCorrect_balance, cacheCorrect_eraseMin, deleteMin_apply]

/-- **Deletion does not increase the height of an AVL tree.** Let $\alpha$ be a linearly ordered
type, $x \in \alpha$, and $t$ a tree whose cached heights are correct. Then the cached height of
the tree obtained by deleting $x$ from $t$ is at most the cached height of $t$. -/
public theorem height_erase_le [LinearOrder α] {x : α} {tree : Tree α}
    (hTree : CacheCorrect tree) : height (erase x tree) ≤ height tree := by
  fun_induction erase x tree <;>
    grind [CacheCorrect, height_node, height_empty, height_balance_le, cacheCorrect_erase,
      cacheCorrect_eraseMin, height_eraseMin_le, deleteMin_apply]

/-- **Deletion lowers the height of an AVL tree by at most one.** Let $\alpha$ be a linearly
ordered type, $x \in \alpha$, and $t$ a balanced tree whose cached heights are correct. Then the
cached height of $t$ is at most one more than the cached height of the tree obtained by deleting
$x$ from $t$. -/
public theorem le_height_erase [LinearOrder α] {x : α} {tree : Tree α}
    (hCache : CacheCorrect tree) (hBal : Balanced tree) :
    height tree ≤ height (erase x tree) + 1 := by
  fun_induction erase x tree with
  | case2 _ _ _ _ _ ih =>
    exact (le_height_and_balanced_balance hCache hBal (cacheCorrect_erase hCache.1) hCache.2.1
      (height_erase_le hCache.1) (ih hCache.1 hBal.1) le_rfl (Nat.le_succ _)).1
  | case3 _ _ _ _ _ _ ih =>
    exact (le_height_and_balanced_balance hCache hBal hCache.1 (cacheCorrect_erase hCache.2.1)
      le_rfl (Nat.le_succ _) (height_erase_le hCache.2.1) (ih hCache.2.1 hBal.2.1)).1
  | case6 =>
    exact (le_height_and_balanced_balance hCache hBal hCache.1 (cacheCorrect_eraseMin hCache.2.1)
      le_rfl (Nat.le_succ _) (height_eraseMin_le hCache.2.1)
      (le_height_eraseMin hCache.2.1 hBal.2.1)).1
  | _ => grind [CacheCorrect, height_node, height_empty]

/-- **Deletion preserves AVL balance.** Let $t$ be a binary tree with keys from a linearly ordered
type and a cached height at each node, whose cached heights are correct, and which is balanced: at
every node the cached heights of the two subtrees differ by at most one. Then for every key $x$,
the tree obtained from $t$ by deleting $x$, rebalancing along the search path, is again balanced.
-/
public theorem balanced_erase [LinearOrder α] {x : α} {tree : Tree α}
    (hCache : CacheCorrect tree) (hBal : Balanced tree) :
    Balanced (erase x tree) := by
  fun_induction erase x tree with
  | case2 _ _ _ _ _ ih =>
    exact (le_height_and_balanced_balance hCache hBal (cacheCorrect_erase hCache.1) hCache.2.1
      (height_erase_le hCache.1) (le_height_erase hCache.1 hBal.1) le_rfl (Nat.le_succ _)).2
      (ih hCache.1 hBal.1) hBal.2.1
  | case3 _ _ _ _ _ _ ih =>
    exact (le_height_and_balanced_balance hCache hBal hCache.1 (cacheCorrect_erase hCache.2.1)
      le_rfl (Nat.le_succ _) (height_erase_le hCache.2.1)
      (le_height_erase hCache.2.1 hBal.2.1)).2 hBal.1 (ih hCache.2.1 hBal.2.1)
  | case6 =>
    exact (le_height_and_balanced_balance hCache hBal hCache.1 (cacheCorrect_eraseMin hCache.2.1)
      le_rfl (Nat.le_succ _) (height_eraseMin_le hCache.2.1)
      (le_height_eraseMin hCache.2.1 hBal.2.1)).2 hBal.1 (balanced_eraseMin hCache.2.1 hBal.2.1)
  | _ => grind [Balanced]

/-- Deletion does not introduce any new keys. -/
private theorem mem_of_mem_erase [LinearOrder α] {x y : α} {tree : Tree α}
    (hy : y ∈ erase x tree) : y ∈ tree := by
  fun_induction erase x tree <;>
    grind [mem_node_iff, mem_balance, minD_mem, mem_of_mem_eraseMin, deleteMin_apply]

/--
**AVL deletion preserves search-tree order.** Let $T$ be a binary tree with cached heights over
a linearly ordered type, ordered as a search tree (every key in a left subtree is smaller, and
every key in a right subtree is larger, than the key at the node). Then for every key $x$, the
tree obtained by deleting $x$ from $T$ with rebalancing is again ordered as a search tree.
-/
public theorem ordered_erase [LinearOrder α] {x : α} {tree : Tree α}
    (hTree : Ordered tree) : Ordered (erase x tree) := by
  fun_induction erase x tree <;>
    grind [ordered_node_iff, ordered_balance, all_iff_forall_mem, mem_of_mem_erase, minD_mem,
      ordered_eraseMin, all_minD_lt_eraseMin_of_ordered, deleteMin_apply]

private theorem mem_eraseMin_or_eq_minD {default y : α} {tree : Tree α}
    (hy : y ∈ tree) : y ∈ eraseMin tree ∨ y = minD default tree := by
  by_cases hEmpty : tree = .empty
  · simp [hEmpty] at hy
  · rw [← mem_inorder, inorder_eq_minD_cons_eraseMin (default := default) hEmpty] at hy
    simpa [mem_inorder, or_comm] using hy

/--
**AVL deletion keeps every other key.** Let $T$ be a binary tree with cached heights whose keys
come from a linearly ordered type, and let $x$ and $y$ be keys with $y \ne x$. If $y$ occurs in
$T$, then $y$ occurs in the tree obtained by deleting $x$ from $T$. No search-tree ordering of
$T$ is assumed.
-/
public theorem mem_erase_of_mem [LinearOrder α] {x y : α} {tree : Tree α}
    (hy : y ∈ tree) (hxy : y ≠ x) : y ∈ erase x tree := by
  fun_induction erase x tree <;>
    grind [mem_node_iff, mem_empty, mem_balance, mem_eraseMin_or_eq_minD, deleteMin_apply]

/--
**Deletion removes the deleted key from an ordered AVL tree.** Let $T$ be a binary tree with
cached heights over a linearly ordered type, ordered as a search tree. Then for every key $x$,
$x$ does not occur in the tree obtained by deleting $x$ from $T$.
-/
public theorem not_mem_erase_self [LinearOrder α] {x : α} {tree : Tree α}
    (hTree : Ordered tree) : x ∉ erase x tree := by
  fun_induction erase x tree <;>
    grind [ordered_node_iff, mem_empty, mem_balance, minD_mem, mem_of_mem_eraseMin, deleteMin_apply]

/--
**Keys of an ordered AVL tree after deletion.** Let $T$ be a binary tree with cached heights
over a linearly ordered type, ordered as a search tree (every key in a left subtree is smaller,
and every key in a right subtree is larger, than the key at the node). Then for all keys $x$
and $y$, $y$ occurs in the tree obtained by deleting $x$ from $T$ if and only if $y$ occurs in
$T$ and $y \ne x$.
-/
public theorem mem_erase [LinearOrder α] {x y : α} {tree : Tree α}
    (hTree : Ordered tree) : y ∈ erase x tree ↔ y ∈ tree ∧ y ≠ x := by
  constructor
  · intro hy
    refine ⟨mem_of_mem_erase hy, ?_⟩
    rintro rfl
    exact not_mem_erase_self hTree hy
  · rintro ⟨hy, hxy⟩
    exact mem_erase_of_mem hy hxy

/-- **Inorder traversal after AVL deletion.** Let $\alpha$ be a linearly ordered type,
$x \in \alpha$, and $t$ an ordered tree. Then the inorder traversal of the tree obtained by
deleting $x$ from $t$ is the inorder traversal of $t$ with the first occurrence of $x$ removed;
if $x$ does not occur, the traversal is unchanged. -/
public theorem inorder_erase [LinearOrder α] {x : α} {tree : Tree α}
    (hTree : Ordered tree) : inorder (erase x tree) = (inorder tree).erase x := by
  apply List.Pairwise.eq_of_mem_iff (ordered_inorder (ordered_erase hTree))
    ((ordered_inorder hTree).erase x)
  intro y
  rw [mem_inorder, mem_erase hTree, (inorder_nodup hTree).mem_erase_iff, mem_inorder, and_comm]

/-! ## The same results for `delete` and `deleteMin` -/

/-- **Deleting a key keeps cached heights correct.** Let $t$ be a binary tree with keys from a
linearly ordered type and a cached height at each node whose cached heights are correct: each node
stores one more than the larger of the cached heights of its two subtrees, the empty tree having
height $0$. Then for every key $x$, the cached heights of the tree obtained from $t$ by deleting
$x$, rebalancing along the search path, are again correct. -/
public theorem cacheCorrect_delete [LinearOrder α] {x : α} {tree : Tree α}
    (hTree : CacheCorrect tree) : CacheCorrect (delete x tree) :=
  cacheCorrect_erase hTree

/-- **Deleting a key preserves AVL balance.** Let $t$ be a binary tree with keys from a linearly
ordered type and a cached height at each node, whose cached heights are correct, and which is
balanced: at every node the cached heights of the two subtrees differ by at most one. Then for
every key $x$, the tree obtained from $t$ by deleting $x$, rebalancing along the search path, is
again balanced. -/
public theorem balanced_delete [LinearOrder α] {x : α} {tree : Tree α}
    (hCache : CacheCorrect tree) (hBal : Balanced tree) :
    Balanced (delete x tree) :=
  balanced_erase hCache hBal

/--
**Deleting a key from an ordered AVL tree keeps it ordered.** Let $T$ be a binary tree with
cached heights over a linearly ordered type. If $T$ is ordered as a search tree, then for every
key $x$ the tree obtained by deleting $x$ from $T$ with rebalancing is again ordered as a search
tree.
-/
public theorem ordered_delete [LinearOrder α] {x : α} {tree : Tree α}
    (hTree : Ordered tree) : Ordered (delete x tree) :=
  ordered_erase hTree

/-- **Inorder traversal after AVL deletion, alternative name.** Let $\alpha$ be a linearly
ordered type, $x \in \alpha$, and $t$ an ordered tree. Then the inorder traversal of
$\mathrm{delete}(x, t)$, the AVL deletion of $x$ from $t$ under its alternative name, is the
inorder traversal of $t$ with the first occurrence of $x$ removed; if $x$ does not occur, the
traversal is unchanged. -/
public theorem inorder_delete [LinearOrder α] {x : α} {tree : Tree α}
    (hTree : Ordered tree) : inorder (delete x tree) = (inorder tree).erase x :=
  inorder_erase hTree

/-- **AVL deletion preserves validity.**
Let $\alpha$ be a linearly ordered type and let $t$ be a valid AVL tree over $\alpha$: it is ordered
(the binary tree obtained by erasing the cached heights is a binary search tree for $<$: at every
node each key of the left subtree is less than the node's key and the node's key is less than each
key of the right subtree), has correct cached heights (every node stores one more than the larger
cached height of its two subtrees, the empty tree having height $0$), and is balanced (at every node
the cached heights of the two subtrees differ by at most one). Then for every $x \in \alpha$, the
AVL deletion of $x$ from $t$, which rebalances every node on the search path and replaces a deleted
node with two children by the leftmost key of its right subtree, is again a valid AVL tree. -/
public theorem valid_erase [LinearOrder α] {x : α} {tree : Tree α}
    (h : Valid tree) : Valid (erase x tree) :=
  ⟨ordered_erase h.1, cacheCorrect_erase h.2.1, balanced_erase h.2.1 h.2.2⟩

/-- Deletion, under the name `delete`, preserves validity. -/
public theorem valid_delete [LinearOrder α] {x : α} {tree : Tree α}
    (h : Valid tree) : Valid (delete x tree) :=
  valid_erase h

/-- **Minimum deletion keeps cached heights correct.** Let $t$ be a binary tree with a cached height
at each node whose cached heights are correct: each node stores one more than the larger of the
cached heights of its two subtrees, the empty tree having height $0$. Then the cached heights of
the tree obtained from $t$ by minimum deletion (removing its leftmost key, rebalancing on the way
back up) are again correct. -/
public theorem cacheCorrect_deleteMin {tree : Tree α} (hTree : CacheCorrect tree) :
    CacheCorrect (deleteMin tree) :=
  cacheCorrect_eraseMin hTree

/-- **Minimum deletion preserves AVL balance.** Let $t$ be a binary tree with a cached height at
each node whose cached heights are correct, and which is balanced: at every node the cached heights
of the two subtrees differ by at most one. Then the tree obtained from $t$ by minimum deletion
(removing its leftmost key, rebalancing on the way back up) is again balanced. -/
public theorem balanced_deleteMin {tree : Tree α}
    (hCache : CacheCorrect tree) (hBal : Balanced tree) :
    Balanced (deleteMin tree) :=
  balanced_eraseMin hCache hBal

/--
**Successor-step minimum removal preserves search-tree order.** Let $T$ be a binary tree with
cached heights over a linearly ordered type. If $T$ is ordered as a search tree, then so is the
tree obtained by the minimum-removal step used for the successor in deletion, which removes the
leftmost key of $T$ and rebalances on the way back up.
-/
public theorem ordered_deleteMin [LinearOrder α] {tree : Tree α}
    (hTree : Ordered tree) : Ordered (deleteMin tree) :=
  ordered_eraseMin hTree

/-- **Minimum deletion preserves AVL validity.**
Let $\alpha$ be a linearly ordered type and let $t$ be a valid AVL tree over $\alpha$: it is ordered
(the binary tree obtained by erasing the cached heights is a binary search tree for $<$: at every
node each key of the left subtree is less than the node's key and the node's key is less than each
key of the right subtree), has correct cached heights (every node stores one more than the larger
cached height of its two subtrees, the empty tree having height $0$), and is balanced (at every node
the cached heights of the two subtrees differ by at most one). Then the tree obtained from $t$ by
minimum deletion (removing its leftmost key and rebalancing on the way back up; the empty tree stays
empty) is again a valid AVL tree. -/
public theorem valid_deleteMin [LinearOrder α] {tree : Tree α}
    (h : Valid tree) : Valid (deleteMin tree) :=
  ⟨ordered_deleteMin h.1, cacheCorrect_deleteMin h.2.1, balanced_deleteMin h.2.1 h.2.2⟩

end AvlTree
end Cslib.Algorithms.Lean
