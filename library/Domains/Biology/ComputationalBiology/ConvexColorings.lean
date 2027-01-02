/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# Number of convex colorings of a rooted binary tree

A `k`-state character on the leaves of a rooted phylogenetic tree `T` with `n` leaves is a
partition of the leaf set into `k` nonempty classes (colors, up to renaming). It is *convex*
(homoplasy-free) when the coloring can be extended to some internal vertices so that each color
class induces a connected rooted subgraph. Let `p_k(T)` be the number of convex `k`-colorings of
the leaves and `p(T) = ∑_{k ≥ 1} p_k(T)`.

**Theorem** (Alexeev and Alekseyev 2016, Theorem 1 in Section 2.1, quoting Steel 1992): if `T`
is a rooted binary tree with `n` leaves, then `p_k(T) = C(2n-k-1, k-1)` for `1 ≤ k ≤ n`, and
`p(T) = F_{2n-1}` where `F_m` is the `m`-th Fibonacci number (`F_1 = F_2 = 1`).

Trees are planar drawings (`PlaneTree`), the repository's notion of rooted binary tree: every
rooted binary phylogenetic tree (`RootedBinaryTree`, the quotient of drawings by swaps of
children) has such a drawing. Colors up to renaming are `Finpartition`s of the leaf set.
Convexity (`IsConvexPartition`) says each block extends to a connected vertex set, with the
extensions pairwise disjoint. The counts are `convexColoringCount` (`p_k`) and
`convexColoringTotal` (`p`, summed over `k ≤ n`; the `k = 0` summand vanishes on the nonempty
leaf set of a tree). `Nat.fib m` agrees with `F_m` for `m ≥ 1`.

## Main results

* `convexColoringCount_eq_choose_and_total_eq_fib`: `p_k(T) = C(2n-k-1, k-1)` for `1 ≤ k ≤ n`,
  and `p(T) = F_{2n-1}`.

## Implementation notes

The declarations keep the names they had as wanted statements.

The proof is a recursion on the tree, derived here. At a node with subtrees `l` and `r`, a convex
partition restricts to convex partitions of the leaves of `l` and of `r`, and at most one of its
blocks has leaves in both: the vertex set of such a block contains the root of the node and the
roots of both subtrees. Call a block *open* when some extension puts the root of the tree in its
vertex set. Every convex partition of the node either combines a convex partition of each
subtree, or merges an open block of the left subtree with an open block of the right one; and a
block of the node is open exactly when it is the merged block, or an open block of one subtree
combined with a convex partition of the other. With `P_T` the generating polynomial of convex
partitions by number of blocks and `U_T` that of convex partitions with a marked open block, by
number of the other blocks, this gives `P = P_l P_r + x U_l U_r` and
`U = U_l U_r + U_l P_r + P_l U_r`, with `P = x` and `U = 1` at a leaf. These are the recursions of
the entries of the powers of the matrix `[[x, x], [1, x + 1]]`, so `P_T` and `U_T` depend only on
the number of leaves; induction gives their coefficients as binomial coefficients, and the
diagonal sums of Pascal's triangle give the Fibonacci number.

## References

* N. Alexeev and M. A. Alekseyev, "Combinatorial scoring of phylogenetic networks",
  arXiv:1602.02841v2 (2016), doi:10.48550/arXiv.1602.02841, Theorem 1 (Section 2.1); the arXiv
  record gives the published version as Lecture Notes in Computer Science 9797 (2016), 560-572,
  doi:10.1007/978-3-319-42634-1_45.
* M. Steel (1992), Proposition 1, as cited by Alexeev and Alekseyev (2016), arXiv:1602.02841v2,
  Theorem 1 ("[5, Proposition 1]"; their reference [5] is "The complexity of reconstructing trees
  from qualitative characters and subtrees", Journal of Classification 9(1) (1992), 91-116).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

variable {α : Type} [DecidableEq α]

/-- The vertices of a planar tree: a leaf is a single vertex, and an internal vertex carries a
root together with the vertices of its two subtrees. -/
def Vert : PlaneTree α → Type _
  | .leaf _ => Unit
  | .node l r => Unit ⊕ Vert l ⊕ Vert r

/-- The root vertex of a planar tree. -/
def rootOf : (t : PlaneTree α) → Vert t
  | .leaf _ => ()
  | .node _ _ => .inl ()

/-- Adjacency of vertices of a planar tree: the root is adjacent to the roots of its two
subtrees, and vertices within a subtree keep the adjacency of that subtree. -/
def Adj : (t : PlaneTree α) → Vert t → Vert t → Prop
  | .leaf _, _, _ => False
  | .node l _, .inl _, .inr (.inl v) => v = rootOf l
  | .node l _, .inr (.inl v), .inl _ => v = rootOf l
  | .node _ r, .inl _, .inr (.inr w) => w = rootOf r
  | .node _ r, .inr (.inr w), .inl _ => w = rootOf r
  | .node l _, .inr (.inl v), .inr (.inl v') => Adj l v v'
  | .node _ r, .inr (.inr w), .inr (.inr w') => Adj r w w'
  | .node _ _, .inl _, .inl _ => False
  | .node _ _, .inr (.inl _), .inr (.inr _) => False
  | .node _ _, .inr (.inr _), .inr (.inl _) => False

/-- Paths within a vertex set: the trivial path at a vertex of the set, extended by adjacency
steps staying in the set. -/
inductive PathIn (t : PlaneTree α) (S : Finset (Vert t)) : Vert t → Vert t → Prop
  | refl (u : Vert t) (h : u ∈ S) : PathIn t S u u
  | step {u v w : Vert t} : PathIn t S u v → Adj t v w → w ∈ S → PathIn t S u w

/-- A vertex set is connected when any two of its vertices are joined by a path in it. -/
def IsConnectedSet (t : PlaneTree α) (S : Finset (Vert t)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, PathIn t S u v

/-- The set of leaf labels of a planar tree. -/
def leafFinset : PlaneTree α → Finset α
  | .leaf a => {a}
  | .node l r => leafFinset l ∪ leafFinset r

/-- The vertex carrying the leaf label `a` (leaf labels are assumed distinct; for a repeated
label, the leftmost leaf). -/
def leafVert : (t : PlaneTree α) → ∀ (a : α), a ∈ leafFinset t → Vert t
  | .leaf _, _, _ => ()
  | .node l r, a, h =>
      if hl : a ∈ leafFinset l then .inr (.inl (leafVert l a hl))
      else .inr (.inr (leafVert r a ((Finset.mem_union.mp h).resolve_left hl)))

/-- A partition of the leaf set is **convex** when each block extends to a connected vertex set,
with the extensions of distinct blocks pairwise disjoint: the coloring extends to some internal
vertices so that each color class induces a connected subgraph. -/
def IsConvexPartition (t : PlaneTree α) (F : Finpartition (leafFinset t)) : Prop :=
  ∃ S : (B : Finset α) → B ∈ F.parts → Finset (Vert t),
    (∀ B hB a ha, a ∈ B → leafVert t a ha ∈ S B hB) ∧
    (∀ B hB, IsConnectedSet t (S B hB)) ∧
    ∀ B hB B' hB', B ≠ B' → Disjoint (S B hB) (S B' hB')

open Classical in
/-- The number `p_k(T)` of convex `k`-colorings of the leaves: convex partitions into exactly
`k` nonempty blocks. -/
noncomputable def convexColoringCount (t : PlaneTree α) (k : ℕ) : ℕ :=
  Fintype.card {F : Finpartition (leafFinset t) // F.parts.card = k ∧ IsConvexPartition t F}

open Classical in
/-- The total number `p(T) = ∑_{k ≥ 1} p_k(T)` of convex colorings of the leaves. -/
noncomputable def convexColoringTotal (t : PlaneTree α) : ℕ :=
  ∑ k ∈ Finset.range ((leafFinset t).card + 1), convexColoringCount t k

end WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

namespace WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

variable {α : Type}

/-- Equality of vertices is decidable. -/
@[instance_reducible] private def vertDecEq : (t : PlaneTree α) → DecidableEq (Vert t)
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node l r =>
    @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq Unit))
      (@instDecidableEqSum _ _ (vertDecEq l) (vertDecEq r))

attribute [local instance] vertDecEq

/-! ### The polynomials of the powers of a matrix -/

section Algebra

open Polynomial Finset

private noncomputable def AB : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (1, 0)
  | n + 1 => (X * ((AB n).1 + (AB n).2), (AB n).1 + (1 + X) * (AB n).2)

private theorem AB_add (a b : ℕ) :
    (AB (a + b)).1 = (AB a).1 * (AB b).1 + X * (AB a).2 * (AB b).2 ∧
    (AB (a + b)).2 = (AB a).2 * (AB b).2 + (AB a).2 * (AB b).1 + (AB a).1 * (AB b).2 := by
  induction b with
  | zero => simp [AB]
  | succ b ih =>
    rw [← add_assoc]
    simp only [AB]
    rw [ih.1, ih.2]
    constructor <;> ring

private theorem coeff_AB (n : ℕ) :
    (∀ k, ((AB (n + 1)).1).coeff (k + 1) = (2 * n - k).choose k) ∧
    ((AB (n + 1)).1).coeff 0 = 0 ∧
    ∀ j, ((AB (n + 1)).2).coeff j = (2 * n + 1 - j).choose j := by
  induction n with
  | zero =>
    refine ⟨fun k => ?_, by simp [AB], fun j => ?_⟩
    · simp only [AB, add_zero, mul_one, coeff_X]
      rcases k with _ | k <;> simp
    · simp only [AB, mul_zero, add_zero, coeff_one]
      rcases j with _ | _ | j <;> simp
  | succ n ih =>
    obtain ⟨hA, hA0, hB⟩ := ih
    refine ⟨fun k => ?_, by simp [AB], fun j => ?_⟩
    · rw [show n + 1 + 1 = (n + 1) + 1 from rfl]
      simp only [AB] at hA hA0 hB ⊢
      rw [coeff_X_mul, coeff_add]
      rcases k with _ | k
      · rw [hA0, hB]; simp
      · rw [hA, hB]
        rcases le_or_gt k (2 * n) with hk | hk
        · rw [show 2 * n + 1 - (k + 1) = 2 * n - k by omega,
            show 2 * (n + 1) - (k + 1) = (2 * n - k) + 1 by omega, Nat.choose_succ_succ']
        · rw [show 2 * n - k = 0 by omega, show 2 * n + 1 - (k + 1) = 0 by omega,
            show 2 * (n + 1) - (k + 1) = 0 by omega]
          simp [Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
    · simp only [AB] at hA hA0 hB ⊢
      rw [add_mul, one_mul, coeff_add, coeff_add]
      rcases j with _ | j
      · rw [hA0, hB, coeff_X_mul_zero]; simp
      · rw [hA, hB, coeff_X_mul, hB]
        rcases le_or_gt j (2 * n) with hj | hj
        · rw [show 2 * n + 1 - (j + 1) = 2 * n - j by omega,
            show 2 * n + 1 - j = (2 * n - j) + 1 by omega,
            show 2 * (n + 1) + 1 - (j + 1) = ((2 * n - j) + 1) + 1 by omega,
            Nat.choose_succ_succ' ((2 * n - j) + 1), Nat.choose_succ_succ' (2 * n - j)]
          ring
        · rw [show 2 * n - j = 0 by omega, show 2 * n + 1 - (j + 1) = 0 by omega]
          rw [show 2 * n + 1 - j = 0 by omega]
          rcases Nat.lt_or_ge j (2 * n + 2) with hj' | hj'
          · rw [show 2 * (n + 1) + 1 - (j + 1) = 1 by omega]
            simp [Nat.choose_eq_zero_of_lt (show 0 < j by omega),
              Nat.choose_eq_zero_of_lt (show 1 < j + 1 by omega)]
          · rw [show 2 * (n + 1) + 1 - (j + 1) = 0 by omega]
            simp [Nat.choose_eq_zero_of_lt (show 0 < j by omega)]

private theorem sum_choose_eq_fib (N : ℕ) :
    ∑ k ∈ range (N + 1), (2 * N - k).choose k = Nat.fib (2 * N + 1) := by
  have h1 : ∑ p ∈ antidiagonal (2 * N), p.1.choose p.2 =
      ∑ k ∈ range (2 * N + 1), (2 * N - k).choose k := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => i.choose j),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    congr 1; omega
  rw [Nat.fib_succ_eq_sum_choose, h1]
  refine Finset.sum_subset (fun x hx => by simp only [mem_range] at hx ⊢; omega) ?_
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  exact Nat.choose_eq_zero_of_lt (by omega)

end Algebra

/-! ### Paths -/

private theorem adj_symm : ∀ (t : PlaneTree α) (u v : Vert t), Adj t u v → Adj t v u
  | .leaf _, _, _, h => h.elim
  | .node l r, u, v, h => by
    rcases u with ⟨⟩ | u | u <;> rcases v with ⟨⟩ | v | v <;>
      first
      | exact h
      | exact adj_symm l u v h
      | exact adj_symm r u v h

section PathIn

variable {t : PlaneTree α} {S S' : Finset (Vert t)} {u v w : Vert t}

private theorem PathIn.right_mem (h : PathIn t S u v) : v ∈ S := by
  cases h with
  | refl hu => exact hu
  | step _ _ hw => exact hw

private theorem PathIn.trans (h₁ : PathIn t S u v) (h₂ : PathIn t S v w) : PathIn t S u w := by
  induction h₂ with
  | refl _ => exact h₁
  | step _ hadj hw ih => exact .step ih hadj hw

private theorem PathIn.symm (h : PathIn t S u v) : PathIn t S v u := by
  induction h with
  | refl hu => exact .refl _ hu
  | step hp hadj hw ih =>
    exact (PathIn.step (.refl _ hw) (adj_symm _ _ _ hadj) hp.right_mem).trans ih

private theorem PathIn.mono (h : PathIn t S u v) (hS : S ⊆ S') : PathIn t S' u v := by
  induction h with
  | refl hu => exact .refl _ (hS hu)
  | step _ hadj hw ih => exact .step ih hadj (hS hw)

end PathIn

/-- A vertex of the left subtree, as a vertex of the node. -/
private def vl {l r : PlaneTree α} (v : Vert l) : Vert (.node l r) := Sum.inr (Sum.inl v)

/-- A vertex of the right subtree, as a vertex of the node. -/
private def vr {l r : PlaneTree α} (v : Vert r) : Vert (.node l r) := Sum.inr (Sum.inr v)

private theorem vl_injective {l r : PlaneTree α} : Function.Injective (vl (l := l) (r := r)) :=
  fun _ _ h => Sum.inl_injective (Sum.inr_injective h)

private theorem vr_injective {l r : PlaneTree α} : Function.Injective (vr (l := l) (r := r)) :=
  fun _ _ h => Sum.inr_injective (Sum.inr_injective h)

section Branch

variable [DecidableEq α] {s t l r : PlaneTree α}

/-- The vertex map `f` puts the tree `s` into the tree `t` as a branch below the root: it is
injective, preserves and reflects adjacency, and sends the leaf of `s` with a given label to the
leaf of `t` with that label, every label of `s` being one of `t`; the root of `t` is outside
its image, and the only edge leaving the image joins the images of the root of `s` to the root
of `t`. -/
private structure IsBranch (s t : PlaneTree α) (f : Vert s → Vert t) : Prop where
  inj : Function.Injective f
  adj_iff {u v : Vert s} : Adj t (f u) (f v) ↔ Adj s u v
  adj_root : Adj t (f (rootOf s)) (rootOf t)
  root_ne (v : Vert s) : rootOf t ≠ f v
  eq_of_adj {v : Vert s} {y : Vert t} : Adj t (f v) y → (∀ w, y ≠ f w) →
    v = rootOf s ∧ y = rootOf t
  subset : leafFinset s ⊆ leafFinset t
  leaf_eq {a : α} (ha : a ∈ leafFinset s) (h : a ∈ leafFinset t) :
    leafVert t a h = f (leafVert s a ha)

/-- The left subtree `l` is a branch of the node. -/
private theorem isBranch_vl : IsBranch l (.node l r) vl where
  inj := vl_injective
  adj_iff := Iff.rfl
  adj_root := rfl
  root_ne _ h := by cases h
  eq_of_adj {_ y} h hy := by
    rcases y with ⟨⟩ | y | y
    · exact ⟨h, rfl⟩
    · exact (hy y rfl).elim
    · exact h.elim
  subset := Finset.subset_union_left
  leaf_eq ha _ := dite_eq_left ha

/-- When the leaf sets of `l` and `r` are disjoint, `r` is a branch of the node. -/
private theorem isBranch_vr (hd : Disjoint (leafFinset l) (leafFinset r)) :
    IsBranch r (.node l r) vr where
  inj := vr_injective
  adj_iff := Iff.rfl
  adj_root := rfl
  root_ne _ h := by cases h
  eq_of_adj {_ y} h hy := by
    rcases y with ⟨⟩ | y | y
    · exact ⟨h, rfl⟩
    · exact h.elim
    · exact (hy y rfl).elim
  subset := Finset.subset_union_right
  leaf_eq ha _ := dite_eq_right (Finset.disjoint_right.1 hd ha)

namespace IsBranch

variable {f : Vert s → Vert t}

private theorem isConnectedSet_image (hf : IsBranch s t f) {S : Finset (Vert s)}
    (h : IsConnectedSet s S) : IsConnectedSet t (S.image f) := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
  induction h u hu v hv with
  | refl _ => exact .refl _ hx
  | step hp hadj hw ih =>
    exact .step (ih hp.right_mem (Finset.mem_image_of_mem _ hp.right_mem)) (hf.adj_iff.2 hadj) hy

/-- A path of `t` that starts in the branch `s`: while it ends there, `s` contains a path between
the same ends; once it has left, it has passed through the root of `t` and `s` contains a path
from its start to its root. -/
private theorem proj_aux (hf : IsBranch s t f) {S : Finset (Vert t)} {u : Vert s}
    {y : Vert t} (h : PathIn t S (f u) y) :
    (∀ v, y = f v → PathIn s (S.preimage f hf.inj.injOn) u v) ∧
      ((∀ v, y ≠ f v) →
        PathIn s (S.preimage f hf.inj.injOn) u (rootOf s) ∧ rootOf t ∈ S) := by
  induction h with
  | refl hy =>
    refine ⟨fun v hv => ?_, fun hne => (hne u rfl).elim⟩
    rw [← hf.inj hv]
    exact .refl _ (Finset.mem_preimage.2 hy)
  | @step y z hp hadj hz ih =>
    by_cases hy : ∃ v, y = f v
    · obtain ⟨y, rfl⟩ := hy
      refine ⟨fun v hv => ?_, fun hne => ?_⟩
      · subst hv
        exact .step (ih.1 y rfl) (hf.adj_iff.1 hadj) (Finset.mem_preimage.2 hz)
      · obtain ⟨rfl, rfl⟩ := hf.eq_of_adj hadj hne
        exact ⟨ih.1 _ rfl, hz⟩
    · have hy := not_exists.1 hy
      refine ⟨fun v hv => ?_, fun _ => ih.2 hy⟩
      subst hv
      rw [(hf.eq_of_adj (adj_symm _ _ _ hadj) hy).1]
      exact (ih.2 hy).1

/-- A path of `t` from the branch `s` to a vertex outside it passes through the roots of `s`
and `t`. -/
private theorem root_mem (hf : IsBranch s t f) {S : Finset (Vert t)} {u : Vert s} {y : Vert t}
    (h : PathIn t S (f u) y) (hy : ∀ v, y ≠ f v) : f (rootOf s) ∈ S ∧ rootOf t ∈ S :=
  ((hf.proj_aux h).2 hy).imp_left fun h => Finset.mem_preimage.1 h.right_mem

end IsBranch

end Branch

/-! ### Connected vertex sets -/

section Connected

variable {t : PlaneTree α}

private theorem isConnectedSet_singleton (x : Vert t) : IsConnectedSet t {x} := by
  intro u hu v hv
  rw [Finset.mem_singleton] at hu hv
  subst hu hv
  exact .refl _ (Finset.mem_singleton_self _)

private theorem isConnectedSet_union {A B : Finset (Vert t)} {x : Vert t}
    (hA : IsConnectedSet t A) (hB : IsConnectedSet t B) (hxA : x ∈ A) (hxB : x ∈ B) :
    IsConnectedSet t (A ∪ B) := by
  have hA' : ∀ u ∈ A, PathIn t (A ∪ B) u x := fun u hu =>
    (hA u hu x hxA).mono Finset.subset_union_left
  have hB' : ∀ u ∈ B, PathIn t (A ∪ B) u x := fun u hu =>
    (hB u hu x hxB).mono Finset.subset_union_right
  have h : ∀ u ∈ A ∪ B, PathIn t (A ∪ B) u x := fun u hu => by
    rcases Finset.mem_union.1 hu with hu | hu
    · exact hA' u hu
    · exact hB' u hu
  intro u hu v hv
  exact (h u hu).trans (h v hv).symm

/-- A connected set stays connected when a vertex adjacent to one of its members is added. -/
private theorem isConnectedSet_insert {A : Finset (Vert t)} {x y : Vert t}
    (hA : IsConnectedSet t A) (hx : x ∈ A) (h : Adj t x y) : IsConnectedSet t (insert y A) := by
  have hy : ∀ u ∈ insert y A, PathIn t (insert y A) u y := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact .refl _ hu
    · exact .step ((hA u hu x hx).mono (Finset.subset_insert _ _)) h (Finset.mem_insert_self _ _)
  exact fun u hu v hv => (hy u hu).trans (hy v hv).symm

end Connected

/-! ### Extensions of partitions -/

section Ext

variable [DecidableEq α]

/-- An extension of a partition of the leaves: a vertex set for each block, containing the
block's leaves, connected, and disjoint for distinct blocks. -/
private def IsExt (t : PlaneTree α) (F : Finpartition (leafFinset t))
    (S : Finset α → Finset (Vert t)) : Prop :=
  (∀ B ∈ F.parts, ∀ a (ha : a ∈ leafFinset t), a ∈ B → leafVert t a ha ∈ S B) ∧
  (∀ B ∈ F.parts, IsConnectedSet t (S B)) ∧
  (∀ B ∈ F.parts, ∀ B' ∈ F.parts, B ≠ B' → Disjoint (S B) (S B'))

private theorem isConvexPartition_iff {t : PlaneTree α} {F : Finpartition (leafFinset t)} :
    IsConvexPartition t F ↔ ∃ S, IsExt t F S := by
  constructor
  · rintro ⟨S, h₁, h₂, h₃⟩
    classical
    refine ⟨fun B => if hB : B ∈ F.parts then S B hB else ∅, fun B hB a ha haB => ?_,
      fun B hB => ?_, fun B hB B' hB' hne => ?_⟩
    · simp only [hB, ↓reduceDIte]
      exact h₁ B hB a ha haB
    · simp only [hB, ↓reduceDIte]
      exact h₂ B hB
    · simp only [hB, hB', ↓reduceDIte]
      exact h₃ B hB B' hB' hne
  · rintro ⟨S, h₁, h₂, h₃⟩
    exact ⟨fun B _ => S B, h₁, h₂, h₃⟩

/-- A block is open when some extension puts the root of the tree in the block's vertex set. -/
private def IsOpenBlock (t : PlaneTree α) (F : Finpartition (leafFinset t)) (B : Finset α) :
    Prop :=
  B ∈ F.parts ∧ ∃ S, IsExt t F S ∧ rootOf t ∈ S B

variable {s t l r : PlaneTree α}

/-- If an extension of the partition `F` of the leaves of `t` avoids the root of `t`, and the
vertex set of the block `D` contains a vertex `x` adjacent to that root, then `D` is open. -/
private theorem IsExt.isOpenBlock_of_adj {F : Finpartition (leafFinset t)}
    {S : Finset α → Finset (Vert t)} (hS : IsExt t F S) {D : Finset α} (hD : D ∈ F.parts)
    {x : Vert t} (hx : x ∈ S D) (hadj : Adj t x (rootOf t))
    (hroot : ∀ X ∈ F.parts, rootOf t ∉ S X) : IsOpenBlock t F D := by
  have hdisj : ∀ X ∈ F.parts, X ≠ D → Disjoint (insert (rootOf t) (S D)) (S X) :=
    fun X hX hne => Finset.disjoint_insert_left.2 ⟨hroot X hX, hS.2.2 D hD X hX hne.symm⟩
  refine ⟨hD, Function.update S D (insert (rootOf t) (S D)), ⟨fun X hX a ha haX => ?_,
    fun X hX => ?_, fun X hX Y hY hne => ?_⟩, by simp⟩
  · rcases eq_or_ne X D with rfl | hXD
    · simpa using Or.inr (hS.1 X hX a ha haX)
    · simpa [hXD] using hS.1 X hX a ha haX
  · rcases eq_or_ne X D with rfl | hXD
    · simpa using isConnectedSet_insert (hS.2.1 X hX) hx hadj
    · simpa [hXD] using hS.2.1 X hX
  · rcases eq_or_ne X D with rfl | hXD
    · simpa [hne.symm] using hdisj Y hY hne.symm
    · rcases eq_or_ne Y D with rfl | hYD
      · simpa [hXD] using (hdisj X hX hXD).symm
      · simpa [hXD, hYD] using hS.2.2 X hX Y hY hne

private theorem mem_restrict {s t : Finset α} {F : Finpartition t} (h : s ⊆ t) {B' : Finset α} :
    B' ∈ (F.restrict h).parts ↔ B'.Nonempty ∧ ∃ B ∈ F.parts, B ∩ s = B' := by
  change B' ∈ (F.parts.image (· ⊓ s)).erase ⊥ ↔ _
  simp only [Finset.mem_erase, Finset.mem_image, ne_eq, Finset.bot_eq_empty,
    Finset.nonempty_iff_ne_empty]

namespace IsBranch

variable {f : Vert s → Vert t} {F : Finpartition (leafFinset t)} {S : Finset α → Finset (Vert t)}

/-- The extension induced on the branch `s`. -/
private noncomputable def ext (hf : IsBranch s t f) (F : Finpartition (leafFinset t))
    (S : Finset α → Finset (Vert t)) (B' : Finset α) : Finset (Vert s) :=
  (F.parts.filter (fun B => B ∩ leafFinset s = B')).biUnion
    fun B => (S B).preimage f hf.inj.injOn

/-- For a block `B` of `F` with a leaf in the branch `s`, the vertex set of its trace is the part
of `S B` in the branch. -/
private theorem mem_ext (hf : IsBranch s t f) {B : Finset α} (hB : B ∈ F.parts)
    (hne : (B ∩ leafFinset s).Nonempty) {v : Vert s} :
    v ∈ hf.ext F S (B ∩ leafFinset s) ↔ f v ∈ S B := by
  simp only [ext, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_preimage]
  refine ⟨fun ⟨B₁, ⟨hB₁, e⟩, h⟩ => ?_, fun h => ⟨B, ⟨hB, rfl⟩, h⟩⟩
  obtain ⟨c, hc⟩ := hne
  rwa [F.eq_of_mem_parts hB hB₁ (Finset.mem_inter.1 hc).1 (Finset.mem_inter.1 (e ▸ hc)).1]

private theorem leaf_mem (hf : IsBranch s t f) (hS : IsExt t F S) {B : Finset α}
    (hB : B ∈ F.parts) {a : α} (ha : a ∈ leafFinset s) (haB : a ∈ B) : f (leafVert s a ha) ∈ S B :=
  hf.leaf_eq ha (hf.subset ha) ▸ hS.1 B hB a _ haB

private theorem isExt_restrict (hf : IsBranch s t f) (hS : IsExt t F S) :
    IsExt s (F.restrict hf.subset) (hf.ext F S) := by
  refine ⟨fun B' hB' a ha haB => ?_, fun B' hB' => ?_, fun B₁' hB₁' B₂' hB₂' hne => ?_⟩
  · obtain ⟨hn, B, hB, rfl⟩ := (mem_restrict hf.subset).1 hB'
    exact (hf.mem_ext hB hn).2 (hf.leaf_mem hS hB ha (Finset.mem_inter.1 haB).1)
  · obtain ⟨hn, B, hB, rfl⟩ := (mem_restrict hf.subset).1 hB'
    intro x hx y hy
    have hpath := hS.2.1 B hB _ ((hf.mem_ext hB hn).1 hx) _ ((hf.mem_ext hB hn).1 hy)
    exact ((hf.proj_aux hpath).1 y rfl).mono fun v hv =>
      (hf.mem_ext hB hn).2 (Finset.mem_preimage.1 hv)
  · obtain ⟨hn₁, B₁, hB₁, rfl⟩ := (mem_restrict hf.subset).1 hB₁'
    obtain ⟨hn₂, B₂, hB₂, rfl⟩ := (mem_restrict hf.subset).1 hB₂'
    exact Finset.disjoint_left.2 fun v hv hv' =>
      Finset.disjoint_left.1 (hS.2.2 B₁ hB₁ B₂ hB₂ fun h => hne (h ▸ rfl))
        ((hf.mem_ext hB₁ hn₁).1 hv) ((hf.mem_ext hB₂ hn₂).1 hv')

private theorem isConvexPartition_restrict (hf : IsBranch s t f)
    (hF : IsConvexPartition t F) : IsConvexPartition s (F.restrict hf.subset) :=
  let ⟨_, hS⟩ := isConvexPartition_iff.1 hF
  isConvexPartition_iff.2 ⟨_, hf.isExt_restrict hS⟩

/-- If a block `D` of `F` has a leaf in the branch `s`, and its vertex set in an extension of `F`
contains the image of the root of `s`, then its trace is open in the restriction of `F`. -/
private theorem isOpenBlock_restrict (hf : IsBranch s t f) (hS : IsExt t F S) {D : Finset α}
    (hD : D ∈ F.parts) (hne : (D ∩ leafFinset s).Nonempty) (hr : f (rootOf s) ∈ S D) :
    IsOpenBlock s (F.restrict hf.subset) (D ∩ leafFinset s) :=
  ⟨(mem_restrict hf.subset).2 ⟨hne, D, hD, rfl⟩, _, hf.isExt_restrict hS,
    (hf.mem_ext hD hne).2 hr⟩

/-- An open block of `F` whose leaves all lie in the branch `s` is open in the restriction
of `F`. -/
private theorem isOpenBlock_restrict_of_subset (hf : IsBranch s t f) {D : Finset α}
    (hD : IsOpenBlock t F D) (hDs : D ⊆ leafFinset s) : IsOpenBlock s (F.restrict hf.subset) D := by
  obtain ⟨hDF, S, hS, hroot⟩ := hD
  obtain ⟨a, ha⟩ := F.nonempty_of_mem_parts hDF
  have h := hf.root_mem (hS.2.1 D hDF _ (hf.leaf_mem hS hDF (hDs ha) ha) _ hroot) hf.root_ne
  have hDD : D ∩ leafFinset s = D := Finset.inter_eq_left.2 hDs
  simpa only [hDD] using hf.isOpenBlock_restrict hS hDF (hDD.symm ▸ ⟨a, ha⟩) h.1

end IsBranch

/-- The partition of the left leaves induced by a partition of the leaves of the node. -/
private def resL (F : Finpartition (leafFinset (.node l r))) : Finpartition (leafFinset l) :=
  F.restrict (b := leafFinset l) Finset.subset_union_left

/-- The partition of the right leaves induced by a partition of the leaves of the node. -/
private def resR (F : Finpartition (leafFinset (.node l r))) : Finpartition (leafFinset r) :=
  F.restrict (b := leafFinset r) Finset.subset_union_right

end Ext

/-! ### Combining and merging partitions of the two subtrees -/

section Constructions

variable [DecidableEq α] {l r : PlaneTree α}

/-- A block straddles the two subtrees when it has leaves in both. -/
private def Straddles (l r : PlaneTree α) (B : Finset α) : Prop :=
  (B ∩ leafFinset l).Nonempty ∧ (B ∩ leafFinset r).Nonempty

/-- The partition of the leaves of the node whose blocks are those of the two subtrees. -/
private def combine (hd : Disjoint (leafFinset l) (leafFinset r))
    (FL : Finpartition (leafFinset l)) (FR : Finpartition (leafFinset r)) :
    Finpartition (leafFinset (.node l r)) where
  parts := FL.parts ∪ FR.parts
  supIndep := FL.supIndep.union FR.supIndep (by rwa [FL.sup_parts, FR.sup_parts])
  sup_parts := by rw [Finset.sup_union, FL.sup_parts, FR.sup_parts]; rfl
  bot_notMem h := (Finset.mem_union.1 h).elim FL.bot_notMem FR.bot_notMem

private theorem combine_parts (hd : Disjoint (leafFinset l) (leafFinset r))
    (FL : Finpartition (leafFinset l)) (FR : Finpartition (leafFinset r)) :
    (combine hd FL FR).parts = FL.parts ∪ FR.parts := rfl

/-- The partition of the leaves of the node obtained from partitions of the two subtrees by
merging the block `B` of the left one with the block `C` of the right one. -/
private def merge (hd : Disjoint (leafFinset l) (leafFinset r))
    (FL : Finpartition (leafFinset l)) {B : Finset α} (hB : B ∈ FL.parts)
    (FR : Finpartition (leafFinset r)) {C : Finset α} (hC : C ∈ FR.parts) :
    Finpartition (leafFinset (.node l r)) where
  parts := insert (B ∪ C) (FL.parts.erase B ∪ FR.parts.erase C)
  supIndep := by
    have hL := FL.supIndep (Finset.erase_subset B _) hB (Finset.notMem_erase B _)
    have hR := FR.supIndep (Finset.erase_subset C _) hC (Finset.notMem_erase C _)
    have hL' := (Finset.sup_mono (f := id) (Finset.erase_subset B _)).trans FL.sup_parts.le
    have hR' := (Finset.sup_mono (f := id) (Finset.erase_subset C _)).trans FR.sup_parts.le
    refine ((FL.supIndep.subset (Finset.erase_subset _ _)).union
      (FR.supIndep.subset (Finset.erase_subset _ _)) (hd.mono hL' hR')).insert ?_
    rw [Finset.sup_union]
    exact (hL.sup_right (hd.mono (FL.le hB) hR')).sup_left
      ((hd.symm.mono (FR.le hC) hL').sup_right hR)
  sup_parts := by
    have hL : B ⊔ (FL.parts.erase B).sup id = leafFinset l := by
      rw [← id_eq B, ← Finset.sup_insert, id_eq, Finset.insert_erase hB, FL.sup_parts]
    have hR : C ⊔ (FR.parts.erase C).sup id = leafFinset r := by
      rw [← id_eq C, ← Finset.sup_insert, id_eq, Finset.insert_erase hC, FR.sup_parts]
    rw [Finset.sup_insert, Finset.sup_union, id_eq, sup_sup_sup_comm, hL, hR]
    rfl
  bot_notMem h := by
    rcases Finset.mem_insert.1 h with h | h
    · exact FL.ne_empty hB (Finset.union_eq_empty.1 h.symm).1
    · exact (Finset.mem_union.1 h).elim (fun h => FL.bot_notMem (Finset.mem_of_mem_erase h))
        fun h => FR.bot_notMem (Finset.mem_of_mem_erase h)

private theorem merge_parts (hd : Disjoint (leafFinset l) (leafFinset r))
    (FL : Finpartition (leafFinset l)) {B : Finset α} (hB : B ∈ FL.parts)
    (FR : Finpartition (leafFinset r)) {C : Finset α} (hC : C ∈ FR.parts) :
    (merge hd FL hB FR hC).parts = insert (B ∪ C) (FL.parts.erase B ∪ FR.parts.erase C) := rfl

/-- Two partitions of `s` are equal when every block of the first is a block of the second. -/
private theorem eq_of_parts_subset {s : Finset α} {F G : Finpartition s}
    (h : F.parts ⊆ G.parts) : F = G := by
  ext1
  refine h.antisymm fun B hB => ?_
  obtain ⟨c, hc⟩ := G.nonempty_of_mem_parts hB
  obtain ⟨B', hB', hc'⟩ := F.exists_mem (G.subset hB hc)
  exact G.eq_of_mem_parts (h hB') hB hc' hc ▸ hB'

end Constructions

section RoundTrip

variable [DecidableEq α] {l r : PlaneTree α} (hd : Disjoint (leafFinset l) (leafFinset r))
include hd

omit hd in
private theorem inter_eq_self_of_subset {X Y : Finset α} (h : X ⊆ Y) : X ∩ Y = X :=
  Finset.inter_eq_left.2 h

private theorem inter_left_eq_empty {X : Finset α} (h : X ⊆ leafFinset r) :
    X ∩ leafFinset l = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.1 (hd.symm.mono_left h)

private theorem inter_right_eq_empty {X : Finset α} (h : X ⊆ leafFinset l) :
    X ∩ leafFinset r = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.1 (hd.mono_left h)

private theorem union_inter_left {B C : Finset α} (hB : B ⊆ leafFinset l)
    (hC : C ⊆ leafFinset r) : (B ∪ C) ∩ leafFinset l = B := by
  rw [Finset.union_inter_distrib_right, inter_eq_self_of_subset hB, inter_left_eq_empty hd hC,
    Finset.union_empty]

private theorem union_inter_right {B C : Finset α} (hB : B ⊆ leafFinset l)
    (hC : C ⊆ leafFinset r) : (B ∪ C) ∩ leafFinset r = C := by
  rw [Finset.union_inter_distrib_right, inter_eq_self_of_subset hC,
    inter_right_eq_empty hd hB, Finset.empty_union]

private theorem not_straddles_combine (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) :
    ∀ B ∈ (combine hd FL FR).parts, ¬Straddles l r B := by
  intro B hB hst
  rcases Finset.mem_union.1 hB with hB | hB
  · exact Finset.not_nonempty_empty (inter_right_eq_empty hd (FL.subset hB) ▸ hst.2)
  · exact Finset.not_nonempty_empty (inter_left_eq_empty hd (FR.subset hB) ▸ hst.1)

private theorem straddles_union {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {B C : Finset α} (hB : B ∈ FL.parts)
    (hC : C ∈ FR.parts) : Straddles l r (B ∪ C) := by
  refine ⟨?_, ?_⟩
  · rw [union_inter_left hd (FL.subset hB) (FR.subset hC)]
    exact FL.nonempty_of_mem_parts hB
  · rw [union_inter_right hd (FL.subset hB) (FR.subset hC)]
    exact FR.nonempty_of_mem_parts hC

private theorem erase_union_erase_subset (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) (B C : Finset α) :
    FL.parts.erase B ∪ FR.parts.erase C ⊆ (combine hd FL FR).parts :=
  Finset.union_subset_union (Finset.erase_subset _ _) (Finset.erase_subset _ _)

private theorem union_notMem_erase {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {B C : Finset α} (hB : B ∈ FL.parts)
    (hC : C ∈ FR.parts) : B ∪ C ∉ FL.parts.erase B ∪ FR.parts.erase C := fun h =>
  not_straddles_combine hd FL FR _ (erase_union_erase_subset hd FL FR B C h)
    (straddles_union hd hB hC)

private theorem resL_combine (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) : resL (combine hd FL FR) = FL :=
  eq_of_parts_subset fun B' hB' => by
    obtain ⟨hne, B, hB, rfl⟩ := (mem_restrict _).1 hB'
    rcases Finset.mem_union.1 hB with hB | hB
    · rwa [inter_eq_self_of_subset (FL.subset hB)]
    · exact absurd (inter_left_eq_empty hd (FR.subset hB)) hne.ne_empty

private theorem resR_combine (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) : resR (combine hd FL FR) = FR :=
  eq_of_parts_subset fun B' hB' => by
    obtain ⟨hne, B, hB, rfl⟩ := (mem_restrict _).1 hB'
    rcases Finset.mem_union.1 hB with hB | hB
    · exact absurd (inter_right_eq_empty hd (FL.subset hB)) hne.ne_empty
    · rwa [inter_eq_self_of_subset (FR.subset hB)]

private theorem resL_merge (FL : Finpartition (leafFinset l)) {B : Finset α}
    (hB : B ∈ FL.parts) (FR : Finpartition (leafFinset r)) {C : Finset α}
    (hC : C ∈ FR.parts) : resL (merge hd FL hB FR hC) = FL :=
  eq_of_parts_subset fun B' hB' => by
    obtain ⟨hne, X, hX, rfl⟩ := (mem_restrict _).1 hB'
    rcases Finset.mem_insert.1 hX with rfl | hX
    · rwa [union_inter_left hd (FL.subset hB) (FR.subset hC)]
    · rw [← resL_combine hd FL FR]
      exact (mem_restrict _).2 ⟨hne, X, erase_union_erase_subset hd FL FR B C hX, rfl⟩

private theorem resR_merge (FL : Finpartition (leafFinset l)) {B : Finset α}
    (hB : B ∈ FL.parts) (FR : Finpartition (leafFinset r)) {C : Finset α}
    (hC : C ∈ FR.parts) : resR (merge hd FL hB FR hC) = FR :=
  eq_of_parts_subset fun B' hB' => by
    obtain ⟨hne, X, hX, rfl⟩ := (mem_restrict _).1 hB'
    rcases Finset.mem_insert.1 hX with rfl | hX
    · rwa [union_inter_right hd (FL.subset hB) (FR.subset hC)]
    · rw [← resR_combine hd FL FR]
      exact (mem_restrict _).2 ⟨hne, X, erase_union_erase_subset hd FL FR B C hX, rfl⟩

private theorem disjoint_parts (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) : Disjoint FL.parts FR.parts := by
  rw [Finset.disjoint_left]
  intro X hXL hXR
  obtain ⟨c, hc⟩ := FL.nonempty_of_mem_parts hXL
  exact Finset.disjoint_left.1 hd (FL.subset hXL hc) (FR.subset hXR hc)

private theorem card_combine (FL : Finpartition (leafFinset l))
    (FR : Finpartition (leafFinset r)) :
    (combine hd FL FR).parts.card = FL.parts.card + FR.parts.card := by
  rw [combine_parts, Finset.card_union_of_disjoint (disjoint_parts hd FL FR)]

private theorem card_merge (FL : Finpartition (leafFinset l)) {B : Finset α}
    (hB : B ∈ FL.parts) (FR : Finpartition (leafFinset r)) {C : Finset α}
    (hC : C ∈ FR.parts) :
    (merge hd FL hB FR hC).parts.card + 1 = FL.parts.card + FR.parts.card := by
  have hdisj : Disjoint (FL.parts.erase B) (FR.parts.erase C) :=
    (disjoint_parts hd FL FR).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  rw [merge_parts, Finset.card_insert_of_notMem (union_notMem_erase hd hB hC),
    Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hB, Finset.card_erase_of_mem hC]
  have h₁ := Finset.card_pos.2 ⟨B, hB⟩
  have h₂ := Finset.card_pos.2 ⟨C, hC⟩
  omega

omit hd in
/-- A nonempty block of the node that does not straddle lies on one side. -/
private theorem subset_or_subset {X : Finset α} (hX : X ⊆ leafFinset (.node l r))
    (h : ¬Straddles l r X) :
    X ∩ leafFinset r = ∅ ∧ X ⊆ leafFinset l ∨ X ∩ leafFinset l = ∅ ∧ X ⊆ leafFinset r := by
  simp only [Straddles, not_and, Finset.not_nonempty_iff_eq_empty] at h
  by_cases hL : (X ∩ leafFinset l).Nonempty
  · have hR := h hL
    refine Or.inl ⟨hR, fun x hx => ?_⟩
    rcases Finset.mem_union.1 (hX hx) with h' | h'
    · exact h'
    · exact absurd (Finset.mem_inter.2 ⟨hx, h'⟩) (hR ▸ Finset.notMem_empty x)
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    refine Or.inr ⟨hL, fun x hx => ?_⟩
    rcases Finset.mem_union.1 (hX hx) with h' | h'
    · exact absurd (Finset.mem_inter.2 ⟨hx, h'⟩) (hL ▸ Finset.notMem_empty x)
    · exact h'

omit hd in
/-- The nonempty traces on the two subtrees of a block of `F` that does not straddle are blocks
of `F`. -/
private theorem inter_mem_parts {F : Finpartition (leafFinset (.node l r))} {B : Finset α}
    (hB : B ∈ F.parts) (h : ¬Straddles l r B) :
    ((B ∩ leafFinset l).Nonempty → B ∩ leafFinset l ∈ F.parts) ∧
      ((B ∩ leafFinset r).Nonempty → B ∩ leafFinset r ∈ F.parts) := by
  rcases subset_or_subset (F.subset hB) h with ⟨e, h⟩ | ⟨e, h⟩ <;>
    simp [e, inter_eq_self_of_subset h, hB]

/-- A partition of the leaves of the node with no straddling block is the combination of its
restrictions. -/
private theorem combine_res {F : Finpartition (leafFinset (.node l r))}
    (hF : ∀ B ∈ F.parts, ¬Straddles l r B) : combine hd (resL F) (resR F) = F :=
  eq_of_parts_subset fun X hX => by
    rcases Finset.mem_union.1 hX with hX | hX <;>
      obtain ⟨hne, B, hB, rfl⟩ := (mem_restrict _).1 hX
    · exact (inter_mem_parts hB (hF B hB)).1 hne
    · exact (inter_mem_parts hB (hF B hB)).2 hne

omit hd in
private theorem mem_resL_of_straddles {F : Finpartition (leafFinset (.node l r))}
    {D : Finset α} (hD : D ∈ F.parts) (hst : Straddles l r D) :
    D ∩ leafFinset l ∈ (resL F).parts :=
  (mem_restrict _).2 ⟨hst.1, D, hD, rfl⟩

omit hd in
private theorem mem_resR_of_straddles {F : Finpartition (leafFinset (.node l r))}
    {D : Finset α} (hD : D ∈ F.parts) (hst : Straddles l r D) :
    D ∩ leafFinset r ∈ (resR F).parts :=
  (mem_restrict _).2 ⟨hst.2, D, hD, rfl⟩

omit hd in
private theorem inter_union_inter {F : Finpartition (leafFinset (.node l r))} {D : Finset α}
    (hD : D ∈ F.parts) : D ∩ leafFinset l ∪ D ∩ leafFinset r = D := by
  rw [← Finset.inter_union_distrib_left]
  exact inter_eq_self_of_subset (F.subset hD)

/-- A partition of the leaves of the node with a unique straddling block `D` is obtained from
its restrictions by merging the traces of `D`. -/
private theorem merge_res {F : Finpartition (leafFinset (.node l r))} {D : Finset α}
    (hD : D ∈ F.parts) (hst : Straddles l r D)
    (hu : ∀ B ∈ F.parts, Straddles l r B → B = D) :
    merge hd (resL F) (mem_resL_of_straddles hD hst) (resR F)
      (mem_resR_of_straddles hD hst) = F :=
  eq_of_parts_subset fun X hX => by
    rcases Finset.mem_insert.1 hX with rfl | hX
    · rwa [inter_union_inter hD]
    rcases Finset.mem_union.1 hX with hX | hX <;> obtain ⟨hXD, hX⟩ := Finset.mem_erase.1 hX <;>
      obtain ⟨hne, B, hB, rfl⟩ := (mem_restrict _).1 hX
    · exact (inter_mem_parts hB fun h => hXD (by rw [hu B hB h])).1 hne
    · exact (inter_mem_parts hB fun h => hXD (by rw [hu B hB h])).2 hne

end RoundTrip

/-! ### Extensions of combined, merged and restricted partitions -/

section Transfer

variable [DecidableEq α] {l r : PlaneTree α} (hd : Disjoint (leafFinset l) (leafFinset r))
include hd

omit [DecidableEq α] hd in
private theorem disjoint_image_vl_vr {S : Finset (Vert l)} {T : Finset (Vert r)} :
    Disjoint (S.image vl : Finset (Vert (.node l r))) (T.image vr) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hx'
  cases hw

/-- The extension of a combination: the images of the extensions of the two sides. -/
private noncomputable def combExt (FL : Finpartition (leafFinset l))
    (SL : Finset α → Finset (Vert l)) (SR : Finset α → Finset (Vert r)) (X : Finset α) :
    Finset (Vert (.node l r)) :=
  if X ∈ FL.parts then (SL X).image vl else (SR X).image vr

omit hd in
private theorem root_notMem_combExt {FL : Finpartition (leafFinset l)}
    {SL : Finset α → Finset (Vert l)} {SR : Finset α → Finset (Vert r)} (X : Finset α) :
    rootOf (.node l r) ∉ combExt FL SL SR X := by
  intro h
  unfold combExt at h
  split_ifs at h <;> obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h <;> cases hv

omit hd in
private theorem combExt_left {FL : Finpartition (leafFinset l)} {SL : Finset α → Finset (Vert l)}
    {SR : Finset α → Finset (Vert r)} {X : Finset α} (hX : X ∈ FL.parts) :
    combExt FL SL SR X = (SL X).image vl := ite_eq_left hX

private theorem combExt_right {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {SL : Finset α → Finset (Vert l)}
    {SR : Finset α → Finset (Vert r)} {X : Finset α} (hX : X ∈ FR.parts) :
    combExt FL SL SR X = (SR X).image vr :=
  ite_eq_right fun h => Finset.disjoint_left.1 (disjoint_parts hd FL FR) h hX

private theorem isExt_combine {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {SL : Finset α → Finset (Vert l)}
    {SR : Finset α → Finset (Vert r)} (hL : IsExt l FL SL) (hR : IsExt r FR SR) :
    IsExt (.node l r) (combine hd FL FR) (combExt FL SL SR) := by
  refine ⟨fun X hX a ha haX => ?_, fun X hX => ?_, fun X hX Y hY hne => ?_⟩
  · rcases Finset.mem_union.1 hX with hX | hX
    · rw [combExt_left hX, isBranch_vl.leaf_eq (FL.subset hX haX)]
      exact Finset.mem_image_of_mem _ (hL.1 X hX a _ haX)
    · rw [combExt_right hd hX, (isBranch_vr hd).leaf_eq (FR.subset hX haX)]
      exact Finset.mem_image_of_mem _ (hR.1 X hX a _ haX)
  · rcases Finset.mem_union.1 hX with hX | hX
    · rw [combExt_left hX]
      exact isBranch_vl.isConnectedSet_image (hL.2.1 X hX)
    · rw [combExt_right hd hX]
      exact (isBranch_vr hd).isConnectedSet_image (hR.2.1 X hX)
  · rcases Finset.mem_union.1 hX with hX | hX <;> rcases Finset.mem_union.1 hY with hY | hY
    · rw [combExt_left hX, combExt_left hY]
      exact (Finset.disjoint_image vl_injective).2 (hL.2.2 X hX Y hY hne)
    · rw [combExt_left hX, combExt_right hd hY]
      exact disjoint_image_vl_vr
    · rw [combExt_right hd hX, combExt_left hY]
      exact disjoint_image_vl_vr.symm
    · rw [combExt_right hd hX, combExt_right hd hY]
      exact (Finset.disjoint_image vr_injective).2 (hR.2.2 X hX Y hY hne)

private theorem isConvexPartition_combine {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} (hL : IsConvexPartition l FL)
    (hR : IsConvexPartition r FR) : IsConvexPartition (.node l r) (combine hd FL FR) :=
  let ⟨_, hSL⟩ := isConvexPartition_iff.1 hL
  let ⟨_, hSR⟩ := isConvexPartition_iff.1 hR
  isConvexPartition_iff.2 ⟨_, isExt_combine hd hSL hSR⟩

/-- Combining a partition with an open block `D` on the left with a convex partition on the
right gives a partition in which `D` is open. -/
private theorem isOpenBlock_combine_left {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {D : Finset α} (hD : IsOpenBlock l FL D)
    (hR : IsConvexPartition r FR) : IsOpenBlock (.node l r) (combine hd FL FR) D := by
  obtain ⟨hDL, SL, hL, hroot⟩ := hD
  obtain ⟨SR, hR⟩ := isConvexPartition_iff.1 hR
  refine (isExt_combine hd hL hR).isOpenBlock_of_adj (Finset.mem_union_left _ hDL) ?_
    isBranch_vl.adj_root fun X _ => root_notMem_combExt X
  rw [combExt_left hDL]
  exact Finset.mem_image_of_mem _ hroot

/-- Combining a convex partition on the left with a partition with an open block `D` on the
right gives a partition in which `D` is open. -/
private theorem isOpenBlock_combine_right {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {D : Finset α} (hL : IsConvexPartition l FL)
    (hD : IsOpenBlock r FR D) : IsOpenBlock (.node l r) (combine hd FL FR) D := by
  obtain ⟨hDR, SR, hR, hroot⟩ := hD
  obtain ⟨SL, hL⟩ := isConvexPartition_iff.1 hL
  refine (isExt_combine hd hL hR).isOpenBlock_of_adj (Finset.mem_union_right _ hDR) ?_
    (isBranch_vr hd).adj_root fun X _ => root_notMem_combExt X
  rw [combExt_right hd hDR]
  exact Finset.mem_image_of_mem _ hroot

/-- Merging an open block of the left with an open block of the right gives a convex
partition. -/
private theorem isConvexPartition_merge {FL : Finpartition (leafFinset l)}
    {FR : Finpartition (leafFinset r)} {B C : Finset α} (hB : IsOpenBlock l FL B)
    (hC : IsOpenBlock r FR C) : IsConvexPartition (.node l r) (merge hd FL hB.1 FR hC.1) := by
  obtain ⟨hBL, SL, hL, hrl⟩ := hB
  obtain ⟨hCR, SR, hR, hrr⟩ := hC
  have hE := isExt_combine hd hL hR
  have hB' : B ∈ (combine hd FL FR).parts := Finset.mem_union_left _ hBL
  have hC' : C ∈ (combine hd FL FR).parts := Finset.mem_union_right _ hCR
  set E := combExt FL SL SR with hEdef
  -- the vertex set of the merged block
  set SM : Finset (Vert (.node l r)) := insert (rootOf (.node l r)) (E B ∪ E C) with hSM
  have hSMc : IsConnectedSet (.node l r) SM := by
    rw [hSM, Finset.insert_union_distrib]
    refine isConnectedSet_union (isConnectedSet_insert (hE.2.1 B hB') ?_ isBranch_vl.adj_root)
      (isConnectedSet_insert (hE.2.1 C hC') ?_ (isBranch_vr hd).adj_root)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    · rw [hEdef, combExt_left hBL]
      exact Finset.mem_image_of_mem _ hrl
    · rw [hEdef, combExt_right hd hCR]
      exact Finset.mem_image_of_mem _ hrr
  -- the other blocks are blocks of the combination, and their vertex sets avoid `SM`
  have hother : ∀ Y ∈ FL.parts.erase B ∪ FR.parts.erase C,
      Y ≠ B ∪ C ∧ Y ∈ (combine hd FL FR).parts ∧ Disjoint SM (E Y) := by
    intro Y hY
    have hY' := erase_union_erase_subset hd FL FR B C hY
    have hne : B ≠ Y ∧ C ≠ Y := by
      have := Finset.disjoint_left.1 (disjoint_parts hd FL FR)
      constructor <;> rintro rfl <;> simp_all
    exact ⟨fun h => union_notMem_erase hd hBL hCR (h ▸ hY), hY', Finset.disjoint_insert_left.2
      ⟨root_notMem_combExt Y, Finset.disjoint_union_left.2
        ⟨hE.2.2 B hB' Y hY' hne.1, hE.2.2 C hC' Y hY' hne.2⟩⟩⟩
  rw [isConvexPartition_iff]
  refine ⟨fun X => if X = B ∪ C then SM else E X,
    fun X hX a ha haX => ?_, fun X hX => ?_, fun X hX Y hY hne => ?_⟩
  · dsimp only
    rcases Finset.mem_insert.1 hX with rfl | hX'
    · rw [ite_eq_left rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_union.2
        ((Finset.mem_union.1 haX).imp (hE.1 B hB' a ha) (hE.1 C hC' a ha)))
    · rw [ite_eq_right (hother X hX').1]
      exact hE.1 X (hother X hX').2.1 a ha haX
  · dsimp only
    rcases Finset.mem_insert.1 hX with rfl | hX'
    · rwa [ite_eq_left rfl]
    · rw [ite_eq_right (hother X hX').1]
      exact hE.2.1 X (hother X hX').2.1
  · dsimp only
    rcases Finset.mem_insert.1 hX with rfl | hX' <;> rcases Finset.mem_insert.1 hY with rfl | hY'
    · exact absurd rfl hne
    · rw [ite_eq_left rfl, ite_eq_right (hother Y hY').1]
      exact (hother Y hY').2.2
    · rw [ite_eq_right (hother X hX').1, ite_eq_left rfl]
      exact (hother X hX').2.2.symm
    · rw [ite_eq_right (hother X hX').1, ite_eq_right (hother Y hY').1]
      exact hE.2.2 X (hother X hX').2.1 Y (hother Y hY').2.1 hne

/-- When the leaf sets of the two subtrees are disjoint, a straddling block of a partition of the
node contains, in every extension, the root of the node and the roots of both subtrees. -/
private theorem straddles_mem {F : Finpartition (leafFinset (.node l r))}
    {S : Finset α → Finset (Vert (.node l r))} (hS : IsExt (.node l r) F S) {B : Finset α}
    (hB : B ∈ F.parts) (hst : Straddles l r B) :
    rootOf (.node l r) ∈ S B ∧ vl (rootOf l) ∈ S B ∧ vr (rootOf r) ∈ S B := by
  obtain ⟨⟨a, ha⟩, c, hc⟩ := hst
  rw [Finset.mem_inter] at ha hc
  have h := hS.2.1 B hB _ (isBranch_vl.leaf_mem hS hB ha.2 ha.1) _
    ((isBranch_vr hd).leaf_mem hS hB hc.2 hc.1)
  have hl := isBranch_vl.root_mem h fun _ hv => by cases hv
  exact ⟨hl.2, hl.1, ((isBranch_vr hd).root_mem h.symm fun _ hv => by cases hv).1⟩

/-- When the leaf sets of the two subtrees are disjoint, a convex partition of the node has at
most one straddling block. -/
private theorem straddles_unique {F : Finpartition (leafFinset (.node l r))}
    (hF : IsConvexPartition (.node l r) F) {B B' : Finset α} (hB : B ∈ F.parts)
    (hB' : B' ∈ F.parts) (hst : Straddles l r B) (hst' : Straddles l r B') : B = B' := by
  obtain ⟨S, hS⟩ := isConvexPartition_iff.1 hF
  by_contra hne
  exact Finset.disjoint_left.1 (hS.2.2 B hB B' hB' hne) (straddles_mem hd hS hB hst).1
    (straddles_mem hd hS hB' hst').1

/-- When the leaf sets of the two subtrees are disjoint, a straddling block of a convex partition
of the node is open, and so are its traces in the two restrictions. -/
private theorem isOpenBlock_of_straddles {F : Finpartition (leafFinset (.node l r))}
    {D : Finset α} (hF : IsConvexPartition (.node l r) F) (hD : D ∈ F.parts)
    (hst : Straddles l r D) : IsOpenBlock (.node l r) F D ∧
      IsOpenBlock l (resL F) (D ∩ leafFinset l) ∧ IsOpenBlock r (resR F) (D ∩ leafFinset r) := by
  obtain ⟨S, hS⟩ := isConvexPartition_iff.1 hF
  obtain ⟨h, hl, hr⟩ := straddles_mem hd hS hD hst
  exact ⟨⟨hD, S, hS, h⟩, isBranch_vl.isOpenBlock_restrict hS hD hst.1 hl,
    (isBranch_vr hd).isOpenBlock_restrict hS hD hst.2 hr⟩

omit hd in
private theorem IsOpenBlock.isConvexPartition {t : PlaneTree α} {F : Finpartition (leafFinset t)}
    {D : Finset α} (hD : IsOpenBlock t F D) : IsConvexPartition t F :=
  isConvexPartition_iff.2 ⟨_, hD.2.choose_spec.1⟩

/-- When the leaf sets of the two subtrees are disjoint, a partition of the node with an open
block that does not straddle is the combination of its restrictions. -/
private theorem combine_res_of_isOpenBlock {F : Finpartition (leafFinset (.node l r))}
    {D : Finset α} (hD : IsOpenBlock (.node l r) F D) (hDst : ¬Straddles l r D) :
    combine hd (resL F) (resR F) = F := by
  obtain ⟨hDF, S, hS, hroot⟩ := hD
  refine combine_res hd fun B hB hst => ?_
  exact Finset.disjoint_left.1 (hS.2.2 B hB D hDF fun h => hDst (h ▸ hst))
    (straddles_mem hd hS hB hst).1 hroot

end Transfer

/-! ### Generating polynomials -/

section Count

open Polynomial

variable [DecidableEq α]

open Classical in
/-- The convex partitions of the leaves. -/
private noncomputable def convSet (t : PlaneTree α) : Finset (Finpartition (leafFinset t)) :=
  Finset.univ.filter (IsConvexPartition t)

open Classical in
/-- The partitions of the leaves with a marked open block. -/
private noncomputable def openSet (t : PlaneTree α) :
    Finset (Σ _ : Finpartition (leafFinset t), Finset α) :=
  (Finset.univ.sigma fun F => F.parts).filter fun q => IsOpenBlock t q.1 q.2

private theorem mem_convSet {t : PlaneTree α} {F : Finpartition (leafFinset t)} :
    F ∈ convSet t ↔ IsConvexPartition t F := by
  simp [convSet]

private theorem mem_openSet {t : PlaneTree α} {q : Σ _ : Finpartition (leafFinset t), Finset α} :
    q ∈ openSet t ↔ IsOpenBlock t q.1 q.2 := by
  simpa [openSet] using fun h : IsOpenBlock t q.1 q.2 => h.1

/-- The generating polynomial of the convex partitions of the leaves, by number of blocks. -/
private noncomputable def convPoly (t : PlaneTree α) : ℕ[X] :=
  ∑ F ∈ convSet t, X ^ F.parts.card

/-- The generating polynomial of the convex partitions of the leaves with a marked open block,
by number of blocks other than the marked one. -/
private noncomputable def openPoly (t : PlaneTree α) : ℕ[X] :=
  ∑ q ∈ openSet t, X ^ (q.1.parts.card - 1)

private theorem coeff_convPoly (t : PlaneTree α) (k : ℕ) :
    (convPoly t).coeff k = convexColoringCount t k := by
  classical
  rw [convPoly, convexColoringCount, finsetSum_coeff, Fintype.card_subtype, Finset.card_filter,
    convSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hF : IsConvexPartition t F
  · simp only [hF, ↓reduceIte, coeff_X_pow, and_true, eq_comm]
  · simp only [hF, ↓reduceIte, and_false]

/-! #### The leaf -/

private theorem parts_leaf (a : α) (F : Finpartition (leafFinset (.leaf a))) :
    F.parts = {{a}} := by
  have hsub : ∀ B ∈ F.parts, B = {a} := fun B hB =>
    (Finset.subset_singleton_iff.1 (F.subset hB)).resolve_left (F.ne_empty hB)
  obtain ⟨B, hB⟩ := F.parts_nonempty (Finset.singleton_ne_empty a)
  ext B'
  rw [Finset.mem_singleton]
  exact ⟨hsub B', fun h => h ▸ hsub B hB ▸ hB⟩

private theorem isExt_leaf (a : α) (F : Finpartition (leafFinset (.leaf a))) :
    IsExt (.leaf a) F (fun _ => {()}) :=
  ⟨fun _ _ _ _ _ => Finset.mem_singleton_self _, fun _ _ => isConnectedSet_singleton _,
    fun B hB B' hB' hne => by
      rw [parts_leaf, Finset.mem_singleton] at hB hB'
      exact absurd (hB.trans hB'.symm) hne⟩

private theorem polys_leaf (a : α) : convPoly (.leaf a) = X ∧ openPoly (.leaf a) = 1 := by
  obtain ⟨F₀, hF⟩ : ∃ F₀ : Finpartition (leafFinset (.leaf a)), ∀ F, F = F₀ :=
    ⟨.indiscrete (Finset.singleton_ne_empty a), fun F =>
      Finpartition.ext ((parts_leaf a F).trans (parts_leaf a _).symm)⟩
  have hO : IsOpenBlock (.leaf a) F₀ {a} :=
    ⟨by rw [parts_leaf]; exact Finset.mem_singleton_self _, _, isExt_leaf a F₀,
      Finset.mem_singleton_self _⟩
  have hc : convSet (.leaf a) = {F₀} := by
    ext F
    rw [Finset.mem_singleton, mem_convSet, hF F]
    exact iff_of_true hO.isConvexPartition rfl
  have ho : openSet (.leaf a) = {⟨F₀, {a}⟩} := by
    ext ⟨F, D⟩
    rw [Finset.mem_singleton, mem_openSet, hF F]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hD := h.1
      rw [parts_leaf, Finset.mem_singleton] at hD
      exact Sigma.ext rfl (heq_of_eq hD)
    · cases h
      exact hO
  rw [convPoly, openPoly, hc, ho]
  simp [parts_leaf]

end Count

/-! #### The recursion at a node -/

section Recursion

open Polynomial

variable [DecidableEq α] {l r : PlaneTree α} (hd : Disjoint (leafFinset l) (leafFinset r))
include hd

open Classical in
/-- When the leaf sets of the two subtrees are disjoint, the partitions of the node with a marked
open block that straddles are the merges of a marked open block of each subtree. -/
private theorem sum_openSet_straddles :
    ∑ q ∈ (openSet (.node l r)).filter (fun q => Straddles l r q.2),
      (X : ℕ[X]) ^ (q.1.parts.card - 1) = openPoly l * openPoly r := by
  rw [openPoly, openPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij'
    (fun p hp => ⟨merge hd p.1.1 (mem_openSet.1 (Finset.mem_product.1 hp).1).1
      p.2.1 (mem_openSet.1 (Finset.mem_product.1 hp).2).1, p.1.2 ∪ p.2.2⟩)
    (fun q _ => (⟨resL q.1, q.2 ∩ leafFinset l⟩, ⟨resR q.1, q.2 ∩ leafFinset r⟩)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, mem_openSet] at hp
    have hst := straddles_union hd hp.1.1 hp.2.1
    exact Finset.mem_filter.2 ⟨mem_openSet.2 (isOpenBlock_of_straddles hd
      (isConvexPartition_merge hd hp.1 hp.2) (Finset.mem_insert_self _ _) hst).1, hst⟩
  · intro q hq
    obtain ⟨hq, hst⟩ := Finset.mem_filter.1 hq
    have hO := mem_openSet.1 hq
    have h := (isOpenBlock_of_straddles hd hO.isConvexPartition hO.1 hst).2
    exact Finset.mem_product.2 ⟨mem_openSet.2 h.1, mem_openSet.2 h.2⟩
  · rintro ⟨⟨FL, B⟩, FR, C⟩ hp
    simp only [Finset.mem_product, mem_openSet] at hp
    have hB := FL.subset hp.1.1
    have hC := FR.subset hp.2.1
    exact Prod.ext
      (Sigma.ext (resL_merge hd _ hp.1.1 _ hp.2.1) (heq_of_eq (union_inter_left hd hB hC)))
      (Sigma.ext (resR_merge hd _ hp.1.1 _ hp.2.1) (heq_of_eq (union_inter_right hd hB hC)))
  · rintro ⟨F, D⟩ hq
    obtain ⟨hq, hst⟩ := Finset.mem_filter.1 hq
    have hO := mem_openSet.1 hq
    exact Sigma.ext (merge_res hd hO.1 hst fun B hB hstB =>
      straddles_unique hd hO.isConvexPartition hB hO.1 hstB hst)
      (heq_of_eq (inter_union_inter hO.1))
  · intro p hp
    simp only [Finset.mem_product, mem_openSet] at hp
    have hc := card_merge hd _ hp.1.1 _ hp.2.1
    have h₁ := Finset.card_pos.2 ⟨_, hp.1.1⟩
    have h₂ := Finset.card_pos.2 ⟨_, hp.2.1⟩
    rw [← pow_add]
    congr 1
    dsimp only
    omega

omit hd in
open Classical in
private theorem convPoly_node (hd : Disjoint (leafFinset l) (leafFinset r)) :
    convPoly (.node l r) = convPoly l * convPoly r + X * openPoly l * openPoly r := by
  rw [convPoly, ← Finset.sum_filter_add_sum_filter_not _
    (fun F => ∃ B ∈ F.parts, Straddles l r B), add_comm]
  congr 1
  · -- no straddling block: the combinations
    rw [convPoly, convPoly, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij' (fun F _ => (resL F, resR F)) (fun p _ => combine hd p.1 p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro F hF
      have hF := mem_convSet.1 (Finset.mem_filter.1 hF).1
      exact Finset.mem_product.2 ⟨mem_convSet.2 (isBranch_vl.isConvexPartition_restrict hF),
        mem_convSet.2 ((isBranch_vr hd).isConvexPartition_restrict hF)⟩
    · intro p hp
      simp only [Finset.mem_product, mem_convSet] at hp
      simpa [mem_convSet] using
        And.intro (isConvexPartition_combine hd hp.1 hp.2) (not_straddles_combine hd p.1 p.2)
    · intro F hF
      exact combine_res hd (by simpa using (Finset.mem_filter.1 hF).2)
    · intro p _
      exact Prod.ext (resL_combine hd _ _) (resR_combine hd _ _)
    · intro F hF
      rw [← pow_add, ← card_combine hd, combine_res hd (by simpa using (Finset.mem_filter.1 hF).2)]
  · -- one straddling block: mark it
    rw [mul_assoc, ← sum_openSet_straddles hd, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq, hst⟩ := Finset.mem_filter.1 hq
      have hO := mem_openSet.1 hq
      exact Finset.mem_filter.2 ⟨mem_convSet.2 hO.isConvexPartition, q.2, hO.1, hst⟩
    · rintro ⟨F, D⟩ hq ⟨_, D'⟩ hq' (rfl : F = _)
      obtain ⟨hq, hst⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq', hst'⟩ := Finset.mem_filter.1 hq'
      have hO := mem_openSet.1 hq
      exact Sigma.ext rfl (heq_of_eq
        (straddles_unique hd hO.isConvexPartition hO.1 (mem_openSet.1 hq').1 hst hst'))
    · intro F hF
      obtain ⟨hF, D, hD, hst⟩ := Finset.mem_filter.1 hF
      exact ⟨⟨F, D⟩, Finset.mem_filter.2 ⟨mem_openSet.2
        (isOpenBlock_of_straddles hd (mem_convSet.1 hF) hD hst).1, hst⟩, rfl⟩
    · intro q hq
      have hO := mem_openSet.1 (Finset.mem_filter.1 hq).1
      rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.2 ⟨_, hO.1⟩)]

omit hd in
open Classical in
private theorem openPoly_node (hd : Disjoint (leafFinset l) (leafFinset r)) :
    openPoly (.node l r) =
      openPoly l * openPoly r + openPoly l * convPoly r + convPoly l * openPoly r := by
  rw [← sum_openSet_straddles hd, openPoly, ← Finset.sum_filter_add_sum_filter_not _
    (fun q => Straddles l r q.2), ← Finset.sum_filter_add_sum_filter_not
    ((openSet _).filter fun q => ¬Straddles l r q.2) (fun q => q.2 ⊆ leafFinset l), add_assoc]
  congr 2
  · -- the marked block lies on the left: combinations with a marked left block
    rw [openPoly, convPoly, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij' (fun p _ => ⟨combine hd p.1.1 p.2, p.1.2⟩)
      (fun q _ => (⟨resL q.1, q.2⟩, resR q.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, mem_openSet, mem_convSet] at hp
      have hD := isOpenBlock_combine_left hd hp.1 hp.2
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_openSet.2 hD,
        not_straddles_combine hd _ _ _ hD.1⟩, p.1.1.subset hp.1.1⟩
    · intro q hq
      simp only [Finset.mem_filter, mem_openSet] at hq
      exact Finset.mem_product.2
        ⟨mem_openSet.2 (isBranch_vl.isOpenBlock_restrict_of_subset hq.1.1 hq.2),
          mem_convSet.2 ((isBranch_vr hd).isConvexPartition_restrict hq.1.1.isConvexPartition)⟩
    · intro p _
      exact Prod.ext (Sigma.ext (resL_combine hd _ _) HEq.rfl) (resR_combine hd _ _)
    · intro q hq
      simp only [Finset.mem_filter, mem_openSet] at hq
      exact Sigma.ext (combine_res_of_isOpenBlock hd hq.1.1 hq.1.2) HEq.rfl
    · intro p hp
      simp only [Finset.mem_product, mem_openSet] at hp
      rw [card_combine, Nat.sub_add_comm (Finset.card_pos.2 ⟨_, hp.1.1⟩), pow_add]
  · -- the marked block lies on the right: combinations with a marked right block
    rw [convPoly, openPoly, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij' (fun p _ => ⟨combine hd p.1 p.2.1, p.2.2⟩)
      (fun q _ => (resL q.1, ⟨resR q.1, q.2⟩)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, mem_openSet, mem_convSet] at hp
      have hD := isOpenBlock_combine_right hd hp.1 hp.2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_openSet.2 hD,
        not_straddles_combine hd _ _ _ hD.1⟩, fun h => ?_⟩
      obtain ⟨c, hc⟩ := p.2.1.nonempty_of_mem_parts hp.2.1
      exact Finset.disjoint_left.1 hd (h hc) (p.2.1.subset hp.2.1 hc)
    · intro q hq
      simp only [Finset.mem_filter, mem_openSet] at hq
      have hDR := ((subset_or_subset (q.1.subset hq.1.1.1) hq.1.2).resolve_left
        fun h => hq.2 h.2).2
      exact Finset.mem_product.2
        ⟨mem_convSet.2 (isBranch_vl.isConvexPartition_restrict hq.1.1.isConvexPartition),
          mem_openSet.2 ((isBranch_vr hd).isOpenBlock_restrict_of_subset hq.1.1 hDR)⟩
    · intro p _
      exact Prod.ext (resL_combine hd _ _) (Sigma.ext (resR_combine hd _ _) HEq.rfl)
    · intro q hq
      simp only [Finset.mem_filter, mem_openSet] at hq
      exact Sigma.ext (combine_res_of_isOpenBlock hd hq.1.1 hq.1.2) HEq.rfl
    · intro p hp
      simp only [Finset.mem_product, mem_openSet] at hp
      rw [card_combine, Nat.add_sub_assoc (Finset.card_pos.2 ⟨_, hp.2.1⟩), pow_add]

end Recursion

/-! ### The count -/

section Main

open Polynomial

variable [DecidableEq α]

omit [DecidableEq α] in
private theorem mem_leafFinset_iff [DecidableEq α] {a : α} :
    ∀ {t : PlaneTree α}, a ∈ leafFinset t ↔ a ∈ t.leaves
  | .leaf b => by simp [leafFinset, PlaneTree.leaves]
  | .node l r => by
    rw [leafFinset, Finset.mem_union, mem_leafFinset_iff, mem_leafFinset_iff]
    simp [PlaneTree.leaves]

private theorem polys_eq : ∀ t : PlaneTree α, t.leaves.Nodup →
    convPoly t = (AB (leafFinset t).card).1 ∧ openPoly t = (AB (leafFinset t).card).2
  | .leaf a, _ => by
    rw [(polys_leaf a).1, (polys_leaf a).2]
    simp [leafFinset, AB]
  | .node l r, h => by
    have h' : (l.leaves + r.leaves).Nodup := h
    rw [Multiset.nodup_add] at h'
    obtain ⟨hl, hr, hdisj⟩ := h'
    have hd : Disjoint (leafFinset l) (leafFinset r) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact Multiset.disjoint_left.1 hdisj (mem_leafFinset_iff.1 ha) (mem_leafFinset_iff.1 hb)
    obtain ⟨ihl1, ihl2⟩ := polys_eq l hl
    obtain ⟨ihr1, ihr2⟩ := polys_eq r hr
    have hcard : (leafFinset (.node l r)).card = (leafFinset l).card + (leafFinset r).card :=
      Finset.card_union_of_disjoint hd
    rw [convPoly_node hd, openPoly_node hd, hcard, (AB_add _ _).1, (AB_add _ _).2, ihl1, ihl2,
      ihr1, ihr2]
    exact ⟨rfl, rfl⟩

end Main

section Final

variable [DecidableEq α]

/-- **Number of convex colorings** (Alexeev and Alekseyev 2016, Theorem 1, quoting Steel
1992, Proposition 1): a rooted binary tree with `n ≥ 1` distinctly labeled leaves has exactly
`C(2n-k-1, k-1)` convex `k`-colorings for every `1 ≤ k ≤ n`, and exactly the Fibonacci number
`F_{2n-1}` (`F_1 = F_2 = 1`) of convex colorings in total.

Source: Alexeev and Alekseyev (2016), Theorem 1. -/
theorem convexColoringCount_eq_choose_and_total_eq_fib (t : PlaneTree α) (n : ℕ)
    (hNodup : t.leaves.Nodup) (hn : (leafFinset t).card = n) (hn1 : 1 ≤ n) :
    (∀ k, 1 ≤ k → k ≤ n → convexColoringCount t k = (2 * n - k - 1).choose (k - 1)) ∧
    convexColoringTotal t = Nat.fib (2 * n - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hP := (polys_eq t hNodup).1
  rw [hn] at hP
  obtain ⟨hA, hA0, -⟩ := coeff_AB N
  have hcount : ∀ k, convexColoringCount t k = ((AB (N + 1)).1).coeff k := fun k => by
    rw [← coeff_convPoly, hP]
  refine ⟨fun k hk1 hkn => ?_, ?_⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hcount, hA]
    congr 1; omega
  · rw [convexColoringTotal, hn, Finset.sum_range_succ', hcount 0, hA0, add_zero,
      show 2 * (N + 1) - 1 = 2 * N + 1 by omega, ← sum_choose_eq_fib N]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcount, hA]

end Final

end WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted
