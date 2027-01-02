/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.NNIRotations

/-!
# Reversal and compression of a spine

With both ends available, a spine can be swept in one pass. Alternatively one can
compress its leaves into a single branch in either orientation, using the same
bracketing both times. We also bound the cost of rearranging the resulting branches.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal

open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree

namespace Rot

variable {s t : Shape} {k : ℕ}

-- Leave the same suffix of branches above both ends of a path.
theorem under (h : Rot s t k) (l : List Shape) : Rot (spine s l) (spine t l) k := by
  induction l generalizing s t with
  | nil => exact h
  | cons x l ih => exact ih (h.left x)

-- Pass the opposite endpoint along the spine, reversing its branches in one pass.
theorem sweep (l : List Shape) (s t : Shape) :
    Rot (node (spine s l) t) (node s (spine t l.reverse)) l.length := by
  induction l generalizing s with
  | nil => exact refl _
  | cons x l ih =>
    rw [spine_cons, List.reverse_cons, spine_append]
    have h : Rot (node (node s x) (spine t l.reverse))
        (node s (node (spine t l.reverse) x)) 1 :=
      (assoc _ _ _).trans ((swap _ _).right _)
    exact (ih _).trans h

private theorem collapse_aux (s x : Shape) (l : List Shape) :
    Rot (spine s (x :: l)) (node s (spine x l)) l.length ∧
    Rot (spine s (x :: l).reverse) (node s (spine x l)) l.length := by
  induction l generalizing x with
  | nil => exact ⟨refl _, refl _⟩
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (node x y)
    constructor
    · rw [List.length_cons, Nat.add_comm]
      exact ((assoc s x y).under l).trans h1
    · have h : Rot (node (node (spine s l.reverse) y) x)
          (node (spine s l.reverse) (node x y)) 1 :=
        (assoc _ _ _).trans ((swap _ _).right _)
      rw [List.length_cons, Nat.add_comm, List.reverse_cons, List.reverse_cons, spine_append,
        spine_append]
      rw [List.reverse_cons, spine_append] at h2
      exact h.trans h2

-- Compress a nonempty strand in either direction to the same bracketed tree.
theorem collapse (s : Shape) {l : List ℕ} (hl : l ≠ []) :
    Rot (spine s (l.map leaf)) (node s (comb l)) l.length ∧
    Rot (spine s (l.reverse.map leaf)) (node s (comb l)) l.length := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    rw [List.map_reverse, List.map_cons]
    obtain ⟨a, b⟩ := collapse_aux s (leaf x) (xs.map leaf)
    rw [List.length_map] at a b
    exact ⟨a.mono (by simp), b.mono (by simp)⟩

private theorem shift (x : Shape) (l r : List Shape) (s : Shape) :
    Rot (spine s (l ++ x :: r)) (spine s (x :: (l ++ r))) (2 * l.length) := by
  induction l generalizing s with
  | nil => exact refl _
  | cons y l ih =>
    have h : Rot (node (node s y) x) (node (node s x) y) 2 :=
      ((assoc _ _ _).trans ((swap _ _).right _)).trans (assoc _ _ _).symm
    rw [List.cons_append, spine_cons, List.length_cons, Nat.mul_succ]
    exact (ih _).trans (h.under (l ++ r))

-- Reordering the branches of a spine costs at most twice their squared number.
theorem perm {l r : List Shape} (hp : l.Perm r) (s : Shape) :
    Rot (spine s l) (spine s r) (2 * r.length ^ 2) := by
  induction r generalizing s l with
  | nil => rw [List.perm_nil.mp hp]; exact refl _
  | cons x r ih =>
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (hp.mem_iff.mpr List.mem_cons_self)
    have hp' : (u ++ v).Perm r := (List.perm_middle.symm.trans hp).cons_inv
    have hlen := hp'.length_eq
    rw [List.length_append] at hlen
    refine ((shift x u v s).trans (ih hp' (node s x))).mono ?_
    simp only [List.length_cons, pow_two, Nat.succ_mul, Nat.mul_succ]
    omega

-- Successive changes to the entries of a spine, opening each entry into a list of branches.
theorem expand {α : Type} (l : List α) (A : α → Shape) (L : α → List Shape) (c : α → ℕ)
    (h : ∀ i ∈ l, ∀ t, Rot (node t (A i)) (spine t (L i)) (c i)) (s : Shape) :
    Rot (spine s (l.map A)) (spine s (l.flatMap L)) (l.map c).sum := by
  induction l generalizing s with
  | nil => exact refl _
  | cons x l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.flatMap_cons, spine_append, spine_cons]
    exact ((h x List.mem_cons_self s).under _).trans
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _)

end Rot

end MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal
