/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

@[expose] public section

namespace Domains.Biology.ComputationalBiology.RNAJointStructures

/-- **Canonical joint-structure count.** For two distinguished strands of lengths
$m$ and $n$, count the partial matchings of their sites with the following properties.
Interior arcs on either strand do not cross and have endpoint difference at least
$2$. Exterior arcs preserve the order of their endpoints between strands. For an
interior arc, its descendants are the exterior arcs with an endpoint strictly inside
it. The descendant sets of two interior arcs on opposite strands are disjoint or
one contains the other. Every arc belongs to a run of at least $\sigma$ consecutive
parallel arcs of its own kind. Sites need not be paired, and either strand may be
empty. -/
noncomputable def canonicalCount (σ m n : ℕ) : ℕ :=
  -- Read the first strand forward and the second backward. In this order,
  -- the same nesting step describes parallel arcs of each of the three kinds.
  let P := Fin (m + n) × Fin (m + n)
  let kind := fun p : P =>
    if p.2.val < m then (0 : ℕ) else if p.1.val < m then 1 else 2
  Nat.card { A : Finset P //
    let desc := fun p : P =>
      {e : P | e ∈ A ∧ kind e = 1 ∧
        ((kind p = 0 ∧ p.1 < e.1 ∧ e.1 < p.2) ∨
         (kind p = 2 ∧ p.1 < e.2 ∧ e.2 < p.2))}
    (∀ p ∈ A, p.1 < p.2 ∧ (kind p ≠ 1 → p.1.val + 2 ≤ p.2.val)) ∧
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    (∀ p ∈ A, ∀ q ∈ A, kind p = kind q →
      ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)) ∧
    (∀ p ∈ A, ∀ q ∈ A, kind p = 0 → kind q = 2 →
      Disjoint (desc p) (desc q) ∨ desc p ⊆ desc q ∨ desc q ⊆ desc p) ∧
    (∀ p ∈ A, ∃ b ∈ A, ∃ l j : ℕ,
      σ ≤ l ∧ j < l ∧
      b.1.val + j = p.1.val ∧ p.2.val + j = b.2.val ∧
      ∀ i : ℕ, i < l → ∃ e ∈ A, kind e = kind p ∧
        b.1.val + i = e.1.val ∧ e.2.val + i = b.2.val) }

end Domains.Biology.ComputationalBiology.RNAJointStructures
