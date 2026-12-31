/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Finset.Max
import MathlibExt.LinearAlgebra.Matrix.GhouilaHouri

/-!
# Total unimodularity of consecutive-ones matrices

Sign any selection of rows alternately in the given order. The ones in each column still
form a block among the selected rows, so the signed column sum is $-1$, $0$ or $1$.
This gives the row signing in the Ghouila–Houri criterion.
-/

@[expose] public section

namespace ConsecutiveOnes

-- Start the alternating signs at +1. An interval containing a lower bound of S therefore
-- has nonnegative sum. This stronger bound lets us prepend a new minimum to S.
private lemma exists_interval_signing {α : Type*} [LinearOrder α] (S : Finset α) :
    ∃ s : α → ℤ, (∀ i, s i = -1 ∨ s i = 1) ∧
      ∀ f : α → ℤ, (∀ i, f i = 0 ∨ f i = 1) → Set.OrdConnected {i | f i = 1} →
        let z := ∑ i ∈ S, s i * f i
        (-1 ≤ z ∧ z ≤ 1) ∧ (∀ x, f x = 1 → (∀ i ∈ S, x ≤ i) → 0 ≤ z) := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inr rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨s, hs, hsum⟩ := ih
    let t (i : α) := if i = a then (1 : ℤ) else -s i
    refine ⟨t, ?_, ?_⟩
    · intro i
      have := hs i
      unfold t
      split <;> omega
    intro f hf hconn
    obtain ⟨hb, hleft⟩ := hsum f hf hconn
    have hstep : (∑ i ∈ insert a S, t i * f i) = f a - ∑ i ∈ S, s i * f i := by
      rw [Finset.sum_insert (fun h => lt_irrefl a (ha a h)), show t a = 1 by simp [t],
        one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by simp [t, (ha i hi).ne', neg_mul]
    rw [hstep]
    rcases hf a with hzero | hone
    · refine ⟨by omega, ?_⟩
      intro x hx hmin
      -- A one at x and a zero at a exclude every later one.
      have hsum0 : (∑ i ∈ S, s i * f i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rcases hf i with h | h
        · rw [h, mul_zero]
        have h1 : f a = 1 := hconn.out hx h ⟨hmin a (Finset.mem_insert_self ..), (ha i hi).le⟩
        omega
      omega
    · have := hleft a hone fun i hi => (ha i hi).le
      exact ⟨by omega, fun _ _ _ => by omega⟩

/-- **Consecutive-ones matrices are totally unimodular.** Let $A$ be a finite matrix with
entries in $\{0,1\}$. Suppose there is one ordering of the rows in which each column has its
ones in a single, possibly empty interval. Equivalently, the transpose has the consecutive
ones property. Every square submatrix of $A$ then has determinant $-1$, $0$ or $1$. Either
index type may be empty.

Source: C. Berge, *Graphs and Hypergraphs*, North-Holland, 1973, as cited in F. Bouchez,
A. Darte and F. Rastello, *On the complexity of spill everywhere under SSA form*, Proceedings
of the 2007 ACM SIGPLAN/SIGBED Conference on Languages, Compilers, and Tools for Embedded
Systems (LCTES 2007), ACM, 2007, pp. 103–112, doi:10.1145/1254766.1254782, §3, proof of
Theorem 2 (not read; unverified). -/
theorem consecutive_implies_tu {m n : Type*} [Fintype m] [Finite n] (A : Matrix m n ℤ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (horder : ∃ e : Fin (Fintype.card m) ≃ m, ∀ j, Set.OrdConnected {i | A (e i) j = 1}) :
    A.IsTotallyUnimodular := by
  let := Fintype.ofFinite n
  obtain ⟨e, he⟩ := horder
  apply (Matrix.reindex_isTotallyUnimodular A e.symm (Fintype.equivFin n)).mp
  apply (Matrix.isTotallyUnimodular_iff_equicoloring _ _ _).1.mpr
  intro S
  obtain ⟨s, hs, hsum⟩ := exists_interval_signing S
  refine ⟨fun i => s i, fun i => hs i, ?_⟩
  intro j
  let c := (Fintype.equivFin n).symm j
  have hb := (hsum (fun i => A (e i) c) (fun i => hA (e i) c) (he c)).1
  rw [← Finset.sum_coe_sort S] at hb
  change (∑ i : S, s i * A (e i) c) ∈ ({-1, 0, 1} : Set ℤ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end ConsecutiveOnes
