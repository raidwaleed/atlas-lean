/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SnortKnightGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The 4 × n chessboard has no closed knight's tour

Can a knight visit every square of a chessboard once and come back to the square it started from?
On a board with $4$ rows and $n$ columns it cannot, for every $n$; for $n = 0$ the board has no
square. A tour that does not come back can exist: the board with $4$ rows and $3$ columns has one.

**Setting.** The squares are the pairs $(r, c)$ with $r < 4$ and $c < n$, the row first; two squares
are adjacent when their difference is a knight's move $(\pm 1, \pm 2)$ or $(\pm 2, \pm 1)$, in the
knight's graph `MetaMathlibExt.knightGraph`. A closed tour is a Hamiltonian cycle of this graph in
the sense of Mathlib's `SimpleGraph.Walk.IsHamiltonianCycle`: a closed walk that visits every square
exactly once before it comes back.

* `not_isHamiltonianCycle`: for every $n$, the knight's graph of the $4 \times n$ board has no
  Hamiltonian cycle.

## References

* A. J. Schwenk, *Which rectangular chessboards have a knight's tour?*, Mathematics Magazine 64
  (1991), where the argument is credited to L. Pósa.
-/

@[expose] public section

namespace Cslib.Planning.ClosedKnightTour

open Finset SimpleGraph MetaMathlibExt

-- A knight's move changes the row by one and the column by two, or the row by two and the column
-- by one.
private theorem moves_of_adj {m n : ℕ} {p q : Fin m × Fin n} (h : (knightGraph m n).Adj p q) :
    ((q.1 : ℤ) - p.1 = 1 ∨ (q.1 : ℤ) - p.1 = -1) ∧
        ((q.2 : ℤ) - p.2 = 2 ∨ (q.2 : ℤ) - p.2 = -2) ∨
      ((q.1 : ℤ) - p.1 = 2 ∨ (q.1 : ℤ) - p.1 = -2) ∧
        ((q.2 : ℤ) - p.2 = 1 ∨ (q.2 : ℤ) - p.2 = -1) := by
  rw [knightGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h⟩ := h
  simp only [abs_eq (show (0 : ℤ) ≤ 1 by decide), abs_eq (show (0 : ℤ) ≤ 2 by decide)] at h
  omega

-- A square of the outer rows, `0` and `3`.
private def Outer {n : ℕ} (p : Fin 4 × Fin n) : Prop := p.1.val = 0 ∨ p.1.val = 3

-- A knight move from an outer row lands in an inner row.
private theorem not_outer_of_adj {n : ℕ} {p q : Fin 4 × Fin n} (h : (knightGraph 4 n).Adj p q)
    (hp : Outer p) : ¬ Outer q := by
  have h := moves_of_adj h
  have := p.1.isLt
  have := q.1.isLt
  unfold Outer at *
  omega

-- A knight move changes the color of the square.
private theorem color_adj {n : ℕ} {p q : Fin 4 × Fin n} (h : (knightGraph 4 n).Adj p q) :
    (q.1.val + q.2.val) % 2 = (p.1.val + p.2.val + 1) % 2 := by
  have h := moves_of_adj h
  omega

-- A sequence that switches parity at each step has its parity fixed by the first term.
private theorem parity_along {l : ℕ} (f : ℕ → ℕ)
    (step : ∀ i, i + 1 < l → f (i + 1) % 2 = (f i + 1) % 2) :
    ∀ i < l, f i % 2 = (f 0 + i) % 2 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have := step i hi
    have := ih (by omega)
    omega

-- On a cycle of `4m` positions, `2m` marked positions with no two cyclically consecutive are
-- all even or all odd.
private theorem parity_of_marks {m : ℕ} (O : ℕ → Prop) [DecidablePred O]
    (hno : ∀ x, x + 1 < 4 * m → ¬ (O x ∧ O (x + 1))) (hwrap : ¬ (O (4 * m - 1) ∧ O 0))
    (hcount : #((range (4 * m)).filter O) = 2 * m) :
    ∃ r, ∀ x < 4 * m, O x → x % 2 = r := by
  let t (i : ℕ) := if O i then 1 else 0
  refine ⟨(t 0 + 1) % 2, fun x hx h => ?_⟩
  let k := 4 * m - 1
  have bound (i j : ℕ) (hn : ¬ (O i ∧ O j)) : t i + t j ≤ 1 := by
    by_cases hi : O i <;> by_cases hj : O j <;> simp [t, hi, hj] at hn ⊢
  have hle : ∀ i ∈ range k, t i + t (i + 1) ≤ 1 :=
    fun i hi => bound _ _ (hno i (Nat.lt_sub_iff_add_lt.mp (mem_range.mp hi)))
  -- The adjacent pairs count each mark twice, except for the two endpoints.
  -- The wraparound pair contains at most one mark, so every other pair must be full.
  have hone : ∀ i ∈ range k, t i + t (i + 1) = 1 := by
    apply (sum_eq_sum_iff_of_le hle).mp
    rw [sum_const]
    refine Nat.le_antisymm (sum_le_card_nsmul _ _ _ hle) ?_
    rw [sum_add_distrib, card_range, smul_eq_mul, mul_one]
    have hsum : ∑ i ∈ range (k + 1), t i = 2 * m := by
      rw [show k + 1 = 4 * m by omega]
      exact (sum_boole (R := ℕ) O _).trans hcount
    have hshift := hsum
    rw [sum_range_succ'] at hshift
    rw [sum_range_add, sum_range_one, add_zero] at hsum
    have := bound k 0 hwrap
    omega
  have step (i : ℕ) (hi : i + 1 < 4 * m) : t (i + 1) % 2 = (t i + 1) % 2 := by
    have := hone i (mem_range.mpr (by omega))
    omega
  have := parity_along t step x hx
  have : t x = 1 := ite_eq_left h
  omega

/-- **For every $n$, the knight's graph of the board with $4$ rows and $n$ columns has no
Hamiltonian cycle: no closed knight's tour exists on such a board.** For every natural number $n$
and every square $u$ of the board with $4$ rows and $n$ columns, no closed walk from $u$ along
knight's moves visits every square exactly once before it comes back to $u$; for $n = 0$ the board
has no square.

Source: in substance, A. J. Schwenk, *Which rectangular chessboards have a knight's tour?*,
Mathematics Magazine 64 (1991), where the argument is credited to L. Pósa. Derived here: this
statement. -/
theorem not_isHamiltonianCycle {n : ℕ} {u : Fin 4 × Fin n} (p : (knightGraph 4 n).Walk u u) :
    ¬ p.IsHamiltonianCycle := by
  intro hp
  classical
  have hn : 0 < n := u.2.pos
  have hL : p.length = 4 * n := by
    rw [hp.length_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- the squares of the cycle after its start, in order
  set g : ℕ → Fin 4 × Fin n := fun x => p.getVert (x + 1) with hg
  have ht : p.tail.support.length = 4 * n := by
    rw [Walk.length_support, Walk.length_tail_add_one hp.not_nil, hL]
  set e := hp.isHamiltonian_tail.getVertEquiv with he_def
  have he : ∀ x : Fin p.tail.support.length, e x = g x := fun x => by
    simp [e, g, Walk.getVert_tail]
  have hsurj : ∀ v, ∃ x < 4 * n, g x = v := fun v =>
    ⟨e.symm v, by have := (e.symm v).2; omega, by rw [← he, e.apply_symm_apply]⟩
  have hadj : ∀ x, x + 1 < 4 * n → (knightGraph 4 n).Adj (g x) (g (x + 1)) := fun x hi =>
    p.adj_getVert_succ (by omega)
  have hwrap : (knightGraph 4 n).Adj (g (4 * n - 1)) (g 0) := by
    have h1 : g (4 * n - 1) = u := by
      simp only [g]
      rw [show 4 * n - 1 + 1 = p.length by omega, Walk.getVert_length]
    have h2 := p.adj_getVert_succ (i := 0) (by omega)
    rw [Walk.getVert_zero] at h2
    rw [h1]
    exact h2
  -- the outer squares fill half of the positions
  have hcount : #((range (4 * n)).filter fun x => Outer (g x)) = 2 * n := by
    let rows := univ.filter fun a : Fin 4 => a.val = 0 ∨ a.val = 3
    have hrows : #(rows ×ˢ (univ : Finset (Fin n))) = 2 * n := by
      rw [card_product, card_univ, Fintype.card_fin]
      rfl
    rw [← hrows]
    refine card_bij (fun x _ => g x) ?_ ?_ ?_ <;>
      simp only [rows, mem_product, mem_univ, mem_filter, mem_range, true_and, and_true]
    · exact fun _ hx => hx.2
    · intro x hx j hj hij
      have := e.injective (a₁ := ⟨x, by omega⟩) (a₂ := ⟨j, by omega⟩) (by rw [he, he]; exact hij)
      simpa using this
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := hsurj v
      exact ⟨x, ⟨hx, hv⟩, rfl⟩
  obtain ⟨r, hr⟩ := parity_of_marks (fun x => Outer (g x))
    (fun x hi h => not_outer_of_adj (hadj x hi) h.1 h.2)
    (fun h => not_outer_of_adj hwrap h.1 h.2) hcount
  -- the color along the cycle alternates
  have hcol := parity_along (l := 4 * n) (fun x => (g x).1.val + (g x).2.val)
    (fun x hi => color_adj (hadj x hi))
  obtain ⟨i0, hi0, h0⟩ := hsurj (⟨0, by omega⟩, ⟨0, hn⟩)
  obtain ⟨i1, hi1, h1⟩ := hsurj (⟨3, by omega⟩, ⟨0, hn⟩)
  have e0 := hr i0 hi0 (by simp [h0, Outer])
  have e1 := hr i1 hi1 (by simp [h1, Outer])
  have c0 := hcol i0 hi0
  have c1 := hcol i1 hi1
  rw [h0] at c0
  rw [h1] at c1
  simp only at c0 c1
  omega

end Cslib.Planning.ClosedKnightTour
