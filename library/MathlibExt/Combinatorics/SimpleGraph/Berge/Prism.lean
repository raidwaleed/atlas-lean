/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Configurations
public import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeqLemmas

/-! # Prisms in Berge graphs

A prism consists of three disjoint induced paths of positive length, the rungs, whose first ends
form a triangle and whose last ends form another, with no further edge between different rungs. All
three rungs may be turned round at once. Any two of them close up to a hole, so in a Berge graph all
three lengths have the same parity.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Sections 7 and 10)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V} {d : Fin 3 → ℕ} {w : Fin 3 → ℕ → V}

/-- **Prism.** Three pairwise disjoint induced paths of positive length. The only edges between
different paths join two first ends or two last ends. -/
structure Prism (G : SimpleGraph V) (d : Fin 3 → ℕ) (w : Fin 3 → ℕ → V) : Prop where
  /-- Every rung has at least one edge. -/
  pos : ∀ i, 0 < d i
  /-- Each rung is induced. -/
  seq : ∀ i, InducedSeq G (w i) (d i)
  /-- Distinct rungs are disjoint and joined exactly at corresponding ends. -/
  apart : ∀ i j, i ≠ j → ∀ s ≤ d i, ∀ t ≤ d j, w i s ≠ w j t ∧
    (G.Adj (w i s) (w j t) ↔ s = 0 ∧ t = 0 ∨ s = d i ∧ t = d j)

/- Three distinct rung indices exhaust `Fin 3`. -/
theorem Prism.index_cases : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ r, r = i ∨ r = j ∨ r = k := by decide

/- Given two distinct rung indices, there is a third one. -/
theorem Prism.other_index : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide

/-- A long prism is a prism with a rung of at least two edges. -/
theorem hasLongPrism_iff : HasLongPrism G ↔ ∃ d w, Prism G d w ∧ ∃ i, 2 ≤ d i :=
  ⟨fun ⟨d, w, pos, long, seq, apart⟩ => ⟨d, w, ⟨pos, seq, apart⟩, long⟩,
    fun ⟨d, w, h, long⟩ => ⟨d, w, h.pos, long, h.seq, h.apart⟩⟩

/-- Some prism has even first rung length `d 0`. In a Berge graph this forces all three lengths to
be even (`Prism.even_iff`). -/
def HasEvenPrism {V : Type*} (G : SimpleGraph V) : Prop := ∃ d w, Prism G d w ∧ Even (d 0)

/- All three rungs of a prism may be turned round. -/
theorem Prism.flip (h : Prism G d w) : Prism G d fun i s => w i (d i - s) where
  pos := h.pos
  seq i := (h.seq i).reverse
  apart i j ij s hs t ht := by
    refine ⟨(h.apart i j ij _ (by omega) _ (by omega)).1, ?_⟩
    rw [(h.apart i j ij _ (by omega) _ (by omega)).2]
    omega

/-- Two rungs of a prism close up to a hole. -/
private theorem Prism.hole (h : Prism G d w) {i j : Fin 3} (ij : i ≠ j) :
    ∃ c : ℕ → V, InducedHole G c (d i + 1 + (d j + 1)) := by
  have pi := h.pos i
  have pj := h.pos j
  have hp := (h.seq i).snoc (z := w j (d j)) (fun s hs => (h.apart i j ij s hs _ le_rfl).1)
    fun s hs => by rw [(h.apart i j ij s hs _ le_rfl).2]; omega
  have hq := (h.seq j).cons (z := w i 0)
    (fun t ht => (h.apart j i ij.symm t ht 0 (Nat.zero_le _)).1)
    fun t ht => by rw [(h.apart j i ij.symm t ht 0 (Nat.zero_le _)).2]; omega
  obtain ⟨c, hc, -, -⟩ := hp.close_seq hq (by omega) (by omega) (by simp [joinSeq_left])
    (by rw [joinSeq_right (by omega), joinSeq_right (by omega)]; simp) fun s t s0 sL t0 tL => by
      rw [joinSeq_left (by omega), joinSeq_right (by omega)]
      have := h.apart i j ij s (by omega) (t - (0 + 1)) (by omega)
      exact ⟨this.1, fun e => by have := this.2.mp e; omega⟩
  exact ⟨c, hc⟩

/-- **Parity of a prism** (7.2 in the reference). In a Berge graph the lengths of the three rungs of
a prism have the same parity.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(7.2)][chudnovsky2006strong]. -/
theorem Prism.even_iff (h : Prism G d w) (hG : IsBerge G) (i j : Fin 3) :
    Even (d i) ↔ Even (d j) := by
  rcases eq_or_ne i j with rfl | ij
  · rfl
  obtain ⟨c, hc⟩ := h.hole ij
  have := hG.even_hole hc
  rw [Nat.even_iff] at this
  rw [Nat.even_iff, Nat.even_iff]
  omega

end SimpleGraph.Berge
