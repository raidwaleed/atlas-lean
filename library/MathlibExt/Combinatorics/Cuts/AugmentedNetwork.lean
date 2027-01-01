/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Powerset

/-!
# Minimum cuts in an augmented network

A cut is specified by its original vertices `A`. Its full source side consists of `A` and the
fresh source, while the distinct fresh sink is always outside. The three sums count original
arcs, arcs from the fresh source, and arcs to the fresh sink, respectively.
-/

namespace MathlibExt

open Finset

open Classical in
/-- In a finite directed network with nonnegative real arc weights, add an arc from a fresh
source to every vertex with no incoming arc and from every vertex with no outgoing arc to a
fresh sink. If each added weight exceeds the sum of all original weights, some minimum cut
has only original arcs leaving it if and only if no vertex is both a source and a terminal.
The endpoint maps `s` and `t` count parallel and zero-weight arcs. The cut may have no leaving
arcs. -/
public theorem original_arc_min_cut_iff {V E : Type*} [Fintype V] [Fintype E]
    (s t : E → V) (w : E → ℝ) (a b : V → ℝ) (hw : ∀ e, 0 ≤ w e) :
    let S := fun v => ∀ e, t e ≠ v
    let T := fun v => ∀ e, s e ≠ v
    let W := ∑ e, w e
    (∀ v, S v → W < a v) → (∀ v, T v → W < b v) →
    let cap := fun A : Finset V => (∑ e, if s e ∈ A ∧ t e ∉ A then w e else 0) +
      (∑ v, if S v ∧ v ∉ A then a v else 0) + ∑ v, if T v ∧ v ∈ A then b v else 0
    (∃ A, (∀ B, cap A ≤ cap B) ∧ (∀ v, S v → v ∈ A) ∧ (∀ v, T v → v ∉ A)) ↔
      ¬ ∃ v, S v ∧ T v := by
  intro S T W ha hb cap
  constructor
  · rintro ⟨A, _, hS, hT⟩ ⟨v, hs, ht⟩
    exact hT v ht (hS v hs)
  intro h
  let sources := univ.filter S
  have upper : cap sources ≤ W := by
    have hs (v : V) : v ∈ sources ↔ S v := by simp [sources]
    have ht (v : V) : ¬ (T v ∧ S v) := fun hv => h ⟨v, hv.2, hv.1⟩
    simp only [cap, hs, and_not_self, ht, ite_false, sum_const_zero, add_zero]
    rw [← sum_filter]
    exact sum_le_univ_sum_of_nonneg hw
  obtain ⟨A, hmin⟩ := Finite.exists_min cap
  have hA := (hmin sources).trans upper
  have hW : 0 ≤ W := sum_nonneg fun e _ => hw e
  have orig : 0 ≤ ∑ e with s e ∈ A ∧ t e ∉ A, w e := sum_nonneg fun e _ => hw e
  have src (v) (hv : v ∈ univ.filter fun v => S v ∧ v ∉ A) : 0 ≤ a v :=
    hW.trans (ha v (mem_filter.mp hv).2.1).le
  have dst (v) (hv : v ∈ univ.filter fun v => T v ∧ v ∈ A) : 0 ≤ b v :=
    hW.trans (hb v (mem_filter.mp hv).2.1).le
  refine ⟨A, hmin, ?_, ?_⟩
  · intro v hv
    by_contra hvA
    apply (ha v hv).not_ge
    calc
      a v ≤ ∑ u with S u ∧ u ∉ A, a u := single_le_sum src (by simp [hv, hvA])
      _ ≤ cap A := by
        simp only [cap, ← sum_filter]
        exact (le_add_of_nonneg_left orig).trans (le_add_of_nonneg_right (sum_nonneg dst))
      _ ≤ W := hA
  · intro v hv hvA
    apply (hb v hv).not_ge
    calc
      b v ≤ ∑ u with T u ∧ u ∈ A, b u := single_le_sum dst (by simp [hv, hvA])
      _ ≤ cap A := by
        simp only [cap, ← sum_filter]
        exact le_add_of_nonneg_left (add_nonneg orig (sum_nonneg src))
      _ ≤ W := hA

end MathlibExt
