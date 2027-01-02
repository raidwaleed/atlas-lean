/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Distinct polynomial roots on a circle

`MathlibExt.distinct_boundary_roots_derivative` separates one copy of each boundary root
from its remaining multiplicity. The remaining copies are counted by the formal derivative.
-/

open Polynomial

namespace MathlibExt

/-- **Distinct roots at a level.** For a polynomial `p` over a characteristic-zero integral
domain with decidable equality, let `f` take values in a linear order. Count roots below and
above a level `r` with multiplicity. Each distinct root at the level contributes one plus its
multiplicity in the derivative. The distinct count at the level equals the total minus the two
strict counts exactly when all roots at the level are simple. No splitting is needed: the total
counts only roots in the domain, with the empty multiset for the zero polynomial. -/
public theorem distinct_level_roots_derivative {K α : Type*} [CommRing K] [IsDomain K]
    [CharZero K] [DecidableEq K] [LinearOrder α] (p : K[X]) (f : K → α) (r : α) :
    let i := (p.roots.filter fun z ↦ f z < r).card
    let o := (p.roots.filter fun z ↦ r < f z).card
    let S := p.roots.toFinset.filter fun z ↦ f z = r
    i + o + S.card + (∑ z ∈ S, p.derivative.rootMultiplicity z) = p.roots.card ∧
      (S.card = p.roots.card - i - o ↔ ∀ z ∈ S, p.rootMultiplicity z = 1) := by
  intro i o S
  let b := p.roots.filter fun z ↦ f z = r
  have hpart : i + o + b.card = p.roots.card := by
    dsimp only [i, o, b]
    rw [← Multiset.card_add, ← Multiset.card_add]
    apply congrArg Multiset.card
    ext z
    simp only [Multiset.count_add, Multiset.count_filter]
    rcases lt_trichotomy (f z) r with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  have hdrop (z : K) (hz : z ∈ S) :
      1 + p.derivative.rootMultiplicity z = p.rootMultiplicity z := by
    have hm := mem_roots'.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
    rw [derivative_rootMultiplicity_of_root hm.2, add_comm,
      Nat.sub_add_cancel (rootMultiplicity_pos'.mpr hm)]
  have hcount : S.card + (∑ z ∈ S, p.derivative.rootMultiplicity z) = b.card := by
    have hb : b.toFinset = S := Multiset.toFinset_filter _ _
    rw [← Multiset.toFinset_sum_count_eq b, hb, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp [b, (Finset.mem_filter.mp hz).2, hdrop z hz]
  refine ⟨by omega, ?_⟩
  have heq : S.card = p.roots.card - i - o ↔ (∑ z ∈ S, p.derivative.rootMultiplicity z) = 0 := by
    omega
  rw [heq, Finset.sum_eq_zero_iff]
  exact forall_congr' fun z ↦ forall_congr' fun hz ↦ by simp [← hdrop z hz]

/-- **Distinct roots on a circle.** For a complex polynomial `p` of degree at least one and
radius `R > 0`, count the roots strictly inside and strictly outside with multiplicity. Adding
the number of distinct boundary roots and the sum of the derivative multiplicities at just
those roots gives the degree. The distinct count equals the degree minus the two strict counts
if and only if every boundary root is simple. A zero of the derivative alone contributes nothing.

The general count uses only the roots in the coefficient domain and does not require splitting.
Over `ℂ` every polynomial splits, so the total is the degree. The restrictions on degree and
radius specify the circle problem but are unnecessary for the count at an arbitrary level. -/
public theorem distinct_boundary_roots_derivative (p : ℂ[X]) (R : ℝ) (_hp : 1 ≤ p.natDegree)
    (_hR : 0 < R) :
    let i := (p.roots.filter fun z ↦ ‖z‖ < R).card
    let o := (p.roots.filter fun z ↦ R < ‖z‖).card
    let S := p.roots.toFinset.filter fun z ↦ ‖z‖ = R
    i + o + S.card + (∑ z ∈ S, p.derivative.rootMultiplicity z) = p.natDegree ∧
      (S.card = p.natDegree - i - o ↔ ∀ z ∈ S, p.rootMultiplicity z = 1) := by
  rw [(IsAlgClosed.splits p).natDegree_eq_card_roots]
  exact distinct_level_roots_derivative p (fun z ↦ ‖z‖) R

end MathlibExt
