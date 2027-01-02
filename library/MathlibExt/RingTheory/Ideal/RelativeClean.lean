/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.RingTheory.Ideal.Lattice

/-!
# Clean decompositions relative to an ideal

In a clean decomposition `a = e + u`, the relative condition tests the product `a * e`,
not the product `u * e`. Taking the whole ring as the ideal recovers ordinary cleanness.
-/

namespace RelativeClean

/-- A commutative ring with identity is clean if each element is the sum of an idempotent
and a unit.

Source: the ATLAS page *Clean commutative ring*, opening definition. See also
[F. Couchot, *Indecomposable modules and Gelfand rings* (§1, p. 2, paragraph preceding
Theorem 1.1)][couchot2007indecomposable] (not read; unverified). -/
@[expose] public def clean (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, ∃ e u : R, a = e + u ∧ IsIdempotentElem e ∧ IsUnit u

variable {R : Type*} [CommRing R]

/-- A commutative ring with identity is clean relative to an ideal `I` if every `a` admits
an idempotent `e` such that `a - e` is a unit and `a * e` belongs to `I`.

Source: the ATLAS page *Clean decompositions relative to an ideal*, definition. -/
@[expose] public def relative (I : Ideal R) : Prop :=
  ∀ a : R, ∃ e : R, IsIdempotentElem e ∧ IsUnit (a - e) ∧ a * e ∈ I

/-- A commutative ring is clean relative to `I` if and only if for every element `a` there
are an idempotent `e` and a unit `u` such that `a = e + u` and `a * e ∈ I`. -/
public theorem relative_clean_iff (I : Ideal R) :
    relative I ↔ ∀ a : R, ∃ e u : R, a = e + u ∧ IsIdempotentElem e ∧ IsUnit u ∧ a * e ∈ I := by
  constructor
  · intro h a
    obtain ⟨e, he, hu, ha⟩ := h a
    exact ⟨e, a - e, (add_sub_cancel e a).symm, he, hu, ha⟩
  · intro h a
    obtain ⟨e, u, hsum, he, hu, ha⟩ := h a
    exact ⟨e, he, by rwa [hsum, add_sub_cancel_left], ha⟩

/-- A commutative ring clean relative to an ideal is clean. -/
public theorem relative.clean {I : Ideal R} (h : relative I) : clean R := by
  intro a
  obtain ⟨e, u, hsum, he, hu, _⟩ := (relative_clean_iff I).mp h a
  exact ⟨e, u, hsum, he, hu⟩

/-- Cleanness relative to the unit ideal is equivalent to ordinary cleanness. -/
public theorem relative_top_iff : relative (⊤ : Ideal R) ↔ clean R := by
  simp [relative_clean_iff, clean]

end RelativeClean
