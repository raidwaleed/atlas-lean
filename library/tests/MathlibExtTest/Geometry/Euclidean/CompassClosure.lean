/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.CompassClosure

open Set MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

local notation "Point" => EuclideanSpace ℝ (Fin 2)

example : compassHull ∅ = ∅ := (compassHull_spec _).2.2 subsingleton_empty

example (p : Point) : compassHull {p} = {p} :=
  (compassHull_spec _).2.2 subsingleton_singleton

example (a b : Point) (hab : a ≠ b) :
    compassHull {a, b} = constructiblePoints {a, b} (by rw [Finset.card_pair hab]) := by
  simpa using compassHull_eq_constructiblePoints {a, b} (by rw [Finset.card_pair hab])

-- Even when every point is initially available, a finite seed witnesses membership.
example (p : Point) : ∃ F : Finset Point, ∃ hF : 2 ≤ F.card, p ∈ constructiblePoints F hF := by
  have hp := (compassHull_spec univ).2.1.1.1 (mem_univ p)
  obtain ⟨F, _, hF, h⟩ := ((compassHull_finite_support nontrivial_univ).2 p).mp hp
  exact ⟨F, hF, h⟩

-- Coordinate closure applies to every stage, not just the first marking.
example (K : Subfield ℝ) (hK : ∀ x ∈ K, 0 ≤ x → Real.sqrt x ∈ K)
    (S : Set Point) (hs : ∀ p ∈ S, ∀ i, p i ∈ K) :
    ∀ p ∈ compassHull S, ∀ i, p i ∈ K := by
  have h : compassHull S ⊆ {p : Point | ∀ i, p i ∈ K} :=
    (compassHull_spec S).2.1.2 ⟨fun _ hp => hs _ hp, isClosed_subfield_points K hK⟩
  exact fun _ hp => h hp
