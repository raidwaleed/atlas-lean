/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.AxialTwists

/-!
# Line models, commutators and small positive translations
-/

@[expose] public section

open Filter Set Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal.LineCoordinates

open Metric.TreeAction.Internal

variable {G T : Type*} [Group G] {L : Submodule ℤ ℝ}

variable [MetricSpace T] [MulAction G T]

-- The map `l` intertwines the action of `G` with these line coordinates.
def Models (D : LineCoordinates G L) (l : ℝ → T) : Prop :=
  ∀ g : G, ∀ t : ℝ, g • l t = l ((D.offset g : ℝ) + if D.flip g then -t else t)

-- For an isometrically embedded line with the indicated action in a space with bounds on
-- tripod stabilizers and slider commutators, the orientation-preserving subgroup has finitely
-- many commutator values.
theorem Models.finite_commutatorSet {D : LineCoordinates G L} {l : ℝ → T}
    (h : D.Models l) (hl : Isometry l) {N M : ℕ} (hc : Control G T N M) :
    Finite (commutatorSet D.positive) := by
  refine hc.finite_commutatorSet_of_bounded_motion _ (S := range l) (fun R => ?_) (fun g => ?_)
  · refine ⟨l (R + 1), mem_range_self _, l 0, mem_range_self _, ?_⟩
    rw [hl.dist_eq, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le (lt_add_one R) (le_abs_self _)
  · refine ⟨|(D.offset g : ℝ)|, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hg : D.flip g = false := g.2
    rw [h, hg, hl.dist_eq, Real.dist_eq]
    simp

-- In line coordinates on an isometrically embedded invariant line, a point fixed by every
-- member of a subgroup yields the corresponding condition on offsets.
theorem Models.fixes {D : LineCoordinates G L} {l : ℝ → T} (h : D.Models l) (hl : Isometry l)
    {A : Subgroup G} {t : ℝ} (ht : ∀ g ∈ A, g • l t = l t) : D.Fixes A t := by
  intro g hg
  have he := hl.injective ((h g t).symm.trans (ht g hg))
  split at he <;> split <;> first | contradiction | linarith

-- In line coordinates, if the offsets are dense in `ℝ` then there are arbitrarily small positive
-- translations.
theorem tiny_translations (D : LineCoordinates G L)
    (hd : ∀ a b : ℝ, a < b → ∃ g, a < (D.offset g : ℝ) ∧ (D.offset g : ℝ) < b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z, D.flip z = false ∧ 0 < (D.offset z : ℝ) ∧ (D.offset z : ℝ) < ε := by
  obtain ⟨x, hx, hx'⟩ := hd 0 (ε / 2) (by linarith)
  obtain ⟨y, hy, hy'⟩ := hd (ε / 2) ε (by linarith)
  cases fx : D.flip x
  · exact ⟨x, fx, hx, by linarith⟩
  cases fy : D.flip y
  · exact ⟨y, fy, by linarith, hy'⟩
  refine ⟨y * x, by rw [D.flip_mul, fy, fx]; rfl, ?_⟩
  rw [D.offset_mul, fy, ite_eq_left rfl, Submodule.coe_add, Submodule.coe_neg]
  constructor <;> linarith

end MathlibExt.GroupTheory.Shortening.Internal.LineCoordinates
