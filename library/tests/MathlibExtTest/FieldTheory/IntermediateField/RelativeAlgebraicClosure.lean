/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.IntermediateField.RelativeAlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Tests for intermediate fields and the degree of the relative algebraic closure
-/

open IntermediateField

/-- The largest intermediate field corresponds to the relative algebraic closure itself. -/
example (E L : Type*) [Field E] [Field L] [Algebra E L] :
    ∃ e : IntermediateField E (algebraicClosure E L) ≃o
        {F : IntermediateField E L // Algebra.IsAlgebraic E F},
      (e ⊤ : IntermediateField E L) = algebraicClosure E L := by
  obtain ⟨e, he, -⟩ := algebraicClosure.exists_orderIso_intermediateField E L
  exact ⟨e, SetLike.coe_injective (by simp [he])⟩

/-- An algebraic extension has the empty transcendence basis. -/
example (E L : Type*) [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L]
    [Algebra.EssFiniteType E L] :
    Module.rank E (algebraicClosure E L) ≤ Module.rank (adjoin E (∅ : Set L)) L :=
  (algebraicClosure.rank_le_rank_adjoin_of_isTranscendenceBasis
    (algebraicIndependent_empty_type.isTranscendenceBasis_iff_isAlgebraic.2
      (.extendScalars (FaithfulSMul.algebraMap_injective E _)))).2.1

/-- A field is relatively algebraically closed in its field of rational functions. -/
example (E : Type*) [Field E] : Module.rank E (algebraicClosure E (RatFunc E)) = 1 := by
  have hfg : Algebra.EssFiniteType E (RatFunc E) :=
    fg_top_iff.1 ⟨{RatFunc.X}, by rw [Finset.coe_singleton, RatFunc.adjoin_X]⟩
  have : Algebra.IsAlgebraic (Polynomial E) (RatFunc E) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial E))
  have hT : IsTranscendenceBasis E ((↑) : ({RatFunc.X} : Set (RatFunc E)) → RatFunc E) :=
    ((IsTranscendenceBasis.polynomial Unit E).algebraMap_comp (A := RatFunc E)).to_subtype_range'
      (by ext; simp [eq_comm])
  have h := (algebraicClosure.rank_le_rank_adjoin_of_isTranscendenceBasis hT).2.1
  rw [RatFunc.adjoin_X, IntermediateField.rank_top] at h
  exact le_antisymm h (Cardinal.one_le_iff_pos.2 rank_pos)
