/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AnnihilatingIdealGraph

/-! # Adjacency and self-annihilation in the annihilating-ideal graph -/

open AnnihilatingIdealGraph

variable {R : Type*} [CommRing R] {I J : Ideal R}

-- The witness criterion includes the zero ideal, unlike the vertex condition.
example (I : Ideal R) : I ∈ annihilatingIdeals R ↔ I.annihilator ≠ ⊥ :=
  I.annihilator_ne_bot_iff.2.symm

-- Distinct nonzero ideals of product zero witness one another's vertexhood.
example (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hne : I ≠ J) (h : I * J = ⊥) :
    ∃ v w, v.val = I ∧ w.val = J ∧ (annihilatingIdealGraph R).Adj v w := by
  refine ⟨⟨I, hI, I.annihilator_ne_bot_iff.2.mpr ⟨J, hJ, h⟩⟩,
    ⟨J, hJ, J.annihilator_ne_bot_iff.2.mpr ⟨I, hI, (mul_comm J I).trans h⟩⟩, rfl, rfl, ?_⟩
  exact adj_iff.mpr ⟨fun he ↦ hne (congrArg Subtype.val he), h⟩

-- A square-zero ideal can witness itself but is never adjacent to itself.
example (hI : I ≠ ⊥) (h : I * I = ⊥) :
    ∃ v, v.val = I ∧ ¬ (annihilatingIdealGraph R).Adj v v := by
  refine ⟨⟨I, hI, I.annihilator_ne_bot_iff.2.mpr ⟨I, hI, h⟩⟩, rfl, ?_⟩
  exact fun ha ↦ (adj_iff.mp ha).1 rfl
