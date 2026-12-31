/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Types.FiniteSupportImage
import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Tests for finite supports of set functors
-/

open CategoryTheory CategoryTheory.Limits

universe u

-- The usual filtered-colimit preservation hypothesis suffices.
example (T : Type u ⥤ Type u) [PreservesFilteredColimitsOfSize.{u, u} T] :
    T.IsFinitaryOnSets :=
  finite_subobject_witness.1 T (fun _ _ _ _ => inferInstance)

-- The empty finite subset has a witness on every carrier, including an empty one.
open Classical in
example (X : Type u) : ∃ S : Set X, S.Finite ∧ ∃ A : Finset S, A.image Subtype.val = ∅ :=
  finite_subobject_witness.2.1 X (∅ : Finset X)

-- The law on the finite subset pushes forward to the original PMF on an infinite type.
example (p : PMF ℕ) (hp : p.support.Finite) :
    ∃ S : Set ℕ, S.Finite ∧ ∃ q : PMF S, q.map Subtype.val = p := by
  obtain ⟨S, hS, q, hq⟩ := finite_subobject_witness.{0}.2.2.1 ℕ ⟨p, hp⟩
  exact ⟨S, hS, q.val, congrArg Subtype.val hq⟩

example (S : Set ℕ) (hS : S.Finite) (A : Set S) : Subtype.val '' A ≠ Set.univ :=
  finite_subobject_witness.{0}.2.2.2.2 ℕ S hS A
