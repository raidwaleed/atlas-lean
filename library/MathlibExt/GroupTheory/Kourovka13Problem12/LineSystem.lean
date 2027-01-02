/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.CutMinimal
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Algebra.Group.Action.Sigma

/-!
# Lines separated by almost invariant sets
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {G : Type u} [Group G]

open EndAlg Filter

/- The two ends of every edge come from the powers of an infinite-order element. -/
def EdgeSystem.IsLineSystem (S : EdgeSystem.{u, v} G) : Prop :=
  ∀ e : S.E, ∃ u : G, ¬ IsOfFinOrder u ∧ ∀ A : Set G, AlmostInvariant A →
    (A ∈ S.src e ↔ ∀ᶠ n : ℕ in atTop, (u ^ n)⁻¹ ∈ A) ∧ (A ∈ S.tgt e ↔ ∀ᶠ n : ℕ in atTop, u ^ n ∈ A)

/- Far along an injective sequence an almost invariant set does not see right translations. -/
theorem AlmostInvariant.eventually_iff {A : Set G} (hA : AlmostInvariant A) {s : ℕ → G}
    (hs : Function.Injective s) (g : G) : ∀ᶠ n in atTop, (s n ∈ A ↔ s n * g ∈ A) := by
  have h := (hA.symmDiff_finite g).preimage hs.injOn
  rw [← Nat.cofinite_eq_atTop]
  refine h.subset fun n hn => ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union] at hn ⊢
  tauto

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
