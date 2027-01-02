/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.NormalPolymodalLogic
import Mathlib.Data.Set.Insert

@[expose] public section

/-!
# Tests for normal polymodal logics

The logic with no extra axioms and the inconsistent logic are normal, and a normal logic
containing an extra axiom contains everything derivable from it. The logic with no extra axioms
is consistent: the formulas true whenever every boxed formula is true form a normal logic that
does not contain `p₀`.
-/

namespace Cslib.Modal.Polymodal.Tests

open Formula

variable {I : Type*}

example (Λ : Set (Formula ℕ)) : normalExtension Λ = {φ | Derivable Λ φ} :=
  rfl

example : minimalNormalLogic ℕ = normalExtension ∅ :=
  rfl

example : inconsistentLogic ℕ = Set.univ :=
  rfl

example : IsNormalLogic (minimalNormalLogic ℕ) :=
  (isLeast_derivable ∅).1.1

example : IsNormalLogic (inconsistentLogic ℕ) :=
  isNormalLogic_univ

/-- The minimal normal logic is contained in every normal logic. -/
example (L : Set (Formula ℕ)) (hL : IsNormalLogic L) : minimalNormalLogic ℕ ⊆ L :=
  (isLeast_derivable ∅).2 ⟨hL, Set.empty_subset L⟩

/-- A normal logic containing `□₀ p₀ → p₀` contains every formula derivable from it. -/
example (L : Set (Formula ℕ)) (hL : IsNormalLogic L)
    (h : Formula.imp (.box 0 (.var 0)) (.var 0) ∈ L) (φ : Formula ℕ)
    (hφ : Derivable {Formula.imp (.box 0 (.var 0)) (.var 0)} φ) : φ ∈ L :=
  (isLeast_derivable _).2 ⟨hL, Set.singleton_subset_iff.mpr h⟩ hφ

/-- Truth when the variables take the values `a` and every boxed formula is true. -/
private def verum (a : ℕ → Prop) : Formula I → Prop :=
  booleanEval fun χ ↦ match χ with
    | .var n => a n
    | .box _ _ => True
    | _ => False

private theorem verum_subst (a : ℕ → Prop) (σ : ℕ → Formula I) (φ : Formula I) :
    verum a (φ.subst σ) ↔ verum (fun n ↦ verum a (σ n)) φ := by
  induction φ with
  | var n => exact Iff.rfl
  | neg φ ih => exact not_congr ih
  | disj φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | box i φ => exact Iff.rfl

/-- The formulas true whenever every boxed formula is true. -/
private def verumValid : Set (Formula I) :=
  {φ | ∀ a, verum a φ}

private theorem isNormalLogic_verumValid : IsNormalLogic (verumValid : Set (Formula I)) :=
  ⟨fun _ h _ ↦ h _, fun _ _ ↦ Or.inr (Or.inr trivial),
    fun _ _ h₁ h₂ a ↦ (h₂ a).resolve_left fun hn ↦ hn (h₁ a),
    fun σ φ h a ↦ (verum_subst a σ φ).mpr (h _), fun _ _ _ _ ↦ trivial⟩

/-- `p₀` is not derivable with no extra axioms, so that logic is consistent. -/
example : ¬Derivable (∅ : Set (Formula I)) (.var 0) :=
  fun h ↦ (isLeast_derivable ∅).2 ⟨isNormalLogic_verumValid, fun _ h ↦ h.elim⟩ h fun _ ↦ False

end Cslib.Modal.Polymodal.Tests
