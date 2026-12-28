/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.PolymodalFormula
import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# Tests for polymodal formulas

Possibility unfolds to `¬□¬` and substitution replaces variables only. The tautologies are the
formulas true under every evaluation of variables and boxed subformulas: `□₀ p₀ ∨ ¬□₀ p₀` is one,
while `p₀` and `□₀(p₀ → p₀)` are not, although `□₀(p₀ → p₀)` is derivable by necessitation.
Substitution applies to extra axioms, and the logic with no extra axioms is finitely
axiomatizable.
-/

namespace Cslib.Modal.Polymodal.Tests

open Formula

example (i : ℕ) (φ : Formula ℕ) : diamond i φ = .neg (.box i (.neg φ)) := rfl

example : (axiomK 0 : Formula ℕ) =
    .imp (.box 0 (.imp (.var 0) (.var 1))) (.imp (.box 0 (.var 0)) (.box 0 (.var 1))) := rfl

example : ((Formula.box 0 (.disj (.var 0) (.var 1))).subst
      (fun n ↦ if n = 0 then .neg (.var 2) else .var n) : Formula ℕ) =
    .box 0 (.disj (.neg (.var 2)) (.var 1)) := rfl

example : (Formula.imp (.var 0) (.var 0) : Formula ℕ).IsTautology :=
  fun _ ↦ (Classical.em _).symm

example : (Formula.disj (.box 0 (.var 0)) (.neg (.box 0 (.var 0))) : Formula ℕ).IsTautology :=
  fun _ ↦ Classical.em _

example : ¬(Formula.var 0 : Formula ℕ).IsTautology :=
  fun h ↦ h fun _ ↦ False

/-- A boxed formula is a propositional letter, so `□₀(p₀ → p₀)` is no tautology. -/
example : ¬(Formula.box 0 (.imp (.var 0) (.var 0)) : Formula ℕ).IsTautology :=
  fun h ↦ h fun _ ↦ False

/-- `□₀(p₀ → p₀)` is derivable with no extra axioms, by necessitation. -/
example : Derivable (∅ : Set (Formula ℕ)) (.box 0 (.imp (.var 0) (.var 0))) :=
  .nec 0 (.tautology fun _ ↦ (Classical.em _).symm)

example (i : ℕ) (σ : ℕ → Formula ℕ) : Derivable (∅ : Set (Formula ℕ)) ((axiomK i).subst σ) :=
  .subst σ (.k i)

/-- The extra axiom `□₀ p₀ → p₀` yields `□₀ ψ → ψ` for every formula `ψ`. -/
example (ψ : Formula ℕ) :
    Derivable {(Formula.imp (.box 0 (.var 0)) (.var 0) : Formula ℕ)} (.imp (.box 0 ψ) ψ) :=
  .subst (fun _ ↦ ψ) (.extra (Set.mem_singleton _))

example : IsFinitelyAxiomatizable {φ : Formula ℕ | Derivable ∅ φ} :=
  ⟨∅, Set.finite_empty, rfl⟩

end Cslib.Modal.Polymodal.Tests
