/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
import Mathlib.Order.Nat

/-!
# Minimal solutions of word equations with erasing substitutions

We use `WordEq.Satisfies` and `evalWord`. Unlike `WordEq.IsLengthMinimal`, the comparison
includes substitutions that erase occurring variables. It imposes no condition on unused
variables.
-/

open Cslib.AutomatedReasoning.StringConstraints

namespace ErasingMinimum

variable {A X : Type*}

/-- **Minimal solution of a word equation.** A substitution `σ` sends variables to words,
possibly empty. Its extension `evalWord σ` fixes constants. The substitution is minimal
for `e` if it solves `e` and the length of its common solution word is at most that of
every solution, including erasing ones.
The length is measured on the evaluated left side, not by summing the lengths assigned
to distinct variables.

Source: Joel D. Day, Florin Manea and Dirk Nowotka, *The Hardness of Solving Simple Word
Equations*, 42nd International Symposium on Mathematical Foundations of Computer Science
(MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017,
<https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 2, on erasing substitutions and
minimal solutions (not read; unverified). -/
@[expose] public def minimal (e : WordEq A X) (σ : X → List A) : Prop :=
  e.Satisfies σ ∧ ∀ τ, e.Satisfies τ → (evalWord σ e.lhs).length ≤ (evalWord τ e.lhs).length

/-- A word equation has a solution if and only if it has one of least solution-word
length, allowing variables to map to the empty word in both cases. This follows from
`Set.Nonempty.isLeast_natFind` applied to the set of attained lengths. -/
public theorem exists_minimal_erasing_solution (e : WordEq A X) :
    (∃ σ, e.Satisfies σ) ↔ ∃ σ, minimal e σ := by
  constructor
  · rintro ⟨σ, hσ⟩
    classical
    let lengths := (fun τ => (evalWord τ e.lhs).length) '' {τ | e.Satisfies τ}
    have h : lengths.Nonempty := ⟨_, σ, hσ, rfl⟩
    obtain ⟨⟨τ, hτ, he⟩, hmin⟩ := h.isLeast_natFind
    exact ⟨τ, hτ, fun ρ hρ => he.trans_le (hmin ⟨ρ, hρ, rfl⟩)⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ.1⟩

end ErasingMinimum
